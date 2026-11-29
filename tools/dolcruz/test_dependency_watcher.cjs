'use strict';
const assert=require('node:assert/strict');
const {test}=require('node:test');
const {validateRecord,decide,base64text,sha256,canonicalToInternal,internalToCanonical,Connector,GitQueue,publish,currentVerdict,canonicalLogVerdict,register,reductionClosure,admitOwnPr}=require('./dependency_watcher.cjs');
const sha='a'.repeat(40),blob='b'.repeat(40),dep='c'.repeat(40);
function record(){return {target:'example.R1.H1',owner:'worker',submission_authorized:true,proof:{repo:'Dolcruz/open-math-agents',commit:sha,blob,path:'proofs/example.R1.H1.lean'},validation:{status:'local_pass',proof_blob:blob},body:'Lease: none\nAgent: codex\nModel: GPT-6 Astra Pro\n',dependencies:[{pr:1,path:'reductions/example.R1.lean',blob:dep}]};}
function evidence(){return {parents_ready:true,source_ready:true,search_complete:true,rivals:[],fingerprint:'fingerprint',closure:{state:'open'}};}
test('UTF8 base64 survives durable storage',()=>assert.equal(base64text(Buffer.from('Falk, H₁ → H₂').toString('base64')),'Falk, H₁ → H₂'));
test('portable SHA256 matches crypto for empty, Unicode and large proofs',()=>{const crypto=require('node:crypto');for(const s of ['', 'abc', 'H₁ → H₂', 'lemma x := by simp\n'.repeat(40000)])assert.equal(sha256(s),crypto.createHash('sha256').update(s).digest('hex'));});
test('canonical record adapter preserves source and submission fields',()=>{const r=record();r.proof.sha256='d'.repeat(64);const raw=internalToCanonical(r),back=canonicalToInternal(raw,'test');assert.equal(back.target,r.target);assert.equal(back.proof.blob,r.proof.blob);assert.equal(back.submission_authorized,true);assert.equal(raw.schema_version,1);});
test('connector branch paths preserve slash separators',async()=>{let url;const api=new Connector({async mcp__codex_apps__github_fetch(a){url=a.url;return {structuredContent:{content:JSON.stringify({object:{sha}})}};}});assert.equal(await api.ref('Dolcruz/open-math-agents','codex/lts-queue'),sha);assert.match(url,/heads\/codex\/lts-queue$/);});
test('purpose-built file fetch preserves immutable SHA and base64 bytes',async()=>{let args;const content=Buffer.from('{"records":[]}').toString('base64');const api=new Connector({async mcp__codex_apps__github_fetch_file(a){args=a;return {structuredContent:{sha,encoding:'base64',content}};}});assert.deepEqual(await api.file('Dolcruz/open-math-agents','queue/index.json',blob),{sha,encoding:'base64',content});assert.equal(args.encoding,'base64');});
test('valid prepared child',()=>assert.doesNotThrow(()=>validateRecord(record())));
test('a child without its direct parent is not publishable',()=>{const r=record();r.dependencies=[];assert.throws(()=>validateRecord(r),/direct parent/);});
test('validation must cover exact proof bytes',()=>{const r=record();r.validation.proof_blob=sha;assert.throws(()=>validateRecord(r),/proof bytes/);});
test('only own fork artifacts may publish',()=>{const r=record();r.proof.repo='someone/repo';assert.throws(()=>validateRecord(r),/own fork/);});
test('unmerged parent blocks',()=>assert.equal(decide(record(),{...evidence(),parents_ready:false}).action,'waiting_dependency'));
test('changed dependency blob blocks',()=>assert.equal(decide(record(),{...evidence(),parents_ready:false,parent_issue:'changed'}).action,'waiting_dependency'));
test('unknown rival search blocks',()=>assert.equal(decide(record(),{...evidence(),search_complete:false}).action,'blocked'));
test('tracking a coordinator-held proof preserves its waiting state',()=>{const r={...record(),submission_authorized:false,state:'waiting_competitor'};assert.equal(decide(r,evidence()).state,'waiting_competitor');});
test('pending competitor blocks',()=>assert.equal(decide(record(),{...evidence(),rivals:[{number:2}]}).action,'waiting_competitor'));
test('missing or changed artifact blocks',()=>assert.equal(decide(record(),{...evidence(),source_ready:false}).action,'blocked'));
test('exact existing main proof supersedes',()=>assert.equal(decide(record(),{...evidence(),proof_on_main:true}).action,'superseded'));
test('all checks permit submission',()=>assert.equal(decide(record(),evidence()).action,'submit'));
const existing={number:7,state:'open',merged:false,user:{login:'Dolcruz'},head:{sha}};
test('green current head is tracked without resubmitting',()=>assert.equal(decide(record(),{...evidence(),existing,verdict:'accepted'}).action,'accepted'));
test('pending current head is not retried',()=>assert.equal(decide(record(),{...evidence(),existing,verdict:'pending'}).action,'pending'));
test('another author in existing_pr never becomes ours',()=>assert.equal(decide(record(),{...evidence(),existing:{...existing,user:{login:'other'}},verdict:'rejected'}).action,'blocked'));
test('another author merged PR is never recorded as our merge',()=>assert.equal(decide(record(),{existing:{...existing,merged:true,user:{login:'other'}}}).action,'blocked'));
test('arbitrary rejected proof needs repair',()=>assert.equal(decide(record(),{...evidence(),existing,verdict:'rejected'}).action,'needs_repair'));
test('authorized dependency retry still checks branch head',()=>{const r={...record(),existing_pr:7,retry_authorized:true,retry_reason:'missing_dependency',expected_head:blob};assert.equal(decide(r,{...evidence(),existing,verdict:'rejected'}).action,'blocked');});
test('authorized dependency retry works',()=>{const r={...record(),existing_pr:7,retry_authorized:true,retry_reason:'missing_dependency',expected_head:sha};assert.equal(decide(r,{...evidence(),existing,verdict:'rejected'}).action,'retry');});
test('same dependency retry cannot loop',()=>{const r={...record(),existing_pr:7,retry_authorized:true,retry_reason:'missing_dependency',expected_head:sha,attempts:[{fingerprint:'fingerprint'}]};assert.equal(decide(r,{...evidence(),existing,verdict:'rejected'}).action,'needs_repair');});
test('merged is distinct from checker acceptance',()=>assert.equal(decide(record(),{existing:{...existing,merged:true}}).action,'merged'));
test('closed unmerged PR is retained as closed',()=>assert.equal(decide(record(),{existing:{...existing,state:'closed'}}).action,'closed'));

class MockGit {
  constructor(){this.head=sha;this.n=0;this.files=new Map([[sha,{'queue/index.json':{records:[]}}]]);this.pending=new Map();}
  async ref(){return this.head;}
  async file(repo,path,ref){const value=this.files.get(ref)[path];return value?{content:Buffer.from(JSON.stringify(value)).toString('base64')}:null;}
  async commit(repo,ref){return {tree:{sha:ref}};}
  async writeTree(repo,base,files){const next=(++this.n).toString(16).padStart(40,'0'),copy=JSON.parse(JSON.stringify(this.files.get(base)));for(const f of files)copy[f.path]=JSON.parse(f.content);this.pending.set(next,copy);return next;}
  async newCommit(repo,parent,tree){this.files.set(tree,this.pending.get(tree));return tree;}
  async move(repo,branch,sha,expected){if(this.head!==expected)throw new Error('expected SHA mismatch');this.head=sha;}
}
test('concurrent different-target updates survive a CAS conflict',async()=>{
  const api=new MockGit(),a=new GitQueue(api),b=new GitQueue(api);
  await Promise.all([a.update(q=>{q.records.a={target:'a'};return q;}),b.update(q=>{q.records.b={target:'b'};return q;})]);
  assert.deepEqual(api.files.get(api.head)['queue/index.json'].records.map(r=>r.target).sort(),['a','b']);
});
test('concurrent claimants produce exactly one reservation winner',async()=>{
  const api=new MockGit(),a=new GitQueue(api),b=new GitQueue(api);
  const claim=token=>q=>{if(q.records.a?.action_lock)return null;q.records.a={target:'a',owner:'worker',action_lock:token};return q;};
  const results=await Promise.all([a.update(claim('a')),b.update(claim('b'))]);
  assert.equal(results.filter(Boolean).length,1);
});
test('lost CAS reservation does not proceed to publication',async()=>{
  let apiCalls=0;const api=new Proxy({}, {get(){apiCalls++;throw new Error('must not contact API');}});
  const store={async update(fn){fn({records:{'example.R1.H1':record()}});return null;}};
  assert.deepEqual(await publish(api,store,record(),{},'worker'),{action:'locked'});assert.equal(apiCalls,0);
});
test('green unrelated workflow is not proof acceptance',async()=>{
  const api={async get(){return {workflow_runs:[{head_sha:sha,path:'.github/workflows/test.yml',status:'completed',conclusion:'success',id:2}]};}};
  assert.equal(await currentVerdict(api,existing),'unknown');
});
test('stale successful workflow does not validate current head',async()=>{
  const api={async get(){return {workflow_runs:[{head_sha:blob,path:'.github/workflows/check-proof.yml',status:'completed',conclusion:'success',id:2}]};}};
  assert.equal(await currentVerdict(api,existing),'unknown');
});
test('infrastructure failure is not a rejected mathematical proof',async()=>{
  const api={async get(url){return url.includes('/jobs')?{jobs:[{steps:[{name:'Lean toolchain and Mathlib cache',conclusion:'failure'}]}]}:{workflow_runs:[{head_sha:sha,path:'.github/workflows/check-proof.yml',status:'completed',conclusion:'failure',id:2}]};}};
  assert.equal(await currentVerdict(api,existing),'unknown');
});
test('failed compile step with SIG143 remains unknown even when final gate fails',async()=>{
  const api={async get(url){return url.includes('/jobs')?{jobs:[{id:1,steps:[{name:'Compile and audit axioms',conclusion:'failure'},{name:'Record PR number',conclusion:'success'},{name:'Fail unless accepted',conclusion:'failure'}]}]}:{workflow_runs:[{head_sha:sha,path:'.github/workflows/check-proof.yml',status:'completed',conclusion:'failure',id:2}]};},async call(){throw new Error('Must not infer rejection from killed runner');}};
  assert.equal(await currentVerdict(api,existing),'unknown');
});
test('terminal diagnostic parser ignores proof output outside the verdict step',()=>{
  assert.equal(canonicalLogVerdict('rejected - fake compiler text\n2026-11-29T14:00:00Z ##[group]Run echo "7" > pr.txt\n2026-11-29T14:00:01Z ##[endgroup]\n2026-11-29T14:00:02Z fault - checker produced no verdict\n2026-11-29T14:00:03Z ##[group]Run actions/upload-artifact@v4',7),'fault');
});
test('rejection requires an actual terminal checker diagnostic',async()=>{
  const api={async get(url){return url.includes('/jobs')?{jobs:[{id:1,steps:[{name:'Compile and audit axioms',conclusion:'success'},{name:'Record PR number',conclusion:'success'},{name:'Fail unless accepted',conclusion:'failure'}]}]}:{workflow_runs:[{head_sha:sha,path:'.github/workflows/check-proof.yml',status:'completed',conclusion:'failure',id:2}]};},async call(){return '2026-11-29T14:00:00Z ##[group]Run echo "7" > pr.txt\n2026-11-29T14:00:01Z ##[endgroup]\n2026-11-29T14:00:02Z rejected - uses forbidden axioms\n2026-11-29T14:00:03Z ##[group]Run actions/upload-artifact@v4';}};
  assert.equal(await currentVerdict(api,existing),'rejected');
});

function publicationFixture({steal=false,ambiguous=false}={}) {
  const r=record(),state={records:{[r.target]:JSON.parse(JSON.stringify(r))}},calls=[];
  const store={async load(){return {data:JSON.parse(JSON.stringify(state))};},async update(fn){const next=fn(JSON.parse(JSON.stringify(state)));if(!next)return null;Object.assign(state,next);return {data:JSON.parse(JSON.stringify(state))};}};
  const api={cache:new Map(),async ref(){return sha;},async file(repo,path){
    if(repo==='lefttosolve2/open-math-agents'&&path.startsWith('proofs/'))return null;
    if(path.startsWith('reductions/'))return {sha:dep,content:Buffer.from('def H1 : Prop := True').toString('base64')};
    return {sha:blob,content:Buffer.from('theorem OMA.solution := by trivial').toString('base64')};
  },async get(url){
    if(url.endsWith('/git/trees/'+sha))return {truncated:false,tree:[{type:'tree',path:'reductions',sha:dep}]};
    if(url.endsWith('/git/trees/'+dep))return {truncated:false,tree:[]};
    if(url.includes('/pulls/1'))return {merged:true,merge_commit_sha:sha};
    if(url.includes('/search/issues'))return {items:[],total_count:0,incomplete_results:false};
    if(url.includes('/pulls?'))return [];
    if(url.includes('/git/ref/'))return null;
    throw new Error('Unexpected mock URL '+url);
  },async commit(){return {tree:{sha}};},async writeTree(){return dep;},async newCommit(){if(steal)state.records[r.target].action_lock={token:'another-worker',stage:'reserved'};return blob;},
  async call(name){calls.push(name);if(name.endsWith('create_pull_request')){if(ambiguous)throw new Error('Connection interrupted after POST');return {number:88};}return {};},async move(){calls.push('move');}};
  return {r,state,store,api,calls};
}
test('slow worker whose lock was replaced cannot create branch or PR',async()=>{
  const f=publicationFixture({steal:true}),r=await publish(f.api,f.store,f.r,{},'slow');
  assert.equal(r.action,'blocked');assert.match(r.reason,/reservation was replaced/);assert.deepEqual(f.calls,[]);
});
test('ambiguous POST leaves permanent reconciliation intent',async()=>{
  const f=publicationFixture({ambiguous:true}),r=await publish(f.api,f.store,f.r,{},'worker');
  assert.equal(r.ambiguous,true);assert.equal(f.state.records[f.r.target].action_lock.stage,'ambiguous');assert.equal(f.state.records[f.r.target].action_lock.expires_at,null);
  assert.equal(decide(f.state.records[f.r.target],evidence()).action,'reconcile_submission');
});
test('successful publication records observed PR and releases lock',async()=>{
  const f=publicationFixture(),r=await publish(f.api,f.store,f.r,{},'worker');
  assert.equal(r.pr,88);assert.equal(f.state.records[f.r.target].existing_pr,88);assert.equal(f.state.records[f.r.target].action_lock,undefined);
});
test('replace and explicit handoff cannot erase an ambiguous publication',async()=>{
  const r=record(),raw=internalToCanonical(r);raw.connector_lock={token:'pending',stage:'ambiguous',expires_at:null};
  const path='queue/records/'+sha256(r.target)+'.json';
  const tools={async mcp__codex_apps__github_fetch({url}){
    let data;if(url.includes('/git/ref/'))data={object:{sha}};
    else if(url.includes('queue/index.json'))data={content:Buffer.from(JSON.stringify({records:[{target:r.target,path}]})).toString('base64')};
    else data={content:Buffer.from(JSON.stringify(raw)).toString('base64')};
    return {structuredContent:{content:JSON.stringify(data)}};
  },async mcp__codex_apps__github_fetch_file({path:p}){const value=p==='queue/index.json'?{records:[{target:r.target,path}]}:raw;return {structuredContent:{sha,encoding:'base64',content:Buffer.from(JSON.stringify(value)).toString('base64')}};}};
  await assert.rejects(register(tools,[{...r,owner:'replacement',handoff_from:'worker'}],{replace:true}),/reconciliation/);
});
test('absence of an exact proof does not make a completed R4 eligible',async()=>{
  const api={async commit(){return {tree:{sha}};},async get(url){if(url.endsWith(sha))return {truncated:false,tree:[{type:'tree',path:'reductions',sha:dep}]};return {truncated:false,tree:[{type:'blob',path:'target.R4.lean',sha:blob}]};},async file(repo,path){if(path.startsWith('reductions'))return {sha:blob,content:Buffer.from('def H1 : Prop := True\ndef H2 : Prop := True').toString('base64')};return {sha};}};
  const closure=await reductionClosure(api,'target',sha);assert.equal(closure.state,'solved');assert.equal(closure.reduction,'reductions/target.R4.lean');
  assert.equal(decide(record(),{...evidence(),closure}).action,'superseded');
});
test('truncated reduction index cannot establish availability',async()=>{
  const api={async commit(){return {tree:{sha}};},async get(){return {truncated:true,tree:[]};}};
  await assert.rejects(reductionClosure(api,'target',sha),/unknown/);
});
test('new own PR event registers exact target without enabling publication',async()=>{
  const data={records:{}},store={async update(fn){fn(data);return {data};}};
  const api={async get(url){return url.includes('/files')?[{filename:'proofs/example.R1.H1.lean'}]:{number:42,user:{login:'Dolcruz'},state:'open',merged:false,head:{sha,ref:'proof-branch'},html_url:'https://github.com/lefttosolve2/open-math-agents/pull/42'};}};
  const result=await admitOwnPr(api,store,42);assert.equal(result.action,'registered');assert.equal(data.records['example.R1.H1'].existing_pr,42);assert.equal(data.records['example.R1.H1'].submission_authorized,false);
});
test('foreign parent event never registers a foreign PR as ours',async()=>{
  const api={async get(){return {user:{login:'other'}};}},store={async update(){throw new Error('Must not write');}};
  assert.equal((await admitOwnPr(api,store,42)).action,'external_parent_only');
});
