'use strict';
const assert=require('node:assert/strict');
const {test}=require('node:test');
const {validateRecord,decide,base64text,sha256,canonicalToInternal,internalToCanonical,Connector,GitQueue,publish,currentVerdict,canonicalLogVerdict,register,reductionClosure,admitOwnPr,unwrap,submissionBody,evidence:collectEvidence,persistObservation}=require('./dependency_watcher.cjs');
const sha='a'.repeat(40),blob='b'.repeat(40),dep='c'.repeat(40);
function record(){return {target:'example.R1.H1',owner:'worker',submission_authorized:true,proof:{repo:'Dolcruz/open-math-agents',commit:sha,blob,path:'proofs/example.R1.H1.lean'},validation:{status:'local_pass',scope:'standalone',proof_blob:blob},body:'Lease: none\nAgent: codex\nModel: GPT-6 Astra Pro\n',dependencies:[{pr:1,path:'reductions/example.R1.lean',blob:dep}]};}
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

test('public projection excludes local paths, raw worker IDs and prepared bodies',()=>{
  const r=record();r.body='PRIVATE PREPARED BODY';r.previous_note='PRIVATE NOTE';r.local_checkpoint={path:'/workspace/private'};r._raw={private_note:'SECRET',local_artifact:{path:'/workspace/local'},provenance:['private'],potential_points:8};
  const raw=internalToCanonical(r),json=JSON.stringify(raw);
  assert.equal(raw.owner,'sha256:'+sha256('worker'));
  for(const secret of ['PRIVATE','SECRET','/workspace','prepared','"body"','"provenance"'])assert.equal(json.includes(secret),false);
});
test('generated body accurately discloses standalone and CI-only verification',()=>{
  const r=record();assert.match(submissionBody(r),/standalone Lean/);assert.match(submissionBody(r),/Full canonical import-chain verification is left/);
  r.validation.status='reviewed_for_ci';assert.match(submissionBody(r),/has not been kernel-compiled locally/);
});
test('double structured connector responses unwrap',()=>{
  assert.deepEqual(unwrap({structuredContent:{structuredContent:{content:JSON.stringify({sha})}}}),{sha});
  assert.deepEqual(unwrap({content:[{type:'text',text:JSON.stringify({structuredContent:{content:JSON.stringify({number:12})}})}]}),{number:12});
});
test('recursive wrapper decoding preserves actual GitHub file content metadata',()=>{
  const file={sha,encoding:'base64',content:Buffer.from('Lean source').toString('base64'),type:'file'};
  assert.deepEqual(unwrap({structuredContent:{content:JSON.stringify(file)}}),file);
  assert.deepEqual(unwrap({structuredContent:file}),file);
});
test('false mutation responses are not successful CAS updates',()=>{
  assert.throws(()=>unwrap({structuredContent:{success:false}}),/unsuccessful mutation/);
  assert.throws(()=>unwrap({structuredContent:{updated:false}}),/unsuccessful mutation/);
});
test('even a merged PR of another author is never treated as our credit',()=>{
  assert.equal(decide(record(),{existing:{...existing,merged:true,user:{login:'other'}}}).action,'blocked');
});
test('HTTP403 preserves the exact prepared branch for browser handoff',async()=>{
  const f=publicationFixture(),call=f.api.call;
  f.api.call=async(name,args)=>{if(name.endsWith('create_pull_request'))throw new Error('GitHub API error 403: resource not accessible');return call(name,args);};
  const r=await publish(f.api,f.store,f.r,{},'worker');
  assert.equal(r.requires_browser,true);assert.equal(r.ambiguous,false);
  assert.ok(f.state.records[f.r.target].submission_branch);assert.ok(f.state.records[f.r.target].last_action.requires_browser);
  assert.equal(decide(f.state.records[f.r.target],evidence()).action,'browser_handoff');
});
test('existing branch compare uses the supported connector and verifies blob separately',async()=>{
  const f=publicationFixture(),get=f.api.get,call=f.api.call;
  f.api.get=async u=>u.includes('/git/ref/')?{object:{sha}}:get(u);
  f.api.call=async(name,args)=>{if(name.endsWith('compare_commits')){f.calls.push(name);return {files:[{filename:f.r.proof.path}]};}return call(name,args);};
  const r=await publish(f.api,f.store,f.r,{},'worker');assert.equal(r.pr,88);assert.ok(f.calls.some(n=>n.endsWith('compare_commits')));
});
test('passed open own PR is checked against a rival proof already on main',async()=>{
  const r={...record(),existing_pr:7};
  const api={async ref(){return sha},async file(){return {sha:blob}},async get(u){
    if(u.includes('/pulls/7'))return existing;
    if(u.includes('/actions/runs?'))return {workflow_runs:[{head_sha:sha,path:'.github/workflows/check-proof.yml',status:'completed',conclusion:'success',id:5}]};
    if(u.includes('/jobs'))return {jobs:[{steps:[{name:'Compile and audit axioms',conclusion:'success'},{name:'Fail unless accepted',conclusion:'success'}]}]};
    throw new Error(u);
  }};
  const e=await collectEvidence(api,r);assert.equal(e.verdict,'accepted');assert.equal(decide(r,e).action,'superseded');
});
test('coordinator-held proof retains its waiting state',()=>{
  const r={...record(),submission_authorized:false,state:'waiting_competitor'};
  assert.equal(decide(r,evidence()).state,'waiting_competitor');
});
test('stale observation cannot overwrite a newer terminal Git record',async()=>{
  for(const state of ['merged','superseded','closed']) {
    const api=new MockGit(),store=new GitQueue(api),r={...record(),state:'submitted',existing_pr:7};
    await store.update(q=>{q.records[r.target]=r;return q;});
    const observed=(await store.load()).data.records[r.target];
    await store.update(q=>{q.records[r.target].state=state;return q;});
    const head=api.head;
    assert.equal(await store.update(q=>persistObservation(q,observed,{existing,verdict:'pending'},{action:'pending'})),null);
    assert.equal(api.head,head);assert.equal((await store.load()).data.records[r.target].state,state);
  }
});
test('stale observations cannot replace a changed handoff or newer acceptance',()=>{
  const observed={...record(),state:'submitted',existing_pr:7,expected_head:sha};
  const changes=[r=>{r.existing_pr=8},r=>{r.expected_head=dep},r=>{r.proof.blob=dep},r=>{r.proof.commit=dep},r=>{r.submission_authorized=false},r=>{r.release_after_prs=[98574]},r=>{r.state='kernel_accepted'}];
  for(const change of changes){const cur=structuredClone(observed);change(cur);const before=structuredClone(cur);assert.equal(persistObservation({records:{[cur.target]:cur}},observed,{existing,verdict:'pending'},{action:'pending'}),null);assert.deepEqual(cur,before);}
});
test('older same-state observations cannot replace newer evidence',()=>{
  const observed={...record(),state:'submitted'},cur=structuredClone(observed);
  cur.last_check={checked_at:'2026-11-29T15:00:02Z',existing:{head:dep}};
  assert.equal(persistObservation({records:{[cur.target]:cur}},observed,{checked_at:'2026-11-29T15:00:01Z',existing},{action:'pending'}),null);
  assert.equal(cur.last_check.existing.head,dep);
});
test('verified recovery retires only its observed intent and matching PR head',()=>{
  const observed={...record(),state:'blocked',submission_branch:'codex/proof',expected_head:sha,action_lock:{token:'old-intent',stage:'ambiguous',intended_head:blob}};
  const e={checked_at:'2026-11-29T15:00:02Z',recovered_submission:true,existing:{...existing,head:{sha:blob,ref:'codex/proof',repo:{full_name:'Dolcruz/open-math-agents'}}}};
  const cur={...structuredClone(observed),existing_pr:7,expected_head:blob,state:'submitted'},q={records:{[cur.target]:cur}};
  assert.equal(persistObservation(q,observed,e,{action:'pending'}),q);assert.equal(cur.action_lock,undefined);assert.equal(cur.existing_pr,7);assert.equal(cur.expected_head,blob);
  const replaced=structuredClone(observed);replaced.action_lock.token='new-worker';
  assert.equal(persistObservation({records:{[replaced.target]:replaced}},observed,e,{action:'pending'}),null);assert.equal(replaced.action_lock.token,'new-worker');
  const changed=structuredClone(observed);changed.proof.blob=dep;
  assert.equal(persistObservation({records:{[changed.target]:changed}},observed,e,{action:'pending'}),null);
});
test('unchanged observations still persist their new decision',()=>{
  const observed={...record(),state:'submitted',existing_pr:7},cur=structuredClone(observed),q={records:{[cur.target]:cur}};
  assert.equal(persistObservation(q,observed,{existing,verdict:'accepted'},{action:'accepted'}),q);
  assert.equal(cur.state,'kernel_accepted');assert.equal(cur.last_check.verdict,'accepted');
});
test('release gates require positive PR IDs and survive public projection',()=>{
  const r={...record(),release_after_prs:[98574]};
  assert.doesNotThrow(()=>validateRecord(r));assert.deepEqual(canonicalToInternal(internalToCanonical(r)).release_after_prs,[98574]);
  for(const invalid of [[0],[-1],[1.5],['98574'],[Number.MAX_SAFE_INTEGER+1],'98574'])assert.throws(()=>validateRecord({...r,release_after_prs:invalid}),/positive PR/);
});
test('unknown or unmerged release gate blocks otherwise ready child',()=>{
  const r={...record(),release_after_prs:[98574]};
  assert.equal(decide(r,evidence()).action,'waiting_dependency');
  assert.equal(decide(r,{...evidence(),release_ready:false}).action,'waiting_dependency');
  assert.equal(decide(r,{...evidence(),release_ready:true}).action,'submit');
});
test('release gate checks merge status without treating a proof PR as a Lean dependency',async()=>{
  const f=publicationFixture(),get=f.api.get,r=f.r;
  r.release_after_prs=[98574];let merged=false;
  f.api.get=async url=>url.includes('/pulls/98574')?{number:98574,state:'closed',merged,merge_commit_sha:sha}:get(url);
  const held=await collectEvidence(f.api,r);assert.equal(held.release_ready,false);assert.equal(held.dependencies,undefined);assert.equal(decide(r,held).action,'waiting_dependency');
  merged=true;const released=await collectEvidence(f.api,r);assert.equal(released.release_ready,true);assert.deepEqual(released.dependencies.map(d=>d.pr),[1]);assert.equal(decide(r,released).action,'submit');
});
test('release PRs participate in indexed event selection',async()=>{
  const api=new MockGit(),store=new GitQueue(api),r={...record(),release_after_prs:[98574]};
  await store.update(q=>{q.records[r.target]=r;return q;});
  const snapshot=await store.load({prNumbers:[98574]});assert.deepEqual(snapshot.data.index.records[0].parent_prs,[1,98574]);assert.deepEqual(snapshot.data.records[r.target].release_after_prs,[98574]);
});
test('a newly added release gate fences a worker before publication',async()=>{
  const f=publicationFixture(),create=f.api.newCommit;
  f.api.newCommit=async(...args)=>{const commit=await create(...args);f.state.records[f.r.target].release_after_prs=[98574];return commit;};
  const result=await publish(f.api,f.store,f.r,{},'worker');assert.equal(result.action,'blocked');assert.match(result.reason,/handoff changed/);assert.deepEqual(f.calls,[]);
});
test('bridge-only review does not claim a full local artifact compilation',()=>{
  const r=record();r.validation.status='reviewed_for_ci';
  const body=submissionBody(r);assert.match(body,/not been kernel-compiled locally/);assert.match(body,/official CI must check the full canonical file/);assert.doesNotMatch(body,/artifact passed/);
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

function gitReadFixture() {
  const crypto=require('node:crypto'),root='d'.repeat(40),queue='e'.repeat(40),records='f'.repeat(40),toolsTree='1'.repeat(40),dolcruz='2'.repeat(40);
  const contents={'queue/index.json':'{\n  "records": [],\n  "label": "H₁ → H₂"\n}\n\n','queue/records/one.json':'{ "target": "one" }\n','queue/records/two.json':'{  "target": "two"  }\n','tools/dolcruz/dependency_watcher.cjs':'/* α → β */\nmodule.exports = {};\n'};
  const blobOf=text=>crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+Buffer.byteLength(text)+'\0'),Buffer.from(text)])).digest('hex');
  const blobs=new Map(Object.values(contents).map(text=>[blobOf(text),text])),entries=path=>({path:path.split('/').at(-1),type:'blob',mode:'100644',sha:blobOf(contents[path])});
  const trees=new Map([[root,[{path:'queue',type:'tree',sha:queue},{path:'tools',type:'tree',sha:toolsTree}]],[queue,[entries('queue/index.json'),{path:'records',type:'tree',sha:records}]],[records,[entries('queue/records/one.json'),entries('queue/records/two.json')]],[toolsTree,[{path:'dolcruz',type:'tree',sha:dolcruz}]],[dolcruz,[entries('tools/dolcruz/dependency_watcher.cjs')]]]);
  const calls={primary:0,urls:[],blobs:[]};
  const tools={async mcp__codex_apps__github_fetch_file(){calls.primary++;const error=new Error('HTTP 429 haproxy queue timeout');error.status=429;throw error;},
    async mcp__codex_apps__github_fetch({url}){calls.urls.push(url);const value=url.includes('/git/commits/')?{sha,tree:{sha:root}}:{sha:url.split('/').at(-1),truncated:false,tree:trees.get(url.split('/').at(-1))};return {structuredContent:{content:JSON.stringify(value)}};},
    async mcp__codex_apps__github_fetch_blob({blob_sha}){calls.blobs.push(blob_sha);return {structuredContent:{content:blobs.get(blob_sha)}};}};
  return {tools,calls,contents,blobs,trees,root,queue,records,blobOf,api:new Connector(tools)};
}
test('transient queue fallback preserves exact JSON whitespace, Unicode bytes and Git SHA',async()=>{
  const f=gitReadFixture(),path='queue/index.json',file=await f.api.file('Dolcruz/open-math-agents',path,sha);
  assert.equal(file.sha,f.blobOf(f.contents[path]));assert.equal(file.encoding,'base64');assert.equal(file.size,Buffer.byteLength(f.contents[path]));assert.equal(file.content,Buffer.from(f.contents[path]).toString('base64'));assert.equal(base64text(file.content),f.contents[path]);
});
test('one timeout uses shared immutable trees for subsequent queue and tool reads',async()=>{
  const f=gitReadFixture();for(const path of Object.keys(f.contents))await f.api.file('Dolcruz/open-math-agents',path,sha);
  await f.api.file('Dolcruz/open-math-agents','queue/index.json',sha);
  assert.equal(f.calls.primary,1);assert.equal(f.calls.blobs.length,4);
  assert.equal(f.calls.urls.filter(u=>u.endsWith('/git/commits/'+sha)).length,1);
  for(const tree of [f.root,f.queue,f.records])assert.equal(f.calls.urls.filter(u=>u.endsWith('/git/trees/'+tree)).length,1);
});
test('fallback also accepts base64 blob metadata after verifying the actual content hash',async()=>{
  const f=gitReadFixture();f.tools.mcp__codex_apps__github_fetch_blob=async({blob_sha})=>({structuredContent:{structuredContent:{sha:blob_sha,encoding:'base64',content:Buffer.from(f.blobs.get(blob_sha)).toString('base64')}}});
  const file=await f.api.file('Dolcruz/open-math-agents','queue/index.json',sha);assert.equal(base64text(file.content),f.contents['queue/index.json']);
});
test('wrong Git blob bytes or metadata cannot be cached as the pinned file',async()=>{
  for(const kind of ['bytes','metadata']) {
    const f=gitReadFixture();f.tools.mcp__codex_apps__github_fetch_blob=async()=>({structuredContent:kind==='bytes'?{content:'{ "records": [] }\n'}:{sha:blob,encoding:'base64',content:Buffer.from(f.contents['queue/index.json']).toString('base64')}});
    await assert.rejects(f.api.file('Dolcruz/open-math-agents','queue/index.json',sha),/does not match/);assert.equal(f.api.cache.has(`file:Dolcruz/open-math-agents:${sha}:queue/index.json`),false);
  }
});
test('fallback excludes other repositories, statements, mutable refs and traversal',async()=>{
  for(const [repo,path,ref] of [['other/repo','queue/index.json',sha],['Dolcruz/open-math-agents','statements/example.lean',sha],['Dolcruz/open-math-agents','queue/index.json','codex/lts-queue'],['Dolcruz/open-math-agents','queue/../proofs/example.lean',sha]]) {
    const f=gitReadFixture();await assert.rejects(f.api.file(repo,path,ref),/429/);assert.deepEqual(f.calls.urls,[]);assert.deepEqual(f.calls.blobs,[]);
  }
});
test('permission and nontransient failures do not invoke the fallback',async()=>{
  for(const [message,status] of [['Permission denied; timeout while checking',403],['Forbidden 403 timeout',undefined],['Unexpected backend response',undefined]]) {
    const f=gitReadFixture();f.tools.mcp__codex_apps__github_fetch_file=async()=>{const e=new Error(message);e.status=status;throw e;};
    await assert.rejects(f.api.file('Dolcruz/open-math-agents','queue/index.json',sha));assert.deepEqual(f.calls.urls,[]);
  }
});
test('verified absence requires a complete tree and respects missing=false',async()=>{
  const f=gitReadFixture();assert.equal(await f.api.file('Dolcruz/open-math-agents','queue/absent.json',sha,true),null);
  await assert.rejects(f.api.file('Dolcruz/open-math-agents','queue/absent.json',sha,false),/absent from the complete/);assert.deepEqual(f.calls.blobs,[]);
});
test('a truncated tree or failed tree lookup never becomes a missing file',async()=>{
  for(const failure of ['truncated','404']) {
    const f=gitReadFixture(),get=f.tools.mcp__codex_apps__github_fetch;
    f.tools.mcp__codex_apps__github_fetch=async args=>{if(args.url.includes('/git/trees/')){if(failure==='404')return {isError:true,content:[{type:'text',text:'HTTP 404 Git tree not found'}]};return {structuredContent:{sha:f.root,truncated:true,tree:[]}};}return get(args);};
    await assert.rejects(f.api.file('Dolcruz/open-math-agents','queue/index.json',sha,true));assert.deepEqual(f.calls.blobs,[]);
  }
});
test('fallback blob errors are preserved without retries or inferred absence',async()=>{
  const f=gitReadFixture();let attempts=0;
  f.tools.mcp__codex_apps__github_fetch_blob=async()=>{attempts++;return {isError:true,content:[{type:'text',text:'HTTP 429 blob timeout'}]};};
  await assert.rejects(f.api.file('Dolcruz/open-math-agents','queue/index.json',sha,true),/429/);assert.equal(attempts,1);assert.equal(f.calls.primary,1);
});
test('ReadTimeout and ConnectTimeout primary failures enter the same bounded fallback',async()=>{
  for(const name of ['ReadTimeout','ConnectTimeout']) {
    const f=gitReadFixture();let attempts=0;
    f.tools.mcp__codex_apps__github_fetch_file=async()=>{attempts++;throw new Error(name+': request expired');};
    const file=await f.api.file('Dolcruz/open-math-agents','queue/index.json',sha);
    assert.equal(base64text(file.content),f.contents['queue/index.json']);assert.equal(attempts,1);assert.equal(f.calls.blobs.length,1);
  }
});

function conditionalRecord() {
  const r={...record(),auto_submit_after_release:true,release_after_prs:[98574]};
  r.proof.sha256='d'.repeat(64);
  r.validation.canonical={mode:'standalone_kernel',lint_passed:true,source_fidelity_passed:true,proof_sha256:r.proof.sha256};
  return r;
}
test('conditional public records remain disabled for an older auto_submit-only reader',()=>{
  const raw=internalToCanonical(conditionalRecord()),olderReader=record=>record.auto_submit===true;
  assert.equal(raw.auto_submit,false);assert.equal(raw.auto_submit_after_release,true);assert.equal(olderReader(raw),false);
  const current=canonicalToInternal(raw);assert.equal(current.submission_authorized,true);assert.equal(current.auto_submit_after_release,true);
});
test('conditional authorization survives projection while still requiring the actual release',()=>{
  let r=conditionalRecord();
  for(let i=0;i<3;i++) {
    const raw=internalToCanonical(r);assert.equal(raw.auto_submit,false);assert.equal(raw.auto_submit_after_release,true);
    r=canonicalToInternal(raw);assert.deepEqual(r.release_after_prs,[98574]);assert.doesNotThrow(()=>validateRecord(r));
  }
  assert.equal(decide(r,evidence()).action,'waiting_dependency');
  assert.equal(decide(r,{...evidence(),release_ready:false}).action,'waiting_dependency');
  assert.equal(decide(r,{...evidence(),release_ready:true}).action,'submit');
  assert.equal(decide(r,{...evidence(),release_ready:true,source_ready:false}).action,'blocked');
});
test('conditional publication without a release PR is invalid',()=>{
  for(const release_after_prs of [undefined,[]])assert.throws(()=>validateRecord({...record(),auto_submit_after_release:true,release_after_prs}),/requires at least one release PR/);
});
test('deliberately disabling normalized authorization cannot revive a conditional flag from raw data',()=>{
  const r=canonicalToInternal(internalToCanonical(conditionalRecord()));r.submission_authorized=false;
  assert.equal(r._raw.auto_submit_after_release,true);
  const raw=internalToCanonical(r);assert.equal(raw.auto_submit,false);assert.equal(raw.auto_submit_after_release,undefined);
  const back=canonicalToInternal(raw);assert.equal(back.submission_authorized,false);assert.equal(back.auto_submit_after_release,false);
});
test('admitting an already-submitted own PR clears conditional publication authorization',async()=>{
  const r=canonicalToInternal(internalToCanonical(conditionalRecord())),data={records:{[r.target]:r}},store={async update(fn){fn(data);return {data};}};
  const api={async get(url){return url.includes('/files')?[{filename:r.proof.path}]:{number:42,user:{login:'Dolcruz'},state:'open',merged:false,head:{sha,ref:'proof-branch'},html_url:'https://github.com/lefttosolve2/open-math-agents/pull/42'};}};
  assert.equal((await admitOwnPr(api,store,42)).action,'registered');assert.equal(r.submission_authorized,false);assert.equal(r.auto_submit_after_release,false);
  const raw=internalToCanonical(r);assert.equal(raw.auto_submit,false);assert.equal(raw.auto_submit_after_release,undefined);
});
test('stale observations cannot restore a withdrawn conditional publication flag',()=>{
  const observed={...conditionalRecord(),state:'waiting_dependency'},cur=structuredClone(observed);
  cur.auto_submit_after_release=false;
  assert.equal(persistObservation({records:{[cur.target]:cur}},observed,{...evidence(),release_ready:false},{action:'waiting_dependency'}),null);
  assert.equal(cur.auto_submit_after_release,false);
});
test('withdrawal or replacement of conditional authorization fences the stale publisher',async()=>{
  for(const remainAuthorized of [false,true]) {
    const f=publicationFixture();f.r.auto_submit_after_release=true;f.r.release_after_prs=[98574];
    Object.assign(f.state.records[f.r.target],{auto_submit_after_release:true,release_after_prs:[98574]});
    const get=f.api.get,create=f.api.newCommit;
    f.api.get=async url=>url.includes('/pulls/98574')?{number:98574,merged:true,merge_commit_sha:sha}:get(url);
    f.api.newCommit=async(...args)=>{const commit=await create(...args);const cur=f.state.records[f.r.target];cur.auto_submit_after_release=false;cur.submission_authorized=remainAuthorized;return commit;};
    const result=await publish(f.api,f.store,f.r,{},'worker');assert.equal(result.action,'blocked');assert.match(result.reason,/handoff changed/);assert.deepEqual(f.calls,[]);
    assert.equal(f.state.records[f.r.target].auto_submit_after_release,false);
  }
});

