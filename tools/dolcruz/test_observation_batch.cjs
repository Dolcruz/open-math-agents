'use strict';
const assert=require('node:assert/strict');
const {test}=require('node:test');
const {watchOnce,GitQueue,Connector,sha256,canonicalToInternal,internalToCanonical,persistObservationBatch}=require('./dependency_watcher.cjs');
const clone=x=>JSON.parse(JSON.stringify(x));
const FORK='Dolcruz/open-math-agents',UPSTREAM='lefttosolve2/open-math-agents';
const head='a'.repeat(40),blob='b'.repeat(40),dependency='c'.repeat(40);
function makeRecord(n) {
  const target=`sample${n}.R1.H1`;
  return {target,owner:'test-worker',state:'submitted',existing_pr:n,expected_head:head,submission_branch:`proof-${n}`,submission_authorized:false,
    proof:{repo:FORK,commit:head,blob,path:`proofs/${target}.lean`,sha256:'d'.repeat(64)},
    validation:{status:'reviewed_for_ci',scope:'canonical',proof_blob:blob},
    dependencies:[{pr:100+n,path:`reductions/sample${n}.R1.lean`,blob:dependency}]};
}

class Fixture {
  constructor(records) {
    this.head=head;this.n=0;this.states=new Map();this.trees=new Map();this.messages=[];this.writes=[];this.moves=0;
    this.records=new Map(records.map(r=>[r.existing_pr,r]));
    const index={records:[]},files={'queue/index.json':index};
    for(const r of records) {
      const path=`queue/records/${sha256(r.target)}.json`,raw=internalToCanonical(r);
      files[path]=raw;index.records.push({target:r.target,path,state:raw.state,pr:raw.submission.pr,parent_prs:[],other_prs:[]});
    }
    this.states.set(head,files);
    const response=x=>({structuredContent:{content:JSON.stringify(x)}});
    this.tools={
      mcp__codex_apps__github_fetch:async({url})=>{
        if(url.includes(`/repos/${FORK}/git/ref/heads/`))return response({object:{sha:this.head}});
        const commit=url.match(/\/git\/commits\/([a-f0-9]{40})$/);
        if(commit)return response({tree:{sha:commit[1]}});
        const pr=url.match(/\/pulls\/(\d+)$/);
        if(pr) {
          const r=this.records.get(Number(pr[1]));assert.ok(r,'unexpected PR '+pr[1]);
          return response({number:r.existing_pr,state:'open',merged:false,user:{login:'Dolcruz'},head:{sha:head,ref:r.submission_branch,repo:{full_name:FORK}},html_url:`https://github.com/${UPSTREAM}/pull/${r.existing_pr}`});
        }
        if(url.includes('/actions/runs?'))return response({workflow_runs:[]});
        throw new Error('Unexpected read '+url);
      },
      mcp__codex_apps__github_fetch_file:async({repository_full_name,path,ref})=>{
        assert.equal(repository_full_name,FORK);const file=this.states.get(ref)?.[path];assert.ok(file,'missing mock file '+path);
        return {structuredContent:{sha:blob,encoding:'base64',content:Buffer.from(JSON.stringify(file)).toString('base64')}};
      },
      mcp__codex_apps__github_create_tree:async({repository_full_name,base_tree_sha,tree_elements})=>{
        assert.equal(repository_full_name,FORK);const sha=(++this.n).toString(16).padStart(40,'0'),files=clone(this.states.get(base_tree_sha));
        for(const f of tree_elements)files[f.path]=JSON.parse(f.content);
        this.trees.set(sha,files);this.writes.push(tree_elements.map(x=>x.path));return response({sha});
      },
      mcp__codex_apps__github_create_commit:async({repository_full_name,parent_sha,tree_sha,message})=>{
        assert.equal(repository_full_name,FORK);assert.ok(this.states.has(parent_sha));this.states.set(tree_sha,this.trees.get(tree_sha));this.messages.push(message);return response({sha:tree_sha});
      },
      mcp__codex_apps__github_update_ref:async({repository_full_name,branch_name,sha,expected_sha,force})=>{
        assert.equal(repository_full_name,FORK);assert.equal(branch_name,'codex/lts-queue');assert.equal(force,false);this.moves++;
        if(this.beforeMove)await this.beforeMove({sha,expected_sha});
        if(expected_sha!==this.head)throw new Error('expected SHA mismatch');this.head=sha;return response({success:true});
      }
    };
  }
  currentRaw(target) {return this.states.get(this.head)[`queue/records/${sha256(target)}.json`];}
  concurrent(change) {
    const files=clone(this.states.get(this.head));change(files);this.head=(++this.n+10000).toString(16).padStart(40,'0');this.states.set(this.head,files);
  }
}

function pendingObservation(r,when='2026-11-29T15:50:00Z') {
  return {r,e:{checked_at:when,verdict:'unknown',existing:{number:r.existing_pr,state:'open',merged:false,user:{login:'Dolcruz'},head:{sha:head}}},d:{action:'pending',reason:'Current head has no terminal rejection'}};
}

test('one reconciliation saves ordinary observations together instead of one Git commit per PR',async()=>{
  const f=new Fixture([1,2,3,4,5].map(makeRecord));
  const result=await watchOnce(f.tools,{apply:true});
  assert.equal(result.checked,5);assert.equal(result.actions,0);assert.equal(f.moves,1);
  assert.equal(f.writes[0].length,6);
  assert.ok(result.results.every(r=>r.action==='pending'));
  for(const r of f.records.values())assert.equal(f.currentRaw(r.target).last_check.existing.head,head);
});

test('full reconciliation checkpoints bounded batches and leaves read-only mode write-free',async()=>{
  const records=Array.from({length:23},(_,i)=>makeRecord(i+1)),f=new Fixture(records);
  await watchOnce(f.tools,{apply:true});assert.equal(f.moves,2);assert.deepEqual(f.writes.map(x=>x.length),[21,4]);
  const ro=new Fixture(records);await watchOnce(ro.tools,{apply:false});assert.equal(ro.moves,0);assert.equal(ro.writes.length,0);
});

test('CAS rebase retains concurrent new artifact, publication hold, current head and added record',async()=>{
  const records=[1,2,3,4,5].map(makeRecord),f=new Fixture(records);let conflicted=false;
  f.beforeMove=async()=>{
    if(conflicted)return;conflicted=true;
    f.concurrent(files=>{
      const at=n=>files[`queue/records/${sha256(records[n-1].target)}.json`];
      at(1).artifact.commit=dependency;at(1).artifact.git_blob_sha=dependency;
      at(2).manual_publication_hold={owner:'sha256:'+'e'.repeat(64),reason:'active_agent_handoff'};
      at(3).submission.head_sha=dependency;
      const extra=makeRecord(6),path=`queue/records/${sha256(extra.target)}.json`;
      files[path]=internalToCanonical(extra);files['queue/index.json'].records.push({target:extra.target,path,state:'submitted',pr:6,parent_prs:[],other_prs:[]});
    });
  };
  const result=await watchOnce(f.tools,{apply:true});assert.equal(result.actions,0);assert.equal(f.moves,2);
  assert.equal(f.currentRaw(records[0].target).artifact.git_blob_sha,dependency);
  assert.equal(f.currentRaw(records[0].target).last_check,undefined);
  assert.ok(f.currentRaw(records[1].target).manual_publication_hold);
  assert.equal(f.currentRaw(records[1].target).last_check,undefined);
  assert.equal(f.currentRaw(records[2].target).submission.head_sha,dependency);
  assert.equal(f.currentRaw(records[2].target).last_check,undefined);
  assert.ok(f.currentRaw(records[3].target).last_check);
  assert.ok(f.currentRaw(records[4].target).last_check);
  assert.equal(f.states.get(f.head)['queue/index.json'].records.length,6);
});

test('batch preserves newly terminal state, reserved intent, withdrawn conditional authorization and newer evidence',async()=>{
  const records=[1,2,3,4,5].map(makeRecord),f=new Fixture(records),store=new GitQueue(new Connector(f.tools));
  const snapshot=await store.load(),observed=Object.values(snapshot.data.records),batch=observed.map(r=>pendingObservation(r));
  f.concurrent(files=>{
    const at=n=>files[`queue/records/${sha256(records[n-1].target)}.json`];
    at(1).state='merged';
    at(2).connector_lock={token:'new-worker',stage:'ambiguous',intended_head:dependency};
    at(3).auto_submit=false;at(3).auto_submit_after_release=true;at(3).release_after_prs=[98934];
    at(4).last_check={checked_at:'2026-11-29T15:51:00Z',existing:{head:dependency}};
  });
  await store.update(q=>persistObservationBatch(q,batch),'Check test batch',records.map(r=>r.target));
  assert.equal(f.currentRaw(records[0].target).state,'merged');
  assert.equal(f.currentRaw(records[1].target).connector_lock.token,'new-worker');
  assert.equal(f.currentRaw(records[2].target).auto_submit,false);assert.equal(f.currentRaw(records[2].target).auto_submit_after_release,true);
  assert.equal(f.currentRaw(records[3].target).last_check.existing.head,dependency);
  assert.ok(f.currentRaw(records[4].target).last_check);
});

test('a changed owner is a changed handoff and an all-stale batch writes nothing',async()=>{
  const r=makeRecord(1),f=new Fixture([r]),store=new GitQueue(new Connector(f.tools)),snapshot=await store.load(),observed=snapshot.data.records[r.target];
  f.concurrent(files=>{files[`queue/records/${sha256(r.target)}.json`].owner='sha256:'+'f'.repeat(64);});
  const before=f.head;
  assert.equal(await store.update(q=>persistObservationBatch(q,[pendingObservation(observed)]),'Check stale',[r.target]),null);
  assert.equal(f.head,before);assert.equal(f.moves,0);
});

test('recovering a durable publication intent keeps its immediate per-target write',async()=>{
  const records=[1,2,3].map(makeRecord);records[1].state='blocked';records[1].action_lock={token:'intent',stage:'ambiguous',expires_at:null,intended_head:head};
  const f=new Fixture(records),result=await watchOnce(f.tools,{apply:true});
  assert.equal(result.actions,0);assert.equal(f.moves,3);
  assert.deepEqual(f.messages,['Check 1 proof queue record(s)','Recover sample2.R1.H1','Check 1 proof queue record(s)']);
  assert.equal(f.currentRaw(records[1].target).connector_lock,undefined);
  assert.equal(f.currentRaw(records[1].target).submission.pr,2);
});

test('an exhausted batch CAS is reported as unsaved and never overwrites a concurrent head',async()=>{
  const records=[1,2].map(makeRecord),f=new Fixture(records);
  f.beforeMove=async()=>f.concurrent(files=>{files.marker='concurrent writer';});
  const result=await watchOnce(f.tools,{apply:true});
  assert.equal(f.moves,4);assert.equal(result.actions,0);
  assert.equal(result.results.filter(r=>r.action==='blocked'&&/batch was not saved/.test(r.reason)).length,2);
  for(const r of records)assert.equal(f.currentRaw(r.target).last_check,undefined);
  assert.equal(f.states.get(f.head).marker,'concurrent writer');
});
