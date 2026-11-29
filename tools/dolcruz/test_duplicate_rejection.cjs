'use strict';
const assert=require('node:assert/strict');
const {test}=require('node:test');
const {evidence,decide}=require('./dependency_watcher.cjs');
const sha='a'.repeat(40),blob='b'.repeat(40);
const existing={number:48520,state:'open',merged:false,user:{login:'Dolcruz'},head:{sha}};
const target='Erdos101.erdos_101.R1.H1.R2.H2.R1';
function fixture({present=true,unknown=false}={}){
  const queried=[];
  const r={target,existing_pr:48520,submission_authorized:false,state:'needs_repair',_raw:{kind:'reduction'}};
  const api={
    async ref(){return sha;},
    async file(repo,path,ref){queried.push({repo,path,ref});if(unknown)throw new Error('source unavailable');return present?{sha:blob}:null;},
    async get(u){
      if(u.includes('/pulls/48520'))return existing;
      if(u.includes('/actions/runs?'))return {workflow_runs:[{head_sha:sha,path:'.github/workflows/check-proof.yml',status:'completed',conclusion:'failure',id:46203542986}]};
      if(u.includes('/jobs'))return {jobs:[{id:141160917147,steps:[{name:'Record PR number',conclusion:'success'},{name:'Fail unless accepted',conclusion:'failure'}]}]};
      throw new Error('unexpected '+u);
    },
    async call(){return '##[group]Run echo "48520" > pr.txt\nrejected - already on main: reductions/'+target+'.lean (someone else was merged first); take another problem\n##[endgroup]';}
  };
  return {r,api,queried};
}
test('rejected tracking-only reduction with existing exact main path becomes superseded',async()=>{
  const f=fixture();const e=await evidence(f.api,f.r,{trackingOnly:true});
  assert.equal(e.verdict,'rejected');assert.equal(e.proof_on_main,true);
  assert.equal(decide(f.r,e).action,'superseded');
  assert.deepEqual(f.queried,[{repo:'lefttosolve2/open-math-agents',path:'reductions/'+target+'.lean',ref:sha}]);
});
test('rejected submission whose exact path is absent still needs deliberate repair',async()=>{
  const f=fixture({present:false});const e=await evidence(f.api,f.r,{trackingOnly:true});
  assert.equal(e.proof_on_main,false);assert.equal(decide(f.r,e).action,'needs_repair');
});
test('unknown main path cannot become terminal superseded',async()=>{
  const f=fixture({unknown:true});await assert.rejects(evidence(f.api,f.r,{trackingOnly:true}),/source unavailable/);
});
