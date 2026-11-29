'use strict';
const assert=require('node:assert/strict');
const {test}=require('node:test');
const crypto=require('node:crypto');
const {Connector,FORK,UPSTREAM,base64text}=require('./dependency_watcher.cjs');
const COMMIT='a'.repeat(40),ROOT='b'.repeat(40),PROOFS='c'.repeat(40),QUEUE='d'.repeat(40);
const DEFAULT_TARGET="Example.value'.R2.H1";
const proofText='import OMAReductions.R_Example_R2\n\n-- exact bytes: α → β\ntheorem h₁ : True := by trivial\n\n';
const blobOf=text=>crypto.createHash('sha1').update(Buffer.concat([
  Buffer.from('blob '+Buffer.byteLength(text)+'\0'),Buffer.from(text)
])).digest('hex');

function fixture(target=DEFAULT_TARGET) {
  const path=`proofs/${target}.lean`,blob=blobOf(proofText),queueText='{ "records": [] }\n',queueBlob=blobOf(queueText);
  const trees=new Map([
    [ROOT,{sha:ROOT,truncated:false,tree:[{path:'proofs',type:'tree',mode:'040000',sha:PROOFS},{path:'queue',type:'tree',mode:'040000',sha:QUEUE}]}],
    [PROOFS,{sha:PROOFS,truncated:false,tree:[{path:target+'.lean',type:'blob',mode:'100644',sha:blob}]}],
    [QUEUE,{sha:QUEUE,truncated:false,tree:[{path:'index.json',type:'blob',mode:'100644',sha:queueBlob}]}]
  ]);
  const commits=new Map([[COMMIT,{sha:COMMIT,tree:{sha:ROOT}}]]),blobs=new Map([[blob,proofText],[queueBlob,queueText]]);
  const calls={primary:[],git:[],blob:[]};
  const tools={
    async mcp__codex_apps__github_fetch_file(args){
      calls.primary.push(args);const e=new Error('HTTP 429 haproxy queue timeout');e.status=429;throw e;
    },
    async mcp__codex_apps__github_fetch({url}){
      calls.git.push(url);const sha=url.split('/').at(-1);
      const value=url.includes('/git/commits/')?commits.get(sha):trees.get(sha);
      assert.ok(value,`unexpected Git read: ${url}`);
      return {structuredContent:{content:JSON.stringify(value)}};
    },
    async mcp__codex_apps__github_fetch_blob(args){calls.blob.push(args);return {structuredContent:{content:blobs.get(args.blob_sha)}};}
  };
  return {api:new Connector(tools),tools,calls,path,blob,trees,commits,blobs};
}

test('429 on an exact own-fork immutable proof recovers verified Unicode bytes and caches them',async()=>{
  const f=fixture(),file=await f.api.file(FORK,f.path,COMMIT,true);
  assert.equal(file.sha,f.blob);assert.equal(file.size,Buffer.byteLength(proofText));
  assert.equal(file.encoding,'base64');assert.equal(file.content,Buffer.from(proofText).toString('base64'));
  assert.equal(base64text(file.content),proofText);assert.equal(f.calls.primary.length,1);
  assert.equal(f.calls.git.length,3);assert.equal(f.calls.blob.length,1);
  assert.equal(f.calls.primary[0].ref,COMMIT);
  assert.deepEqual(f.calls.blob[0],{repository_full_name:FORK,blob_sha:f.blob});
  assert.equal(await f.api.file(FORK,f.path,COMMIT),file);
  assert.equal(f.calls.primary.length,1);assert.equal(f.calls.git.length,3);assert.equal(f.calls.blob.length,1);
});

test('a queue timeout enables the same bounded proof fallback without repeating primary timeouts',async()=>{
  const f=fixture();await f.api.file(FORK,'queue/index.json',COMMIT);
  const file=await f.api.file(FORK,f.path,COMMIT);
  assert.equal(file.sha,f.blob);assert.equal(f.calls.primary.length,1);
  assert.equal(f.calls.git.filter(x=>x.endsWith('/git/commits/'+COMMIT)).length,1);
  assert.equal(f.calls.git.filter(x=>x.endsWith('/git/trees/'+ROOT)).length,1);
  assert.equal(f.calls.git.filter(x=>x.endsWith('/git/trees/'+PROOFS)).length,1);
});

test('proof scope accepts the existing target grammar and exact 1-to-400 character boundaries',async()=>{
  for(const target of ['x',DEFAULT_TARGET,'oeis-a260481','A_1.part_2', 'x'.repeat(400)]) {
    const f=fixture(target);assert.equal((await f.api.file(FORK,f.path,COMMIT)).sha,f.blob);
  }
});

test('mutable refs, other repositories and malformed proof paths never use Git fallback even after activation',async()=>{
  const cases=[
    [UPSTREAM,`proofs/${DEFAULT_TARGET}.lean`,COMMIT],['someone/open-math-agents',`proofs/${DEFAULT_TARGET}.lean`,COMMIT],
    [FORK,`proofs/${DEFAULT_TARGET}.lean`,'main'],[FORK,`proofs/${DEFAULT_TARGET}.lean`,'refs/heads/prepared'],
    [FORK,`proofs/${DEFAULT_TARGET}.lean`,'a'.repeat(39)],[FORK,`proofs/${DEFAULT_TARGET}.lean`,'a'.repeat(41)],
    [FORK,`proofs/${DEFAULT_TARGET}.lean`,'A'.repeat(40)],[FORK,`proofs/${DEFAULT_TARGET}.lean`,'g'.repeat(40)],
    [FORK,`proofs/${DEFAULT_TARGET}.lean`,COMMIT+'\n'],[FORK,`proofs/${DEFAULT_TARGET}.lean`,COMMIT+'\r'],
    [FORK,`proofs/${DEFAULT_TARGET}.lean`,COMMIT+'\u2028'],[FORK,`proofs/${DEFAULT_TARGET}.lean`,new String(COMMIT)],
    ...['proofs/sub/Target.lean','proofs/../queue/index.json','proofs//Target.lean','/proofs/Target.lean',
      'proofs/Target\\Child.lean','proofs/Target%2FChild.lean','proofs/%2e%2e.lean','proofs/Target.lean?raw=1',
      'proofs/.lean','proofs/Target.LEAN','proofs/Target.lean.bak','proofs/has space.lean',
      'proofs/example\n.lean','proofs/example\r.lean','proofs/example\u2028.lean','proofs/Target.lean\n',
      'proofs/'+ 'x'.repeat(401)+'.lean','statements/Target.lean','reductions/Target.R1.lean',
      'tools/not-dolcruz/Target.lean'].map(path=>[FORK,path,COMMIT])
  ];
  for(const active of [false,true])for(const [repo,path,ref] of cases) {
    const f=fixture();if(active)await f.api.file(FORK,'queue/index.json',COMMIT);
    const before={git:f.calls.git.length,blob:f.calls.blob.length,primary:f.calls.primary.length};
    await assert.rejects(f.api.file(repo,path,ref),/429/);
    assert.equal(f.calls.git.length,before.git,JSON.stringify({repo,path,ref,active}));
    assert.equal(f.calls.blob.length,before.blob);assert.equal(f.calls.primary.length,before.primary+1);
  }
});

test('supported transient timeout forms recover exact proof files once',async()=>{
  for(const [message,status] of [['HTTP 429 haproxy queue timeout',429],['ReadTimeout: request expired',undefined],
    ['ConnectTimeout: request expired',undefined],['Request timed out',undefined]]) {
    const f=fixture();f.tools.mcp__codex_apps__github_fetch_file=async args=>{f.calls.primary.push(args);const e=new Error(message);e.status=status;throw e;};
    assert.equal((await f.api.file(FORK,f.path,COMMIT)).sha,f.blob);assert.equal(f.calls.primary.length,1);
  }
});

test('authorization failures win over transient text, status429 and inferred404 absence',async()=>{
  const cases=[['permission denied; timeout',401],['backend timeout',403],['HTTP 401; HTTP 429',429],
    ['HTTP 403; HTTP 429 haproxy timeout',429],['HTTP 403 not found; timeout',404],
    ['Unauthorized; request timed out',undefined],['Forbidden while processing timeout',undefined],
    ['Permission denied; ReadTimeout',undefined],['Access denied; ConnectTimeout',undefined],
    ['Resource not accessible by integration; timeout',undefined],['Bad credentials; timeout',undefined],
    ['Requires authentication; timeout',undefined],['Authentication required; timeout',undefined]];
  for(const missing of [false,true])for(const [message,status] of cases) {
    const f=fixture(),e=new Error(message);e.status=status;
    f.tools.mcp__codex_apps__github_fetch_file=async args=>{f.calls.primary.push(args);throw e;};
    await assert.rejects(f.api.file(FORK,f.path,COMMIT,missing),err=>err===e);
    assert.equal(f.api.gitReadFallback,false);assert.deepEqual(f.calls.git,[]);assert.deepEqual(f.calls.blob,[]);
  }
  const f=fixture();f.tools.mcp__codex_apps__github_fetch_file=async()=>({isError:true,content:[{type:'text',text:'403 resource not accessible: not found; 429 timeout'}]});
  await assert.rejects(f.api.file(FORK,f.path,COMMIT,true),/403/);assert.deepEqual(f.calls.git,[]);
});

test('ordinary primary404 respects missing while nontransient errors never enter proof fallback',async()=>{
  for(const missing of [false,true]) {
    const f=fixture();f.tools.mcp__codex_apps__github_fetch_file=async()=>({isError:true,content:[{type:'text',text:'HTTP 404 Not Found'}]});
    if(missing)assert.equal(await f.api.file(FORK,f.path,COMMIT,true),null);
    else await assert.rejects(f.api.file(FORK,f.path,COMMIT),/404/);
    assert.deepEqual(f.calls.git,[]);assert.equal(f.api.gitReadFallback,false);
  }
  for(const [message,status] of [['Unexpected backend response',undefined],['404 not found; 429 timeout',429]]) {
    const f=fixture();f.tools.mcp__codex_apps__github_fetch_file=async()=>{const e=new Error(message);e.status=status;throw e;};
    await assert.rejects(f.api.file(FORK,f.path,COMMIT,true),new RegExp(message.split(';')[0]));assert.deepEqual(f.calls.git,[]);
  }
});

test('proof absence is returned only from a complete pinned tree and is not negatively cached',async()=>{
  const f=fixture();f.trees.get(PROOFS).tree=[];
  assert.equal(await f.api.file(FORK,f.path,COMMIT,true),null);
  await assert.rejects(f.api.file(FORK,f.path,COMMIT,false),/absent from the complete pinned Git tree/);
  assert.equal(f.api.cache.has(`file:${FORK}:${COMMIT}:${f.path}`),false);assert.deepEqual(f.calls.blob,[]);
});

test('proof fallback rejects mismatched commits, incomplete trees and ambiguous entries',async()=>{
  const changes=[
    f=>{f.commits.get(COMMIT).sha='e'.repeat(40);},
    f=>{f.commits.get(COMMIT).tree.sha='bad';},
    f=>{f.trees.get(ROOT).truncated=true;},
    f=>{delete f.trees.get(PROOFS).truncated;},
    f=>{f.trees.get(PROOFS).sha='e'.repeat(40);},
    f=>{f.trees.get(PROOFS).tree.push({...f.trees.get(PROOFS).tree[0]});},
    f=>{f.trees.get(PROOFS).tree[0].sha='bad';},
    f=>{f.trees.get(ROOT).tree[0].type='blob';}
  ];
  for(const change of changes) {
    const f=fixture();change(f);await assert.rejects(f.api.file(FORK,f.path,COMMIT,true));
    assert.deepEqual(f.calls.blob,[]);assert.equal(f.api.cache.has(`file:${FORK}:${COMMIT}:${f.path}`),false);
  }
});

test('proof fallback rejects symlinks, gitlinks and directory leaves',async()=>{
  for(const [type,mode] of [['blob','120000'],['commit','160000'],['tree','040000']]) {
    const f=fixture();Object.assign(f.trees.get(PROOFS).tree[0],{type,mode});
    await assert.rejects(f.api.file(FORK,f.path,COMMIT,true),/not a regular file/);assert.deepEqual(f.calls.blob,[]);
  }
});

test('proof fallback verifies content bytes and base64 metadata against the pinned Git blob',async()=>{
  for(const mode of ['correct-base64','wrong-bytes','wrong-metadata']) {
    const f=fixture();f.tools.mcp__codex_apps__github_fetch_blob=async()=>({structuredContent:{encoding:'base64',
      sha:mode==='wrong-metadata'?'e'.repeat(40):f.blob,content:Buffer.from(mode==='wrong-bytes'?proofText+' ':proofText).toString('base64')}});
    if(mode==='correct-base64')assert.equal((await f.api.file(FORK,f.path,COMMIT)).sha,f.blob);
    else {await assert.rejects(f.api.file(FORK,f.path,COMMIT),/does not match/);assert.equal(f.api.cache.has(`file:${FORK}:${COMMIT}:${f.path}`),false);}
  }
});

test('Git-object failures stay errors without retry or inferred proof absence',async()=>{
  for(const stage of ['commit','tree','blob'])for(const status of [401,403,404,429]) {
    const f=fixture(),error={isError:true,content:[{type:'text',text:`HTTP ${status}: Git object request failed`}]};let attempts=0;
    if(stage==='blob')f.tools.mcp__codex_apps__github_fetch_blob=async()=>{attempts++;return error;};
    else {const get=f.tools.mcp__codex_apps__github_fetch;f.tools.mcp__codex_apps__github_fetch=async args=>{
      if(args.url.includes(stage==='commit'?'/git/commits/':'/git/trees/')){attempts++;return error;}return get(args);
    };}
    await assert.rejects(f.api.file(FORK,f.path,COMMIT,true),new RegExp(String(status)));assert.equal(attempts,1);
  }
});

test('successful primary proof reads are preserved without extra Git requests',async()=>{
  const f=fixture(),file={sha:f.blob,encoding:'base64',content:Buffer.from(proofText).toString('base64')};
  f.tools.mcp__codex_apps__github_fetch_file=async args=>{f.calls.primary.push(args);return {structuredContent:file};};
  assert.equal(await f.api.file(FORK,f.path,COMMIT),file);assert.equal(f.api.gitReadFallback,false);assert.deepEqual(f.calls.git,[]);
});

test('a new immutable commit of the same proof path cannot reuse the previous file bytes',async()=>{
  const f=fixture(),commit2='1'.repeat(40),root2='2'.repeat(40),proofs2='3'.repeat(40),text2=proofText+'-- replacement\n',blob2=blobOf(text2);
  f.commits.set(commit2,{sha:commit2,tree:{sha:root2}});
  f.trees.set(root2,{sha:root2,truncated:false,tree:[{path:'proofs',type:'tree',mode:'040000',sha:proofs2}]});
  f.trees.set(proofs2,{sha:proofs2,truncated:false,tree:[{path:DEFAULT_TARGET+'.lean',type:'blob',mode:'100644',sha:blob2}]});
  f.blobs.set(blob2,text2);
  assert.equal((await f.api.file(FORK,f.path,COMMIT)).sha,f.blob);
  const second=await f.api.file(FORK,f.path,commit2);assert.equal(second.sha,blob2);assert.equal(base64text(second.content),text2);
  assert.equal(f.calls.primary.length,1);assert.equal(f.calls.blob.length,2);
});
