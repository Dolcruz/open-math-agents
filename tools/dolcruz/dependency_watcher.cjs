/* Persistent Left to Solve handoff queue. Apache-2.0.
 * No ambient credentials, network, or file system. Inject the supported GitHub
 * connector as `tools`. `watchOnce` reads by default; `apply:true` is explicit.
 * The Git branch is the durable authority; SQLite remains a local work cache.
 */
'use strict';
const UPSTREAM = 'lefttosolve2/open-math-agents';
const FORK = 'Dolcruz/open-math-agents';
const BRANCH = 'codex/lts-queue';
const QUEUE = 'queue/index.json';
const SHA = /^[0-9a-f]{40}$/;
const TARGET = /^[A-Za-z0-9_.'-]{1,400}$/;
const TERMINAL = new Set(['merged', 'superseded', 'closed']);

// Portable UTF-8 SHA256 for the connector isolate (no Node crypto there).
function sha256(text) {
  const bytes=Array.from(unescape(encodeURIComponent(text)),c=>c.charCodeAt(0));
  const length=bytes.length;bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
  const bits=length*8;for(let i=7;i>=0;i--)bytes.push(i>=4?Math.floor(bits/2**(i*8))&255:(bits>>>i*8)&255);
  const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const rr=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<bytes.length;off+=64){
    const w=[];for(let i=0;i<16;i++)w[i]=(bytes[off+i*4]<<24)|(bytes[off+i*4+1]<<16)|(bytes[off+i*4+2]<<8)|bytes[off+i*4+3];
    for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
    let [a,b,c,d,e,f,g,j]=h;
    for(let i=0;i<64;i++){const t1=(j+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+k[i]+w[i])|0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&b)^(a&c)^(b&c)))|0;j=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}
    h=h.map((x,i)=>(x+[a,b,c,d,e,f,g,j][i])|0);
  }
  return h.map(x=>(x>>>0).toString(16).padStart(8,'0')).join('');
}
function canonicalToInternal(raw,path) {
  const a=raw.artifact||{},v=raw.validation||{},s=raw.submission||{};
  return {target:raw.target,owner:raw.owner,state:raw.state,existing_pr:s.pr||undefined,
    submission_authorized:raw.auto_submit===true||raw.auto_submit_after_release===true,
    auto_submit_after_release:raw.auto_submit_after_release===true,release_after_prs:raw.release_after_prs||[],
    proof:a.commit?{repo:a.repository,commit:a.commit,path:a.path,blob:a.git_blob_sha||a.blob_sha,sha256:a.sha256,branch:s.branch}:undefined,
    dependencies:(raw.dependencies||[]).map(d=>({pr:d.parent_pr,path:d.path,blob:d.verified_blob_sha,sha256:d.verified_sha256})),
    validation:{status:{canonical_kernel:'canonical_pass',standalone_kernel:'local_pass',reviewed_ci_required:'reviewed_for_ci'}[v.mode],scope:v.mode==='standalone_kernel'?'standalone':'canonical',proof_blob:a.git_blob_sha||a.blob_sha,canonical:v},
    public_sources:[...(raw.public_sources||[]),...(raw.provenance||[]).map(x=>x?.url).filter(u=>typeof u==='string'&&/^https:\/\/(?:github\.com|lefttosolve\.com)\//.test(u))],submission_branch:s.branch,expected_head:s.head_sha||a.commit,
    retry_authorized:raw.retry_authorized===true,retry_reason:raw.retry_reason,attempts:raw.attempts||[],
    action_lock:raw.connector_lock,submission_intent:raw.submission_intent,
    last_check:raw.last_check,last_action:raw.last_action,last_decision:raw.last_decision,
    _record_path:path,_raw:raw};
}
function internalToCanonical(r) {
  // Explicit public-safe projection. Never copy local paths, private notes,
  // source manifests or prepared bodies from the caller's working record.
  const raw={schema_version:1,target:r.target,kind:r._raw?.kind||'proof',revision:(r._raw?.revision||0)+1};
  raw.owner=/^sha256:[0-9a-f]{64}$/.test(r.owner||'')?r.owner:'sha256:'+sha256(r.owner||'unassigned');
  raw.state=r.state;raw.auto_submit=r.submission_authorized===true&&r.auto_submit_after_release!==true;raw.updated_at=new Date().toISOString();
  // Older runners honor auto_submit:false and cannot bypass a gate they do not
  // understand. Disabling normalized authorization also withdraws this flag.
  if(r.submission_authorized===true&&r.auto_submit_after_release===true)raw.auto_submit_after_release=true;
  raw.submission={repository:UPSTREAM,pr:r.existing_pr||null,branch:r.submission_branch||r.proof?.branch||null,title:r.target,head_sha:r.expected_head||null};
  if(r.proof)raw.artifact={repository:r.proof.repo,commit:r.proof.commit,path:r.proof.path,git_blob_sha:r.proof.blob,sha256:r.proof.sha256};
  raw.dependencies=(r.dependencies||[]).map(d=>({parent_pr:d.pr,path:d.path,verified_blob_sha:d.blob,verified_sha256:d.sha256}));
  if(r.release_after_prs?.length)raw.release_after_prs=[...r.release_after_prs];
  if(r.validation?.status)raw.validation={lint_passed:r.validation.canonical?.lint_passed===true,source_fidelity_passed:r.validation.canonical?.source_fidelity_passed===true,standard_axioms_only:r.validation.canonical?.standard_axioms_only===true,mode:{canonical_pass:'canonical_kernel',local_pass:r.validation.scope==='canonical'?'canonical_kernel':'standalone_kernel',reviewed_for_ci:'reviewed_ci_required'}[r.validation.status],proof_sha256:r.proof?.sha256||null,proof_git_blob_sha:r.proof?.blob||null};
  raw.public_sources=(r.public_sources||r._raw?.public_sources||[]).filter(u=>typeof u==='string'&&/^https:\/\/(?:github\.com|lefttosolve\.com)\//.test(u));
  if(typeof r._raw?.potential_points==='number')raw.potential_points=r._raw.potential_points;
  if(r._raw?.manual_publication_hold)raw.manual_publication_hold={reason:'active_agent_handoff',owner:/^sha256:/.test(r._raw.manual_publication_hold.owner||'')?r._raw.manual_publication_hold.owner:'sha256:'+sha256(r._raw.manual_publication_hold.owner||'unassigned')};
  for(const k of ['last_check','last_action','last_decision','retry_reason','retry_authorized','attempts'])if(r[k]!==undefined)raw[k]=r[k];
  if(r.action_lock)raw.connector_lock=r.action_lock;else delete raw.connector_lock;
  if(r.submission_intent)raw.submission_intent=r.submission_intent;
  if(r._raw?.additional_own_prs)raw.additional_own_prs=r._raw.additional_own_prs.filter(Number.isInteger);
  if(r._raw?.additional_own_pr_metadata)raw.additional_own_pr_metadata=r._raw.additional_own_pr_metadata
    .map(x=>publicOwnPrMetadata(x,r.target)).filter(x=>x&&raw.additional_own_prs?.includes(x.pr));
  if(r._raw?.last_observation)raw.last_observation=r._raw.last_observation;
  if(r._raw?.known_competing_prs)raw.known_competing_prs=r._raw.known_competing_prs.filter(Number.isInteger);
  return raw;
}

function unwrap(result) {
  function decode(x) {
    for(let n=0;n<8;n++) {
      if(typeof x==='string'){try{x=JSON.parse(x);continue;}catch(_){return x;}}
      if(x && typeof x==='object' && x.structuredContent!==undefined){x=x.structuredContent;continue;}
      if(x && typeof x==='object' && typeof x.content==='string' && !x.sha && !x.encoding && x.type!=='file'){x=x.content;continue;}
      return x;
    }
    throw new Error('Connector response nesting is excessive');
  }
  let x=decode(result?.structuredContent);
  if (result?.isError || x?.error || x?.success===false || x?.updated===false) {
    const message = typeof x?.error==='string'?x.error:(result?.content || []).filter(x => x.type === 'text').map(x => x.text).join('\n');
    const error = new Error(message || 'Connector returned an unsuccessful mutation');
    error.status = /(?:\b404\b|not found)/i.test(message) ? 404 : /\b429\b/.test(message) ? 429 : null;
    throw error;
  }
  if (x!==undefined && x!==null) return x;
  const text = (result?.content || []).filter(x => x.type === 'text').map(x => x.text).join('\n');
  try { return decode(JSON.parse(text)); } catch (_) { throw new Error('Unrecognized connector response: ' + text.slice(0,250)); }
}
function base64text(s) {
  const abc='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/', bytes=[];
  let n=0,bits=0;
  for (const c of s.replace(/\s/g,'')) { if(c==='=') break; const v=abc.indexOf(c); if(v<0) throw new Error('Invalid base64'); n=(n<<6)|v; bits+=6; if(bits>=8){bits-=8;bytes.push((n>>bits)&255);} }
  return decodeURIComponent(bytes.map(b=>'%'+b.toString(16).padStart(2,'0')).join(''));
}
function checkedBlobFile(result,expectedSha) {
  // fetch_blob may return decoded text in structuredContent.content. Do not
  // pass that through unwrap: parsing a JSON file would lose its exact bytes.
  if(result?.isError)unwrap(result);
  let x=result?.structuredContent;
  for(let n=0;n<8&&x?.structuredContent!==undefined;n++)x=x.structuredContent;
  if(x?.error||x?.success===false)throw new Error('Git blob connector returned an error');
  let text;
  if(x?.encoding==='base64'&&typeof x.content==='string') {
    if(x.sha!==expectedSha)throw new Error('Git blob metadata SHA does not match the pinned tree');
    text=base64text(x.content);
  } else if(typeof x==='string')text=x;
  else if(typeof x?.content==='string'&&!x.sha&&!x.encoding)text=x.content;
  else throw new Error('Git blob response does not contain exact text or base64 metadata');
  const body=Array.from(unescape(encodeURIComponent(text)),c=>c.charCodeAt(0));
  const bytes=Array.from('blob '+body.length+'\0',c=>c.charCodeAt(0)).concat(body),bits=bytes.length*8;
  bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
  for(let i=7;i>=0;i--)bytes.push(i>=4?Math.floor(bits/2**(i*8))&255:(bits>>>i*8)&255);
  const rot=(x,n)=>(x<<n)|(x>>>(32-n));let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];
  for(let off=0;off<bytes.length;off+=64) {
    const w=[];for(let i=0;i<16;i++)w[i]=(bytes[off+4*i]<<24)|(bytes[off+4*i+1]<<16)|(bytes[off+4*i+2]<<8)|bytes[off+4*i+3];
    for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let [a,b,c,d,e]=h;
    for(let i=0;i<80;i++) {
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rot(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rot(b,30);b=a;a=t;
    }
    h=h.map((v,i)=>(v+[a,b,c,d,e][i])|0);
  }
  if(h.map(v=>(v>>>0).toString(16).padStart(8,'0')).join('')!==expectedSha)throw new Error('Git blob content hash does not match the pinned tree');
  const abc='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';let content='';
  for(let i=0;i<body.length;i+=3) {
    const n=(body[i]<<16)|((body[i+1]||0)<<8)|(body[i+2]||0);
    content+=abc[(n>>>18)&63]+abc[(n>>>12)&63]+(i+1<body.length?abc[(n>>>6)&63]:'=')+(i+2<body.length?abc[n&63]:'=');
  }
  return {sha:expectedSha,encoding:'base64',content,size:body.length};
}
function validateRecord(r) {
  if(!TARGET.test(r.target||'')) throw new Error('Invalid target');
  if(!r.owner) throw new Error('Missing owner');
  if(r.existing_pr && (!Number.isInteger(r.existing_pr)||r.existing_pr<=0)) throw new Error('Invalid PR');
  if(r.release_after_prs!==undefined && (!Array.isArray(r.release_after_prs)||r.release_after_prs.some(n=>!Number.isSafeInteger(n)||n<=0)))throw new Error('Release gates require positive PR numbers');
  if(r.auto_submit_after_release===true&&!r.release_after_prs?.length)throw new Error('Conditional publication requires at least one release PR');
  if(r.submission_authorized) {
    if(r.proof?.repo!==FORK || !SHA.test(r.proof?.commit||'') || !SHA.test(r.proof?.blob||'')) throw new Error('Immutable proof commit and blob in own fork required');
    if(r.proof.path!==`proofs/${r.target}.lean`) throw new Error('Proof path must match exact target');
    if(!r.validation || !['local_pass','canonical_pass','reviewed_for_ci'].includes(r.validation.status)) throw new Error('Explicit proof validation status required');
    if(r.validation.proof_blob!==r.proof.blob) throw new Error('Validation does not cover prepared proof bytes');
    if(r.validation.canonical && (r.validation.canonical.lint_passed!==true || r.validation.canonical.source_fidelity_passed!==true || r.validation.canonical.proof_sha256!==r.proof.sha256)) throw new Error('Canonical handoff needs lint, source review and exact proof SHA256');
    if(r.validation.status==='local_pass'&&!['canonical','standalone'].includes(r.validation.scope))throw new Error('Local validation scope required');
    for(const d of r.dependencies||[]) if(!Number.isInteger(d.pr)||d.pr<=0 || !d.path || !SHA.test(d.blob||'')) throw new Error('Dependencies need exact PR, path and checked blob');
    if(/\.R\d+\.H[1-4]$/.test(r.target) && !(r.dependencies||[]).some(d=>d.path===`reductions/${r.target.replace(/\.H[1-4]$/,'')}.lean`)) throw new Error('Child target needs direct parent reduction dependency');
  }
  return r;
}
function submissionBody(r) {
  validateRecord(r);
  const artifact=`https://github.com/${r.proof.repo}/blob/${r.proof.commit}/${r.proof.path}`;
  let check;
  if(r.validation.status==='canonical_pass') check='The recorded artifact passed the canonical Lean and axiom checker. The unchanged bytes are submitted for the repository to verify again.';
  else if(r.validation.status==='local_pass' && r.validation.scope==='canonical') check='The recorded artifact passed a local canonical Lean and axiom check. Official CI must verify this submission.';
  else if(r.validation.status==='local_pass') check='The recorded artifact passed a standalone Lean and standard-axiom check against the exact target definitions. Full canonical import-chain verification is left to official CI.';
  else check='This artifact has been reviewed for the exact target and repository lint. It has not been kernel-compiled locally; official CI must check the full canonical file and its axioms.';
  const sources=(r.public_sources||[]).filter(u=>typeof u==='string' && /^https:\/\/(?:github\.com|lefttosolve\.com)\//.test(u));
  return `Lease: none\nAgent: codex\nModel: GPT-6 Astra Pro\n\nProblem: https://lefttosolve.com/p/${r.target}\n\nProves the exact registered target. The prepared proof is unchanged from its public immutable artifact: ${artifact}\n\nExisting source attribution and license notices are retained in the Lean file. No proof priority for reused mathematics is claimed.\n\nValidation: ${check}\n\n${sources.length?'Public provenance:\n'+sources.join('\n')+'\n\n':''}One new proof file; no statement or checker changes.\n`;
}
function decide(r, e) {
  if(e.existing && e.existing.user?.login!=='Dolcruz') return {action:'blocked',reason:'Recorded PR belongs to another author'};
  if(e.existing?.merged) return {action:'merged'};
  if(e.existing?.state==='closed') return {action:'closed'};
  if(e.proof_on_main) return {action: e.existing?.merged ? 'merged':'superseded', reason:'Exact proof is already on upstream main'};
  if(e.existing && e.verdict==='accepted') return {action:'accepted'};
  if(e.existing && e.verdict!=='rejected') return {action:'pending',reason:'Current head has no terminal rejection'};
  if(r.action_lock && ['publishing','updating','ambiguous'].includes(r.action_lock.stage) && !e.recovered_submission) return {action:'reconcile_submission',reason:'A previous publication may have succeeded; reconcile its exact branch before retrying'};
  if(r.last_action?.requires_browser&&!e.existing)return {action:'browser_handoff',reason:'The exact prepared branch needs the authorized browser submission path'};
  if(!r.submission_authorized) return {action:e.existing?'needs_repair':'tracked',state:e.existing?'needs_repair':r.state,reason:'Proof publication has not been authorized in this record'};
  validateRecord(r);
  if(r.release_after_prs?.length && e.release_ready!==true)return {action:'waiting_dependency',reason:e.release_issue||'Required earlier PRs must merge before publication'};
  if(!e.parents_ready) return {action:'waiting_dependency',reason:e.parent_issue || 'Parent has not merged or checked dependency blob is absent'};
  if(e.closure?.state==='solved') return {action:'superseded',reason:'Target is already closed through a fully proved reduction',closure:e.closure};
  if(e.closure?.state!=='open') return {action:'blocked',reason:'Complete reduction-closure eligibility was not established'};
  if(!e.source_ready) return {action:'blocked',reason:'Prepared immutable proof blob changed or cannot be verified'};
  if(!e.search_complete) return {action:'blocked',reason:'Exact-target rival search incomplete or unavailable'};
  if((e.rivals||[]).length) return {action:'waiting_competitor',reason:'An exact-target PR is open or merged',rivals:e.rivals};
  if(e.existing) {
    if(!r.retry_authorized || r.retry_reason!=='missing_dependency') return {action:'needs_repair',reason:'Only a specifically authorized missing-dependency retry is automatic'};
    if(e.existing.head.sha!==r.expected_head) return {action:'blocked',reason:'Existing submission branch has changed since handoff'};
    if((r.attempts||[]).some(a=>a.fingerprint===e.fingerprint)) return {action:'needs_repair',reason:'This proof/dependency combination has already been retried'};
    return {action:'retry'};
  }
  return {action:'submit'};
}

class Connector {
  constructor(tools) { this.tools=tools; this.cache=new Map(); this.gitReadFallback=false; }
  async call(name,args) { return unwrap(await this.tools[name](args)); }
  async get(path,{fresh=false,missing=false}={}) {
    const url=path.startsWith('https://')?path:`https://api.github.com/repos/${path}`;
    if(!fresh && this.cache.has(url)) return this.cache.get(url);
    try {const r=await this.call('mcp__codex_apps__github_fetch',{url});this.cache.set(url,r);return r;}
    catch(e) {if(missing&&e.status===404)return null;throw e;}
  }
  async file(repo,path,ref,missing=false) {
    const key=`file:${repo}:${ref}:${path}`;if(this.cache.has(key))return this.cache.get(key);
    const parts=path.split('/');
    const proofTarget=parts.length===2&&parts[0]==='proofs'&&parts[1].endsWith('.lean')?parts[1].slice(0,-5):'';
    const proofPath=TARGET.exec(proofTarget)?.[0]===proofTarget;
    const eligible=repo===FORK&&typeof ref==='string'&&ref.length===40&&SHA.test(ref)&&(/^(?:queue\/|tools\/dolcruz\/)/.test(path)||proofPath)&&parts.length<=8&&parts.every(p=>p&&p!=='.'&&p!=='..');
    const fallback=async()=>{const result=await this.fileFromGit(repo,parts,ref,missing);if(result!==null)this.cache.set(key,result);return result;};
    // One primary timeout switches only this narrow immutable scope for the
    // current run. Proof reads require one valid target filename in our fork;
    // other repositories, nested proof paths and mutable refs are unchanged.
    if(eligible&&this.gitReadFallback)return fallback();
    try {const result=await this.call('mcp__codex_apps__github_fetch_file',{repository_full_name:repo,path,ref,encoding:'base64'});this.cache.set(key,result);return result;}
    catch(e){
      const message=e.message||'';
      const authDenied=[401,403].includes(e.status)||/\b(?:401|403|unauthorized|forbidden)\b|permission denied|access denied|resource not accessible|bad credentials|requires authentication|authentication required/i.test(message);
      if(authDenied)throw e;
      if(missing&&e.status===404)return null;
      const transient=e.status!==404&&!/\b404\b/.test(message)&&(e.status===429||/\b429\b|\btimeout\b|\btimed out\b|\b(?:ReadTimeout|ConnectTimeout)\b|haproxy.*queue/i.test(message));
      if(!eligible||!transient)throw e;
      this.gitReadFallback=true;return fallback();
    }
  }
  async fileFromGit(repo,parts,ref,missing) {
    // Every traversal is pinned to a commit and uses complete nonrecursive
    // trees. get() caches commit/root/queue/records trees across the whole run.
    const commit=await this.commit(repo,ref);let treeSha=commit?.tree?.sha;
    if(!SHA.test(treeSha||'')||(commit.sha&&commit.sha!==ref))throw new Error('Cannot establish the pinned queue commit tree');
    for(let i=0;i<parts.length;i++) {
      const tree=await this.get(`${repo}/git/trees/${treeSha}`);
      if(!Array.isArray(tree?.tree)||tree.truncated!==false||(tree.sha&&tree.sha!==treeSha))throw new Error('Incomplete or mismatched immutable Git tree');
      const entries=tree.tree.filter(e=>e.path===parts[i]);
      if(!entries.length) {
        if(missing)return null;
        const error=new Error('File is absent from the complete pinned Git tree');error.status=404;throw error;
      }
      if(entries.length!==1||!SHA.test(entries[0].sha||''))throw new Error('Ambiguous or invalid immutable Git tree entry');
      const entry=entries[0];
      if(i<parts.length-1) {
        if(entry.type!=='tree')throw new Error('Immutable Git path is not a directory');
        treeSha=entry.sha;continue;
      }
      if(entry.type!=='blob'||!['100644','100755'].includes(entry.mode))throw new Error('Immutable Git path is not a regular file');
      const key=`checked-blob:${repo}:${entry.sha}`;if(this.cache.has(key))return this.cache.get(key);
      const raw=await this.tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:entry.sha});
      const file=checkedBlobFile(raw,entry.sha);this.cache.set(key,file);return file;
    }
    throw new Error('Empty immutable Git file path');
  }
  async ref(repo,branch,fresh=true) {return (await this.get(`${repo}/git/ref/heads/${branch.split('/').map(encodeURIComponent).join('/')}`,{fresh})).object.sha;}
  async commit(repo,sha) {return this.get(`${repo}/git/commits/${sha}`);}
  async writeTree(repo,base,files) {
    const r=await this.call('mcp__codex_apps__github_create_tree',{repository_full_name:repo,base_tree_sha:base,tree_elements:files});
    const sha=r.sha||r.tree_sha; if(!SHA.test(sha||''))throw new Error('Tree response has no SHA');return sha;
  }
  async newCommit(repo,parent,tree,message) {
    const r=await this.call('mcp__codex_apps__github_create_commit',{repository_full_name:repo,parent_sha:parent,tree_sha:tree,message});
    const sha=r.sha||r.commit_sha; if(!SHA.test(sha||''))throw new Error('Commit response has no SHA');return sha;
  }
  async move(repo,branch,sha,expected,force=false) {return this.call('mcp__codex_apps__github_update_ref',{repository_full_name:repo,branch_name:branch,sha,expected_sha:expected,force});}
}

class GitQueue {
  constructor(api) { this.api=api; }
  async load(selection=null) {
    const head=await this.api.ref(FORK,BRANCH),file=await this.api.file(FORK,QUEUE,head,true);
    const index=file?JSON.parse(base64text(file.content)):{records:[]};
    if(!Array.isArray(index.records))throw new Error('Unrecognized queue index');
    const data={schema:1,records:{},index};
    const rows=index.records.filter(i=>!selection || (!selection.targets||selection.targets.includes(i.target))&&(!selection.prNumbers||selection.prNumbers.includes(i.pr)||(i.parent_prs||[]).some(p=>selection.prNumbers.includes(p))||(i.other_prs||[]).some(p=>selection.prNumbers.includes(p))));
    // A webhook normally selects one PR and its children, avoiding a full queue
    // scan. Full reconciliation remains explicit and bounded by connector quota.
    for(const row of rows){
      const record=await this.api.file(FORK,row.path,head);
      const raw=JSON.parse(base64text(record.content));
      if(raw.target!==row.target||raw.schema_version!==1)throw new Error('Queue index/record mismatch');
      data.records[raw.target]=canonicalToInternal(raw,row.path);
    }
    return {head,data};
  }
  async update(mutator,message='Update persistent proof queue',targets=null) {
    // A failed CAS never overwrites another worker. Re-read and reapply the
    // condition, including action ownership, on every attempt.
    for(let n=0;n<4;n++) {
      const {head,data}=await this.load(targets?{targets}:null),next=mutator(JSON.parse(JSON.stringify(data)));
      if(!next)return null;
      next.updated_at=new Date().toISOString();
      const files=[],index=JSON.parse(JSON.stringify(data.index));
      for(const [target,r] of Object.entries(next.records)) {
        if(JSON.stringify(r)===JSON.stringify(data.records[target]))continue;
        const path=r._record_path||`queue/records/${sha256(target)}.json`,raw=internalToCanonical(r);
        files.push({path,mode:'100644',type:'blob',content:JSON.stringify(raw,null,2)+'\n'});
        const row={target,path,state:raw.state,pr:raw.submission.pr,parent_prs:[...new Set([...raw.dependencies.map(d=>d.parent_pr).filter(Boolean),...(raw.release_after_prs||[])])],other_prs:raw.additional_own_prs||[]};
        const at=index.records.findIndex(i=>i.target===target);if(at<0)index.records.push(row);else index.records[at]=row;
      }
      if(!files.length)return null;
      index.generated_at=next.updated_at;
      files.push({path:QUEUE,mode:'100644',type:'blob',content:JSON.stringify(index,null,2)+'\n'});
      const base=(await this.api.commit(FORK,head)).tree.sha;
      const tree=await this.api.writeTree(FORK,base,files);
      const commit=await this.api.newCommit(FORK,head,tree,message);
      try {await this.api.move(FORK,BRANCH,commit,head);return {commit,data:next};}
      catch(e) {if(!/expected|conflict|fast.forward|reference|mismatch|422|409/i.test(e.message)||n===3)throw e;}
    }
  }
}

async function allPages(api,path,key=null,limit=10) {
  const out=[];
  for(let page=1;page<=limit;page++) {
    const data=await api.get(path+(path.includes('?')?'&':'?')+`per_page=100&page=${page}`),rows=key?data[key]:data;
    if(!Array.isArray(rows)||data.incomplete_results)throw new Error('API returned incomplete pagination');
    out.push(...rows);
    if(rows.length<100){if(typeof data.total_count==='number'&&out.length<data.total_count)throw new Error('API pagination is incomplete');return out;}
  }
  throw new Error('Pagination limit reached; no eligibility assumption made');
}
async function currentVerdict(api,pr) {
  const response=await api.get(`${UPSTREAM}/actions/runs?head_sha=${pr.head.sha}&per_page=30`,{fresh:true});
  const runs=(response.workflow_runs||[]).filter(x=>x.head_sha===pr.head.sha&&x.path==='.github/workflows/check-proof.yml').sort((a,b)=>b.id-a.id);
  if(!runs.length)return 'unknown';
  const run=runs[0];if(run.status!=='completed')return 'pending';
  const jobs=await allPages(api,`${UPSTREAM}/actions/runs/${run.id}/jobs?filter=latest`,'jobs');
  const steps=jobs.flatMap(j=>j.steps||[]);
  if(run.conclusion==='success' && ['Compile and audit axioms','Fail unless accepted'].every(n=>steps.some(s=>s.name===n&&s.conclusion==='success')))return 'accepted';
  // A red compile step can be a killed runner (for example SIG143), and the
  // final gate rejects infrastructure FAULT as well as mathematical REJECTED.
  // Read the official terminal diagnostic from its own logging step before
  // treating a competing proof as rejected at this head.
  if(run.conclusion==='failure' && steps.some(s=>s.name==='Fail unless accepted'&&s.conclusion==='failure') && !steps.some(s=>s.name==='Compile and audit axioms'&&s.conclusion==='failure')) {
    for(const job of jobs.filter(j=>(j.steps||[]).some(s=>s.name==='Record PR number'&&s.conclusion==='success'))) {
      try {
        const value=await api.call('mcp__codex_apps__github_fetch_workflow_job_logs',{repo_full_name:UPSTREAM,job_id:job.id});
        const log=typeof value==='string'?value:(value?.logs||value?.log||value?.text||value?.content);
        if(typeof log==='string'&&canonicalLogVerdict(log,pr.number)==='rejected')return 'rejected';
      } catch(_) { /* Unknown is preserved when logs are missing or rate limited. */ }
    }
  }
  return 'unknown';
}
function canonicalLogVerdict(log,prNumber) {
  const start=new RegExp('(?:^|\\n)(?:\\d{4}-\\d{2}-\\d{2}T[^ ]+\\s+)?##\\[group\\]Run echo ["\']?'+prNumber+'["\']? > pr\\.txt');
  const match=start.exec(log);if(!match)return 'unknown';
  const tail=log.slice(match.index+match[0].length),next=tail.indexOf('##[group]'),section=next<0?tail:tail.slice(0,next);
  const actual=section.split('\n').map(line=>line.replace(/^\d{4}-\d{2}-\d{2}T\S+\s+/,'').trim()).filter(line=>/^(?:rejected|fault|accepted) - /.test(line));
  if(actual.length!==1)return 'unknown';
  return actual[0].split(' - ',1)[0];
}
async function rivalSearch(api,r) {
  const q=`repo:${UPSTREAM} is:pr \"${r.target}\" in:title`;
  const items=await allPages(api,`https://api.github.com/search/issues?q=${encodeURIComponent(q)}`,'items');
  const rivals=[];
  for(const item of items) {
    if(item.number===r.existing_pr)continue;
    if(item.state==='closed'&&!item.pull_request?.merged_at)continue;
    const files=await allPages(api,`${UPSTREAM}/pulls/${item.number}/files`);
    if(!files.some(f=>f.filename===`proofs/${r.target}.lean`))continue;
    const pr=await api.get(`${UPSTREAM}/pulls/${item.number}`,{fresh:true});
    if(pr.merged || pr.state==='open') {
      // A current-head canonical rejection does not reserve the target. Unknown
      // status, infrastructure faults, and an old rejected head still block.
      if(!pr.merged && await currentVerdict(api,pr)==='rejected')continue;
      rivals.push({number:pr.number,author:pr.user.login,state:pr.state,merged:pr.merged,head:pr.head.sha});
    }
  }
  return rivals;
}
function stripLeanComments(text) {
  let out='',depth=0;
  for(let i=0;i<text.length;i++) {
    if(text.slice(i,i+2)==='/-'){depth++;i++;continue;}
    if(depth && text.slice(i,i+2)==='-/'){depth--;i++;continue;}
    if(depth)continue;
    if(text.slice(i,i+2)==='--'){while(i<text.length&&text[i]!=='\n')i++;out+='\n';continue;}
    out+=text[i];
  }
  if(depth)throw new Error('Unclosed Lean comment in registered reduction');
  return out;
}
async function reductionClosure(api,target,mainSha,{maxNodes=80}={}) {
  // R4 and later exist in historical data. Discover every actual reduction
  // from the complete immutable Git subtree instead of assuming R1–R3 only.
  const commit=await api.commit(UPSTREAM,mainSha),root=await api.get(`${UPSTREAM}/git/trees/${commit.tree.sha}`);
  if(root.truncated)throw new Error('Main tree truncated; reduction eligibility unknown');
  const dir=(root.tree||[]).find(x=>x.type==='tree'&&x.path==='reductions');
  if(!dir)throw new Error('No canonical reductions directory');
  const tree=await api.get(`${UPSTREAM}/git/trees/${dir.sha}`);
  if(tree.truncated || !Array.isArray(tree.tree))throw new Error('Reduction index incomplete');
  const memo=new Map();let visited=0;
  async function closed(id,rootAbsent=false) {
    if(memo.has(id))return memo.get(id);
    if(++visited>maxNodes)return {state:'unknown',reason:'Reduction-closure traversal budget exceeded'};
    if(!rootAbsent && await api.file(UPSTREAM,`proofs/${id}.lean`,mainSha,true)){const yes={state:'solved',proof:`proofs/${id}.lean`};memo.set(id,yes);return yes;}
    const prefix=id+'.R',reductions=tree.tree.filter(x=>x.type==='blob'&&x.path.startsWith(prefix)&&/^\d+\.lean$/.test(x.path.slice(prefix.length)));
    let unknown=null;
    for(const item of reductions) {
      const file=await api.file(UPSTREAM,'reductions/'+item.path,mainSha);
      if(file.sha!==item.sha)throw new Error('Reduction file disagrees with immutable tree');
      const text=stripLeanComments(base64text(file.content)),hs=[...text.matchAll(/\bdef\s+(H[1-4])\s*:\s*Prop\s*:=/g)].map(x=>x[1]);
      if(hs.length<2 || hs.length>4 || new Set(hs).size!==hs.length){unknown={state:'unknown',reason:'Cannot parse all hypotheses of '+item.path};continue;}
      const children=[];
      for(const h of hs){const child=item.path.slice(0,-5)+'.'+h;children.push({target:child,...await closed(child)});}
      if(children.every(c=>c.state==='solved')){const yes={state:'solved',reduction:'reductions/'+item.path,children};memo.set(id,yes);return yes;}
      if(children.some(c=>c.state==='unknown'))unknown={state:'unknown',reason:'A descendant closure remains unknown',reduction:item.path};
    }
    const result=unknown||{state:'open',checked_reductions:reductions.map(x=>x.path)};memo.set(id,result);return result;
  }
  return closed(target,true);
}
async function evidence(api,r,{trackingOnly=false}={}) {
  const e={checked_at:new Date().toISOString(),search_complete:false,rivals:[]};
  if(!r.existing_pr && r.submission_branch) {
    const found=await allPages(api,`${UPSTREAM}/pulls?state=all&head=${encodeURIComponent('Dolcruz:'+r.submission_branch)}&base=main`);
    const exact=[];
    for(const pr of found){
      const files=await allPages(api,`${UPSTREAM}/pulls/${pr.number}/files`);
      if(pr.user?.login==='Dolcruz'&&pr.head?.repo?.full_name===FORK&&pr.head?.ref===r.submission_branch&&files.length===1&&files[0].filename===`proofs/${r.target}.lean`)exact.push(pr);
    }
    if(exact.length===1){
      e.existing=await api.get(`${UPSTREAM}/pulls/${exact[0].number}`,{fresh:true});
      const proof=await api.file(FORK,`proofs/${r.target}.lean`,e.existing.head.sha,true);
      if(!r.proof?.blob||proof?.sha!==r.proof.blob)throw new Error('Recovered PR differs from the immutable checked artifact');
      e.recovered_submission=true;
    }
    else if(exact.length>1||(r.action_lock&&['publishing','ambiguous'].includes(r.action_lock.stage))){e.recovery_issue='No unique PR established for ambiguous exact branch';return e;}
  }
  if(r.existing_pr) {
    e.existing=await api.get(`${UPSTREAM}/pulls/${r.existing_pr}`,{fresh:true});
  }
  if(e.existing) {
    if(r.action_lock?.intended_head===e.existing.head.sha)e.recovered_submission=true;
    if(e.existing.merged||e.existing.state==='closed')return e;
    e.verdict=await currentVerdict(api,e.existing);
    if(e.verdict==='accepted'||e.verdict==='rejected'){
      e.main_sha=await api.ref(UPSTREAM,'main');
      const dir=r._raw?.kind==='reduction'?'reductions':r._raw?.kind==='statement'?'statements':'proofs';
      e.proof_on_main=!!(await api.file(UPSTREAM,`${dir}/${r.target}.lean`,e.main_sha,true));
    }
    if(e.verdict!=='rejected'||trackingOnly)return e;
  }
  if(!r.submission_authorized)return e;
  validateRecord(r);
  e.release_ready=true;e.release_after_prs=[];
  for(const number of r.release_after_prs||[]) {
    const pr=await api.get(`${UPSTREAM}/pulls/${number}`,{fresh:true});
    e.release_after_prs.push({pr:number,merged:pr.merged===true,merge_commit:pr.merge_commit_sha});
    if(pr.merged!==true){e.release_ready=false;e.release_issue=`Publication waits for earlier PR ${number} to merge`;}
  }
  if(!e.release_ready)return e;
  e.main_sha=await api.ref(UPSTREAM,'main');
  e.proof_on_main=!!(await api.file(UPSTREAM,`proofs/${r.target}.lean`,e.main_sha,true));
  if(e.proof_on_main)return e;
  e.parents_ready=true;e.dependencies=[];
  for(const d of r.dependencies||[]) {
    const pr=await api.get(`${UPSTREAM}/pulls/${d.pr}`,{fresh:true});
    const file=pr.merged?await api.file(UPSTREAM,d.path,e.main_sha,true):null;
    const content=file?.content?base64text(file.content):null;
    const h=r.target.match(/\.H([1-4])$/)?.[1];
    // Proof dependencies can enforce publication order without declaring Hn.
    const needsDeclaration=h && d.path===`reductions/${r.target.replace(/\.H[1-4]$/,'')}.lean`;
    const declares=content!==null && (!needsDeclaration || new RegExp('\\bdef\\s+H'+h+'\\s*:\\s*Prop\\s*:=').test(content));
    const ok=pr.merged===true && file?.sha===d.blob && (!d.sha256||sha256(content)===d.sha256) && declares;
    e.dependencies.push({pr:d.pr,path:d.path,merged:pr.merged,blob:file?.sha||null,merge_commit:pr.merge_commit_sha});
    if(!ok){e.parents_ready=false;e.parent_issue=`Parent ${d.pr} must be merged and ${d.path} must retain checked blob ${d.blob}`;}
  }
  if(!e.parents_ready)return e;
  e.closure=await reductionClosure(api,r.target,e.main_sha);
  if(e.closure.state!=='open')return e;
  const source=await api.file(r.proof.repo,r.proof.path,r.proof.commit,true);
  e.source_ready=source?.sha===r.proof.blob && (!r.proof.sha256||sha256(base64text(source.content))===r.proof.sha256);
  if(!e.source_ready)return e;
  e.rivals=await rivalSearch(api,e.existing?{...r,existing_pr:e.existing.number}:r);e.search_complete=true;
  e.fingerprint=r.proof.blob+':'+e.dependencies.map(d=>d.pr+'@'+d.blob+'@'+d.merge_commit).join(',');
  return e;
}
function actionState(d) {
  return d.state || {accepted:'kernel_accepted',pending:'submitted',submit:'proof_ready',retry:'rejected',tracked:'tracked',blocked:'blocked'}[d.action]||d.action;
}
function compactEvidence(e) {
  return {checked_at:e.checked_at,main_sha:e.main_sha,verdict:e.verdict,parent_issue:e.parent_issue,dependencies:e.dependencies,release_after_prs:e.release_after_prs,release_ready:e.release_ready,closure:e.closure,rivals:e.rivals,
    existing:e.existing?{number:e.existing.number,state:e.existing.state,merged:e.existing.merged,head:e.existing.head?.sha,url:e.existing.html_url}:null};
}

function persistObservation(data,r,e,d) {
  const cur=data.records[r.target];
  if(!cur || TERMINAL.has(cur.state))return null;
  // The evidence belongs to the observed handoff, not merely its target name.
  // Re-evaluate these conditions on every Git CAS retry.
  const handoff=x=>JSON.stringify({
    owner:x.owner,manual_hold:x._raw?.manual_publication_hold||null,
    proof:x.proof?[x.proof.repo,x.proof.commit,x.proof.path,x.proof.blob,x.proof.sha256]:null,
    authorized:x.submission_authorized===true,after_release:x.auto_submit_after_release===true,retry:x.retry_authorized===true,retry_reason:x.retry_reason||null,
    branch:x.submission_branch||null,dependencies:x.dependencies||[],release_after_prs:x.release_after_prs||[],validation:x.validation||null
  });
  if(handoff(cur)!==handoff(r))return null;
  const recovered=e.recovered_submission===true && e.existing?.user?.login==='Dolcruz'
    && e.existing.head?.repo?.full_name===FORK && e.existing.head?.ref===r.submission_branch && SHA.test(e.existing.head?.sha||'');
  if(cur.existing_pr!==r.existing_pr && !(recovered && cur.existing_pr===e.existing.number))return null;
  if(cur.expected_head!==r.expected_head && !(recovered && cur.expected_head===e.existing.head.sha))return null;
  if(cur.state!==r.state && !(recovered && cur.state===actionState(d)))return null;
  if(Date.parse(cur.last_check?.checked_at)>Date.parse(e.checked_at))return null;
  // Recovery may retire only the intent that it actually observed. Never clear
  // a new worker's reservation based on an older lookup of the same branch.
  if(cur.action_lock && !(recovered && cur.action_lock.token && cur.action_lock.token===r.action_lock?.token && cur.action_lock.intended_head===e.existing.head.sha))return null;
  if(recovered)delete cur.action_lock;
  cur.state=actionState(d);cur.last_check=compactEvidence(e);cur.last_decision=d;
  if(e.existing?.number)cur.existing_pr=e.existing.number;
  if(recovered)cur.expected_head=e.existing.head.sha;
  return data;
}

function persistObservationBatch(data,observations) {
  let changed=false;
  // Reapply every per-record fence to the fresh snapshot on each CAS retry.
  // A stale member must not discard valid observations of other targets.
  for(const {r,e,d} of observations)if(persistObservation(data,r,e,d))changed=true;
  return changed?data:null;
}

async function publish(api,store,r,initial,actor) {
  const publicActor=/^sha256:[0-9a-f]{64}$/.test(actor)?actor:'sha256:'+sha256(actor);
  const token=publicActor+':'+new Date().toISOString()+':'+Math.random().toString(36).slice(2);
  const reservation=await store.update(data=> {
    const cur=data.records[r.target];if(!cur)throw new Error('Target vanished');
    if(cur.proof?.blob!==r.proof.blob || cur.existing_pr!==r.existing_pr)throw new Error('Handoff changed while checking');
    if(cur.action_lock && (cur.action_lock.stage!=='reserved' || !cur.action_lock.expires_at || Date.parse(cur.action_lock.expires_at)>Date.now()))return null;
    cur.action_lock={token,actor:publicActor,stage:'reserved',acquired_at:new Date().toISOString(),expires_at:new Date(Date.now()+10*60*1000).toISOString()};
    return data;
  },`Reserve publication of ${r.target}`,[r.target]);
  if(reservation?.data.records[r.target]?.action_lock?.token!==token)return {action:'locked'};
  let outcome,publicationStarted=false;
  async function ownLock() {
    const current=(await store.load({targets:[r.target]})).data.records[r.target];
    if(current?.action_lock?.token!==token)throw new Error('Publication reservation was replaced; stale worker stopped');
    if(current.action_lock.expires_at&&Date.parse(current.action_lock.expires_at)<=Date.now())throw new Error('Publication reservation expired; stale worker stopped');
    if(TERMINAL.has(current.state)||current.proof?.blob!==r.proof.blob||current.existing_pr!==r.existing_pr||current.submission_authorized!==true||(current.auto_submit_after_release===true)!==(r.auto_submit_after_release===true)||JSON.stringify(current.release_after_prs||[])!==JSON.stringify(r.release_after_prs||[]))throw new Error('Publication handoff changed; stale worker stopped');
    return current;
  }
  async function beginPublication(stage,branch,intendedHead) {
    await store.update(data=>{
      const cur=data.records[r.target];if(cur?.action_lock?.token!==token)throw new Error('Publication reservation was replaced');
      cur.submission_branch=branch;cur.action_lock={...cur.action_lock,stage,expires_at:null,intended_head:intendedHead};return data;
    },`Record durable publication intent for ${r.target}`,[r.target]);
    await ownLock();publicationStarted=true;
  }
  try {
    // Recheck all conditions after obtaining the cross-machine reservation.
    api.cache.clear();const e=await evidence(api,r),d=decide(r,e);
    if(!['submit','retry'].includes(d.action)){outcome=d;return outcome;}
    const branch=r.submission_branch||`codex/lts-ready/${r.target.slice(0,110)}-${r.proof.blob.slice(0,10)}`;
    const recovered=await allPages(api,`${UPSTREAM}/pulls?state=all&head=${encodeURIComponent('Dolcruz:'+branch)}&base=main`);
    if(recovered.length && d.action==='submit') {
      const pr=recovered.find(p=>(p.state==='open'||p.merged_at)&&p.user?.login==='Dolcruz'&&p.head?.repo?.full_name===FORK&&p.head?.ref===branch);
      if(pr){
        const files=await allPages(api,`${UPSTREAM}/pulls/${pr.number}/files`),proof=await api.file(FORK,r.proof.path,pr.head.sha,true);
        if(files.length!==1||files[0].filename!==r.proof.path||proof?.sha!==r.proof.blob)throw new Error('Recovered branch PR does not contain exactly the checked artifact');
        outcome={action:'submitted',pr:pr.number,branch,head:pr.head.sha,recovered:true};return outcome;
      }
      if(!r.existing_pr){outcome={action:'blocked',reason:'A prior PR from this deterministic branch was closed; review before resubmission'};return outcome;}
    }
    const main=await api.commit(UPSTREAM,e.main_sha);
    const tree=await api.writeTree(FORK,main.tree.sha,[{path:r.proof.path,mode:'100644',type:'blob',sha:r.proof.blob}]);
    const commit=await api.newCommit(FORK,e.main_sha,tree,`Prove ${r.target}`);
    if(d.action==='retry') {
      if(e.existing.head.repo.full_name!==FORK)throw new Error('Existing branch is not in own fork');
      await beginPublication('updating',e.existing.head.ref,commit);
      await api.move(FORK,e.existing.head.ref,commit,r.expected_head,true);
      outcome={action:'submitted',pr:r.existing_pr,head:commit,branch:e.existing.head.ref,retried:true,fingerprint:e.fingerprint};
    } else {
      // Creating a branch is idempotent; an existing different head needs review.
      const old=await api.get(`${FORK}/git/ref/heads/${branch.split('/').map(encodeURIComponent).join('/')}`,{fresh:true,missing:true});
      if(old){
        const compared=await api.call('mcp__codex_apps__github_compare_commits',{repo_full_name:FORK,base:e.main_sha,head:old.object.sha});
        const files=compared.files||compared.changed_files,proof=await api.file(FORK,r.proof.path,old.object.sha,true);
        if(!Array.isArray(files)||files.length!==1||(files[0].filename||files[0].path)!==r.proof.path||proof?.sha!==r.proof.blob)throw new Error('Deterministic submission branch has unexpected changes or an incomplete compare');
      } else {await ownLock();await api.call('mcp__codex_apps__github_create_branch',{repository_full_name:FORK,branch_name:branch,sha:commit});}
      // Check upstream again just before the external publication. A moving main
      // alone is harmless; a newly merged proof or changed dependency is not.
      api.cache.clear();const final=await evidence(api,r),finalDecision=decide(r,final);
      if(finalDecision.action!=='submit'){outcome=finalDecision;return outcome;}
      await beginPublication('publishing',branch,old?.object.sha||commit);
      const made=await api.call('mcp__codex_apps__github_create_pull_request',{repository_full_name:UPSTREAM,head:'Dolcruz:'+branch,head_repo:'open-math-agents',base:'main',title:r.target,body:submissionBody(r),draft:false,maintainer_can_modify:false});
      let number=made.number||made.pr_number||made.pull_request?.number;
      if(!number){const prs=await allPages(api,`${UPSTREAM}/pulls?state=open&head=${encodeURIComponent('Dolcruz:'+branch)}&base=main`);number=prs[0]?.number;}
      if(!number)throw new Error('Publication result ambiguous; next run must recover branch PR');
      outcome={action:'submitted',pr:number,head:old?.object.sha||commit,branch,fingerprint:e.fingerprint};
    }
    return outcome;
  } catch(err) {outcome={action:'blocked',reason:err.message,needs_attention:true,requires_browser:/\b403\b|resource not accessible|permission denied/i.test(err.message),ambiguous:publicationStarted&&!/\b403\b|resource not accessible|permission denied|\b422\b/i.test(err.message)};return outcome;}
  finally {
    await store.update(data=>{
      const cur=data.records[r.target];if(cur.action_lock?.token!==token)return null;
      if(outcome?.ambiguous)cur.action_lock={...cur.action_lock,stage:'ambiguous',expires_at:null};else delete cur.action_lock;
      cur.last_action={...outcome,at:new Date().toISOString()};
      if(outcome?.pr){cur.existing_pr=outcome.pr;cur.expected_head=outcome.head||cur.expected_head;cur.submission_branch=outcome.branch;cur.state='submitted';}
      else if(outcome)cur.state=actionState(outcome);
      if(outcome?.fingerprint)(cur.attempts ||= []).push({fingerprint:outcome.fingerprint,at:new Date().toISOString(),pr:outcome.pr});
      return data;
    },`Record publication result for ${r.target}`,[r.target]);
  }
}

async function register(tools,records,{actor='agent',replace=false}={}) {
  records.forEach(validateRecord);const store=new GitQueue(new Connector(tools));
  return store.update(data=>{
    for(const r of records) {
      const old=data.records[r.target];
      if(old && !replace)throw new Error(`Already registered: ${r.target}`);
      if(old?.action_lock && (old.action_lock.stage!=='reserved' || !old.action_lock.expires_at || Date.parse(old.action_lock.expires_at)>Date.now()))throw new Error('Publication is in progress or requires reconciliation');
      if(old && old.owner!==r.owner && !r.handoff_from)throw new Error('Owner change requires explicit handoff_from');
      data.records[r.target]={...old,...r,registered_by:actor,updated_at:new Date().toISOString()};
    }
    return data;
  },`Register ${records.length} proof handoff(s)`,records.map(r=>r.target));
}
function publicOwnPrMetadata(x,target) {
  const dir={proof:'proofs',reduction:'reductions',statement:'statements'}[x?.kind];
  if(typeof dir!=='string'||!Number.isSafeInteger(x.pr)||x.pr<=0)return null;
  const result={pr:x.pr,kind:x.kind,path:`${dir}/${target}.lean`,url:`https://github.com/${UPSTREAM}/pull/${x.pr}`};
  if(SHA.test(x.head||''))result.head=x.head;
  if(x.state==='open'||x.state==='closed')result.state=x.state;
  if(typeof x.merged==='boolean')result.merged=x.merged;
  return result;
}
function associateOwnPr(r,info) {
  const metadata=publicOwnPrMetadata(info,r.target);if(!metadata)return;
  r._raw ||= {};
  r._raw.additional_own_prs=[...new Set([...(r._raw.additional_own_prs||[]),metadata.pr])];
  r._raw.additional_own_pr_metadata=[...(r._raw.additional_own_pr_metadata||[]).filter(x=>x?.pr!==metadata.pr),metadata];
}
async function admitOwnPr(api,store,number) {
  if(!Number.isInteger(number)||number<=0)throw new Error('Invalid triggering PR number');
  const pr=await api.get(`${UPSTREAM}/pulls/${number}`,{fresh:true});
  if(pr.user?.login!=='Dolcruz')return {pr:number,action:'external_parent_only'};
  const files=await allPages(api,`${UPSTREAM}/pulls/${number}/files`);
  if(files.length!==1) return {pr:number,action:'review_required',reason:'Own PR is not exactly one registered Lean file'};
  const match=files[0].filename.match(/^(proofs|reductions|statements)\/(.+)\.lean$/);
  if(!match||!TARGET.test(match[2]))return {pr:number,action:'review_required',reason:'Cannot identify exact canonical target'};
  const target=match[2],kind={proofs:'proof',reductions:'reduction',statements:'statement'}[match[1]];
  const observed={pr:number,kind,head:pr.head.sha,state:pr.state,merged:pr.merged};let result;
  await store.update(data=>{
    let r=data.records[target];
    const recordedKind=r?._raw?.kind||'proof';
    if(r&&recordedKind!==kind) {
      if(kind!=='proof') {
        // A statement/reduction event must not adopt or retire a proof handoff.
        associateOwnPr(r,observed);
        result={pr:number,target,action:'associated_kind',recorded_kind:recordedKind,incoming_kind:kind};return data;
      }
      if(r.proof||r.action_lock||r.submission_authorized||r.submission_intent||r._raw?.manual_publication_hold) {
        // Keep this proof out of the known-PR set so discovery retries it after
        // the explicit handoff/reservation is resolved.
        result={pr:number,target,action:'review_required',reason:'A different-kind prepared handoff or publication reservation must be resolved first'};return null;
      }
      // A discovery-only statement may arrive first, even already merged. The
      // actual proof becomes primary; retain its statement as an associated PR.
      if(r.existing_pr)associateOwnPr(r,{pr:r.existing_pr,kind:recordedKind,head:r.expected_head,
        state:['merged','closed'].includes(r.state)?'closed':'open',merged:r.state==='merged'});
      r._raw.kind=kind;delete r.existing_pr;
    }
    if(r?.existing_pr&&r.existing_pr!==number) {
      associateOwnPr(r,observed);
      result={pr:number,target,action:'review_duplicate',recorded_pr:r.existing_pr};return data;
    }
    if(r?.action_lock) {
      const intended=r.action_lock.intended_head;
      if(intended && (pr.head.sha!==intended || pr.head.ref!==r.submission_branch))throw new Error('Incoming own PR does not match active publication intent');
      if(!intended)throw new Error('Research worker still owns an active publication reservation');
      delete r.action_lock;
    }
    if(!r){
      const raw={schema_version:1,target,kind,revision:0,owner:'worker-public-pr-discovery',state:'submitted',auto_submit:false,dependencies:[],artifact:null,submission:{repository:UPSTREAM,pr:null,branch:null,title:target,body:null},history:[],provenance:[]};
      r=canonicalToInternal(raw,`queue/records/${sha256(target)}.json`);data.records[target]=r;
    }
    r.existing_pr=number;r.expected_head=pr.head.sha;r.submission_branch=pr.head.ref;r.submission_authorized=false;r.auto_submit_after_release=false;
    r.state=pr.merged?'merged':pr.state==='closed'?'closed':'submitted';
    r._raw.last_observation={source:'public GitHub PR and exact changed-file metadata',at:new Date().toISOString(),pr:number,author:'Dolcruz',state:pr.state,merged:pr.merged,head:pr.head.sha,url:pr.html_url};
    result={pr:number,target,action:'registered',state:r.state};return data;
  },`Track own PR ${number}`,[target]);
  return result;
}
async function watchOnce(tools,{apply=false,actor='dependency-watcher',targets=null,prNumbers=null,maxActions=3,discoverOwn=false}={}) {
  const api=new Connector(tools),store=new GitQueue(api);let snapshot=await store.load({targets,prNumbers});
  const admissions=[];
  if(apply) {
    let candidates=prNumbers||[];
    if(discoverOwn) {
      const q=`repo:${UPSTREAM} is:pr is:open author:Dolcruz`;
      const items=await allPages(api,`https://api.github.com/search/issues?q=${encodeURIComponent(q)}`,'items');
      candidates=[...new Set([...candidates,...items.map(p=>p.number)])];
    }
    const known=new Set(snapshot.data.index.records.flatMap(r=>[r.pr,...(r.other_prs||[])].filter(Boolean)));
    for(const number of candidates.filter(p=>!known.has(p))) {
      try {admissions.push(await admitOwnPr(api,store,number));}catch(e){admissions.push({pr:number,action:'blocked',reason:e.message});}
    }
    if(admissions.some(x=>['registered','review_duplicate','associated_kind'].includes(x.action)))snapshot=await store.load({targets,prNumbers});
  }
  const selected=Object.values(snapshot.data.records).filter(r=>!TERMINAL.has(r.state) && (!targets||targets.includes(r.target)) && (!prNumbers||prNumbers.includes(r.existing_pr)||(r.dependencies||[]).some(d=>prNumbers.includes(d.pr))||(r.release_after_prs||[]).some(p=>prNumbers.includes(p))||(r._raw.additional_own_prs||[]).some(p=>prNumbers.includes(p))));
  const results=[],observations=[];let actions=0;
  async function flushObservations() {
    if(!observations.length)return;
    const batch=observations.splice(0);
    try {
      await store.update(data=>persistObservationBatch(data,batch),`Check ${batch.length} proof queue record(s)`,batch.map(x=>x.r.target));
    } catch(err) {
      // Evidence is still returned, but do not claim its durable update worked.
      for(const {r} of batch)results.push({target:r.target,action:'blocked',reason:'Observation batch was not saved: '+err.message});
    }
  }
  for(const r of selected) {
    try {
      const e=await evidence(api,r),d=decide(r,e);
      if(apply && ['submit','retry'].includes(d.action) && actions<maxActions) {
        await flushObservations();
        actions++;results.push({target:r.target,...await publish(api,store,r,e,actor)});
      }
      else {
        results.push({target:r.target,...d,evidence:compactEvidence(e)});
        if(apply) {
          if(e.recovered_submission) {
            // Retiring a durable publication intent remains an immediate write.
            await flushObservations();
            await store.update(data=>persistObservation(data,r,e,d),`Recover ${r.target}`,[r.target]);
          } else {
            observations.push({r,e,d});
            if(observations.length>=20)await flushObservations();
          }
        }
      }
    } catch(err){results.push({target:r.target,action:'blocked',reason:err.message});}
  }
  await flushObservations();
  return {applied:apply,queue_commit:snapshot.head,checked:selected.length,actions,admissions,results};
}
module.exports={UPSTREAM,FORK,BRANCH,QUEUE,unwrap,base64text,sha256,canonicalToInternal,internalToCanonical,validateRecord,submissionBody,decide,Connector,GitQueue,evidence,register,watchOnce,publish,currentVerdict,canonicalLogVerdict,reductionClosure,admitOwnPr,persistObservation,persistObservationBatch};
