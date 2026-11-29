import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const HERE=path.dirname(fileURLToPath(import.meta.url));

function regenerate() {
  const cols = Array.from({length:27},(_,x)=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)]);
  function commute(a,b) {
    for(let i=0;i<3;i++)for(let j=0;j<3;j++) {
      let s=0,t=0;
      for(let k=0;k<3;k++){s+=a[i][k]*b[k][j];t+=b[i][k]*a[k][j];}
      if(s!==t)return false;
    }
    return true;
  }
  const next=Array.from({length:19683},()=>[]),quads=[];
  for(let s=0;s<19683;s++)for(let d=0;d<27;d++) {
    const cs=[cols[s%27],cols[Math.floor(s/27)%27],cols[Math.floor(s/729)],cols[d]];
    const a=Array.from({length:3},(_,i)=>[cs[0][i],cs[1][i],cs[2][i]]);
    const b=Array.from({length:3},(_,i)=>[cs[1][i],cs[2][i],cs[3][i]]);
    if(commute(a,b)){next[s].push(d);quads.push([s,d]);}
  }
  const strips=[], cs=[];
  function dfs(len,s) {
    if(len===7) {
      let p=1,p3=1,code=0,rows=[0,0,0];
      for(let j=0;j<7;j++){const c=cols[cs[j]]; for(let i=0;i<3;i++)rows[i]+=p3*c[i]; p3*=3;code+=p*cs[j];p*=27;}
      strips.push({cols:[...cs],rows,code}); return;
    }
    for(const d of next[s]){cs[len]=d;dfs(len+1,Math.floor(s/27)+729*d);}
  }
  for(let s=0;s<19683;s++){cs[0]=s%27;cs[1]=Math.floor(s/27)%27;cs[2]=Math.floor(s/729);dfs(3,s);}
  strips.sort((a,b)=>a.code-b.code);
  const starts=new Map();
  for(let s=0;s<strips.length;s++){let u=strips[s],key=`${u.rows[0]},${u.rows[1]}`;if(!starts.has(key))starts.set(key,[]);starts.get(key).push(s);}
  const trans=Array.from({length:strips.length},()=>[]),edges=[];
  let candidates=0;
  for(let s=0;s<strips.length;s++){
    const u=strips[s];
    for(const t of starts.get(`${u.rows[1]},${u.rows[2]}`)||[]){
      candidates++;const v=strips[t];let ok=true;
      for(let j=0;j<5&&ok;j++){
        const a=Array.from({length:3},(_,r)=>[cols[u.cols[j]][r],cols[u.cols[j+1]][r],cols[u.cols[j+2]][r]]);
        const b=Array.from({length:3},(_,r)=>[cols[v.cols[j]][r],cols[v.cols[j+1]][r],cols[v.cols[j+2]][r]]);
        ok=commute(a,b);
      }
      if(ok){trans[s].push(t);edges.push([s,t]);}
    }
  }
  let classes=Array(strips.length).fill(0),quotient,rounds=0;
  function cmp(a,b){for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i][0]!==b[i][0])return a[i][0]-b[i][0];if(a[i][1]!==b[i][1])return a[i][1]-b[i][1];}return a.length-b.length;}
  for(let it=0;it<25;it++){
    const keys=trans.map(es=>{const c=new Map();for(const t of es)c.set(classes[t],1+(c.get(classes[t])||0));return [...c].sort((a,b)=>a[0]-b[0]);});
    const unique=new Map();for(const k of keys)unique.set(JSON.stringify(k),k);
    const sorted=[...unique.values()].sort(cmp),dict=new Map(sorted.map((k,i)=>[JSON.stringify(k),i]));
    const nc=keys.map(k=>dict.get(JSON.stringify(k)));rounds++;
    quotient=sorted;
    if(nc.every((c,i)=>c===classes[i])){classes=nc;break;}
    classes=nc;
  }
  const multiplicities=Array(quotient.length).fill(0);for(const c of classes)multiplicities[c]++;
  const vectors=[Array(strips.length).fill(1)],counts=[strips.length];
  for(let k=1;k<=20;k++){const v=trans.map(es=>es.reduce((s,t)=>s+vectors[k-1][t],0));vectors.push(v);counts.push(v.reduce((a,b)=>a+b,0));}
  const qvec=[Array(quotient.length).fill(1)];
  for(let k=1;k<=13;k++)qvec.push(quotient.map(es=>es.reduce((s,[j,w])=>s+w*qvec[k-1][j],0)));
  const coeff=[-2,2,2,-4,2,-1,2];
  if(!qvec[13].every((v,i)=>v===coeff.reduce((s,c,j)=>s+c*qvec[6+j][i],0)))throw Error("quotient recurrence");
  if(quads.length!==721||strips.length!==12122||edges.length!==2617||quotient.length!==32)throw Error("counts mismatch");
  const expected=[11537,6,4,36,36,12,48,108,72,4,18,2,18,12,6,6,6,12,6,2,1,12,6,2,36,6,36,6,18,12,12,24];
  if(JSON.stringify(multiplicities)!==JSON.stringify(expected))throw Error("labels mismatch");
  return {quads,strips,edges,classes,quotient,multiplicities,qvec,counts,rounds,candidates};
}

const data=regenerate();
const tsv=rows=>rows.map(r=>r.join("\t")).join("\n")+"\n";
const write=(name,content)=>fs.writeFileSync(path.join(HERE,name),content);
write("a186564_quads.tsv",tsv(data.quads));
write("a186564_strips.tsv",tsv(data.strips.map((s,i)=>[i,s.code,...s.rows])));
write("a186564_transitions.tsv",tsv(data.edges));
write("a186564_classes.tsv",tsv(data.classes.map((c,i)=>[i,c])));
write("a186564_quotient.tsv",tsv(data.quotient.flatMap((es,i)=>es.map(([j,w])=>[i,j,w]))));
write("quotient-certificate.json",JSON.stringify({counts:data.counts,multiplicities:data.multiplicities,quotient:data.quotient,qvec:data.qvec,recurrence:{order:7,base:6,certificateIndex:13,coefficientsAscending:[-2,2,2,-4,2,-1,2]}},null,2)+"\n");
console.log({quads:data.quads.length,strips:data.strips.length,edges:data.edges.length,classes:data.quotient.length,rounds:data.rounds,counts:data.counts});
