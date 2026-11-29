#!/usr/bin/env python3
"""Generate a complete A320493 proof from a checked periodic graph schema.

Reuses mathematical organization of CydeWeys PR98037 at fixed head
 db63fcd5307ce822a5797cc2dbaba7105f89fdba (pending, not accepted), following
 accepted jleguina proof A310988. Root-dependent data are recomputed, not copied.
"""
from pathlib import Path
import json,re,math,sys
from fractions import Fraction
from collections import Counter
from periodic_potential import pack,unpack,offsets,potential,bfs
from generate_sn_certificate import row_values,render
BASE=Path(__file__).parent
ref=(BASE/'A320492-pending-reference.lean').read_text()
T={k:int(v) for k,v in re.findall(r'^def (\w+) : ℕ := (\d+)$',ref,re.M)}
g=json.loads((BASE/'oeis-a320493.graph.json').read_text());C=offsets(g);G=g['gradients'];E=g['edges'];root=tuple(g['root']);R=11;N=6
A=[x for x,y in G];B=[y for x,y in G]
delta=[[A[i]*dx+B[i]*dy+C[t][i]-C[s][i] for i in range(12)] for s,t,dx,dy in E]
assert all(abs(d)<=1 for row in delta for d in row)
# Independent graph generation from the published GP program's six missing edges.
def cell(p): x,y=p;return ((x-y//2)%7,y%2)
forbidden=[((0,0),(1,0)),((0,0),(0,1)),((1,0),(-1,1)),((4,1),(0,1)),((4,1),(1,0)),((5,1),(-1,1))]
D=[(1,0),(-1,0),(0,1),(0,-1),(-1,1),(1,-1)]
indep=[]
for s in range(14):
 p=(s//2,s%2)
 for dx,dy in D:
  q=(p[0]+dx,p[1]+dy)
  if (cell(p),(dx,dy)) in forbidden or (cell(q),(-dx,-dy)) in forbidden:continue
  yy=q[1]//2; xx=(q[0]-yy)//7;t=((q[0]-yy)%7)*2+q[1]%2
  indep.append([s,t,xx,yy])
assert sorted(indep)==sorted(E),'graph differs from published GP program'
assert (7*root[0]+root[1]+root[2]//2,2*root[1]+root[2]%2)==(-1,1)
# Revalidate inherited far-region Farkas certificates against the new offsets.
for i in range(12):
 for j in range(12):
  if j in [i,(i+1)%12,(i-1)%12]:continue
  k1,k2,m1,m2,mj,m0=unpack(T['fdT']>>(6*(i*12+j)*6),6,6)
  assert m0>0
  for d in [A,B]:assert m1*(d[k1]-d[i])+m2*(d[k2]-d[i])+mj*(d[i]-d[j])==m0*d[i]
  for s in range(14):assert m1*(C[s][k1]-C[s][i])+m2*(C[s][k2]-C[s][i])+mj*(C[s][i]-C[s][j]-1)+m0*(R-C[s][i])>0,('far',s,i,j)
# All descent cases (active facet and two clipped neighbour slacks).
rules=[];types=Counter()
for s in range(14):
 row=[]
 for i in range(12):
  ip=(i+1)%12;im=(i-1)%12
  for c1 in range(3):
   for c2 in range(3):
    good=next((e for e,(src,t,dx,dy) in enumerate(E) if src==s and delta[e][i]<=-1 and delta[e][ip]<=c1-1 and delta[e][im]<=c2-1),None)
    if good is not None:r=[0,good,0,0,0,0]
    else:
     g1=math.gcd(A[i]-A[ip],B[i]-B[ip]);g2=math.gcd(A[i]-A[im],B[i]-B[im])
     if c1<2 and (c1-C[s][i]+C[s][ip])%g1:r=[2,0,0,0,0,g1]
     elif c2<2 and (c2-C[s][i]+C[s][im])%g2:r=[3,0,0,0,0,g2]
     else:
      assert c1<2 and c2<2,('missingrule',s,i,c1,c2)
      a,b=A[i]-A[ip],A[i]-A[im];c,d=B[i]-B[ip],B[i]-B[im];det=a*d-b*c
      q1=Fraction(A[i]*d-b*B[i],det);q2=Fraction(a*B[i]-A[i]*c,det)
      r0=math.lcm(q1.denominator,q2.denominator);r1=int(q1*r0);r2=int(q2*r0)
      assert min(r1,r2)>=0 and r0>0
      assert r1*(c1-C[s][i]+C[s][ip])+r2*(c2-C[s][i]+C[s][im])+r0*C[s][i]<r0*R,('boundedrule',s,i,c1,c2)
      r=[1,0,r1,r2,r0,0]
    types[r[0]]+=1;row.extend(r)
 rules.append(row)
# Near-region exact predecessor hints, with the same proven finite bounding box.
hints=[]
for x in range(-3,3):
 for y in range(-5,6):
  for s in range(14):
   v=(x,y,s);f=potential(g,C,v)
   if f<=0:assert v==root and f==0
   e=0
   if f<R and v!=root:
    e=next((e for e,(src,t,dx,dy) in enumerate(E) if src==s and potential(g,C,(x+dx,y+dy,t))+1==f),None)
    assert e is not None,('near',v)
   hints.append(e)
# Counting certificates: endpoint affine forms and Farkas exclusion of non-neighbour facets.
for s in range(14):
 for i in range(12):
  for j in range(12):
   if j in [i,(i+1)%12,(i-1)%12]:continue
   lp,ln,lj,l0=unpack(T[f'pcT{s}']>>(5*(i*12+j)*4),5,4)
   assert l0>0
   for d in [A,B]:assert ln*(d[(i+1)%12]-d[i])+lp*(d[(i-1)%12]-d[i])+lj*(d[i]-d[j])==l0*d[i]
   assert lp*(C[s][(i-1)%12]-C[s][i])+ln*(C[s][(i+1)%12]-C[s][i])+lj*(C[s][i]-C[s][j])+l0*(N-C[s][i])>0,('piece',s,i,j)
Vh=[[C[s][i]-C[s][(i-1)%12]-int((i-1)%12<i) for i in range(12)] for s in range(14)]
Vk=[[C[s][i]-C[s][(i+1)%12]-int((i+1)%12<i) for i in range(12)] for s in range(14)]
gc=unpack(T['gcT'],3,12);uh=unpack(T['uhT'],3,12,4);uk=unpack(T['ukT'],3,12,4);dh=unpack(T['dhT'],4,12);dk=unpack(T['dkT'],4,12);mh=unpack(T['mhT'],5,12,16);mk=unpack(T['mkT'],5,12,16)
def plen(s,i,n):
 c=(n-C[s][i])//gc[i]
 return (uh[i]*c+Vh[s][i])//dh[i]+1+(uk[i]*c+Vk[s][i])//dk[i]
def sn(n):return sum(max(0,plen(s,i,n)) for s in range(14) for i in range(12) if (n-C[s][i])%gc[i]==0)
for s in range(14):
 for i in range(12):
  for n in range(6,36):
   if (n-C[s][i])%gc[i]==0:assert plen(s,i,n)>=0,('nonneg',s,i,n)
for r in range(30):assert sum(mh[i]+mk[i] for s in range(14) for i in range(12) if (r-C[s][i])%gc[i]==0)==168
base=[6,10,17,23,26,35,39,43,52,55,61,68,72,78,84]
def bn(n):return 1 if n==0 else 84*((n-1)//15)+base[(n-1)%15]
for n in range(6,36):assert sn(n)==bn(n),('base',n,sn(n),bn(n))
for n in range(6):assert sum(potential(g,C,(x,y,s))==n for x in range(-2,2) for y in range(-2,4) for s in range(14))==bn(n)
for q in range(15):assert bn(q+9)+bn(q+1)==bn(q+6)+bn(q+4)
# Produce an ordinary complete Lean proof; every finite assertion is kernel checked.
out=ref.replace('oeis_a320492','oeis_a320493').replace('oeis-a320492','oeis-a320493')
for prefix in ['graph distance from ', 'toLat ', 'fromLat w0 = ', 'packingGraph.edist ', 'packingGraph.Walk ', 'fromLatHom w0 = ', 'toLatHom ']:
 out=out.replace(prefix+'(-1, 0)',prefix+'(-1, 1)')
out=out.replace('def w0 : V := (-1, 0, ⟨12, by decide⟩)','def w0 : V := (-1, 0, ⟨13, by decide⟩)')
updates={'CcT':pack(sum(C,[]),5,16),'dlVT':pack(sum(delta,[]),4,8),'hintT':pack(hints,7),'vhT':pack(sum(Vh,[]),4,8),'vkT':pack(sum(Vk,[]),4,8)}
updates.update({f'ruleT{s}':pack(r,7) for s,r in enumerate(rules)})
for key,value in updates.items():
 out,n=re.subn(rf'(?m)^def {key} : ℕ := \d+$',f'def {key} : ℕ := {value}',out)
 assert n==1
out=out.replace('0 ≤ Cc s 9 ∧ -1 ≤ Cc s 3','-1 ≤ Cc s 9 ∧ 0 ≤ Cc s 3').replace('2 * v.2.1 ≤ F v ∧ -2 * v.2.1 ≤ F v + 1','2 * v.2.1 ≤ F v + 1 ∧ -2 * v.2.1 ≤ F v')
# Small shells have vertically reflected bounding coordinates.
start=out.index('def smallFinset');end=out.index('theorem b_recur_base')
blk=out[start:end]
blk=blk.replace('(x.2.1.val : ℤ) - 3','(x.2.1.val : ℤ) - 2').replace('-3 ≤ Y ∧ Y ≤ 2','-2 ≤ Y ∧ Y ≤ 3').replace('(Y + 3)','(Y + 2)').replace('(by omega⟩ : Fin 6).val : ℤ) - 3','(by omega⟩ : Fin 6).val : ℤ) - 2')
# exact remaining expression has its proof binder between the numeral and close
blk=blk.replace(': Fin 6).val : ℤ) - 3',': Fin 6).val : ℤ) - 2')
out=out[:start]+blk+out[end:]
out=re.sub(r'def base15 : List ℕ := \[[^\]]+\]',f'def base15 : List ℕ := {base}',out)
out=out.replace('b 2 = 9 ∧ b 3 = 18 ∧ b 4 = 21','b 2 = 10 ∧ b 3 = 17 ∧ b 4 = 23').replace('b 5 = 30 ∧ b 6 = 33 ∧ b 7 = 36 ∧ b 8 = 48','b 5 = 26 ∧ b 6 = 35 ∧ b 7 = 39 ∧ b 8 = 43')
out=out.replace('1 + 6*x + 9*x^2 + 17*x^3 + 15*x^4 + 20*x^5 + 9*x^6 + 6*x^7 + x^8','1 + 6*x + 10*x^2 + 16*x^3 + 17*x^4 + 15*x^5 + 12*x^6 + 6*x^7 + x^8')
out=out.replace('PowerSeries.C 9 * x^2','PowerSeries.C 10 * x^2').replace('PowerSeries.C 17 * x^3','PowerSeries.C 16 * x^3').replace('PowerSeries.C 15 * x^4','PowerSeries.C 17 * x^4').replace('PowerSeries.C 20 * x^5','PowerSeries.C 15 * x^5').replace('PowerSeries.C 9 * x^6','PowerSeries.C 12 * x^6')
# Metadata makes provenance precise; still requires full compilation and eligibility gate.
out=out.replace('Proof of oeis-a320493: coordination sequence of the packing graph.', '''Proof of oeis-a320493: coordination sequence of the packing graph.

Method follows jleguina's accepted A310988 proof. This specialization adapts the
organization and graph/counting lemmas of CydeWeys's pending A320492 PR98037,
head db63fcd5307ce822a5797cc2dbaba7105f89fdba. All root-dependent certificate
tables were regenerated from the published OEIS GP graph, with base point (-1,1).''')
out=re.sub(r'(theorem coeff_X_pow_mul_left.*?:= by)\n.*?\n(?=theorem coeff_ofNat_X_pow)',r"\1\n  exact PowerSeries.coeff_X_pow_mul' p k n\n\n",out,flags=re.S)
out=re.sub(r'(theorem coeff_ofNat_X_pow.*?:= by)\n.*?\n(?=theorem b_vals)',r'\1\n  exact PowerSeries.coeff_C_mul_X_pow c k n\n\n',out,flags=re.S)
# Separate finite residues into independent kernel checks to bound peak memory.
old='theorem S_base30 : ∀ r : Fin 30, SN ((r.val + 6 : ℕ) : ℤ) = b (r.val + 6) := by decide +kernel'
new=render(row_values(out,14,12,6,30),14,12,6)
(BASE/'finite_sum_fragment.lean').write_text(new)
assert old in out;out=out.replace(old,new)
old='theorem small_ok : ∀ n : Fin 6,\n    (smallFinset.filter (fun v => decide (F v = (n.val : ℤ)))).card = b n.val := by\n  decide +kernel'
new=(BASE/'small_certificate_fragment.lean').read_text()
assert old in out;out=out.replace(old,new)
p=BASE/'a320493'/'oeis-a320493.lean';p.write_text(out)
report={'target':'oeis-a320493','parent_statement_pr':94042,'root':[-1,1],'lattice_root':list(root),'graph_edges_independently_verified':len(indep),'far_threshold':R,'count_threshold':N,'descent_rule_counts':dict(types),'near_vertices':len(hints),'count_interval_base_checks':14*12*30,'shell_formula_base_checks':30,'small_shell_checks':6,'proof_path':p.relative_to(BASE).as_posix(),'status':'generated complete proof; requires Lean compilation','may_submit':False}
(BASE/'a320493'/'generation-report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
