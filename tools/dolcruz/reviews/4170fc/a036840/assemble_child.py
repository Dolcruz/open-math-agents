from pathlib import Path
from functools import lru_cache
from math import prod
p=Path(__file__).parent
@lru_cache(None)
def factors(n):
    out=[];q=2
    while q*q<=n:
        if n%q==0:
            e=0
            while n%q==0:n//=q;e+=1
            out.append((q,e))
        q+=1
    if n>1:out.append((n,1))
    return out
@lru_cache(None)
def phi(n):
    a=n
    for q,e in factors(n):a=a//q*(q-1)
    return a
@lru_cache(None)
def sig(n):
    return 0 if n==0 else prod((q**(e+1)-1)//(q-1) for q,e in factors(n))
phis={};sigs={}
for n in range(101):
    a=n;trace=[a]
    for k in range(22):
        b=phi(a) if k%2==0 else sig(a)
        (phis if k%2==0 else sigs)[a]=b;a=b;trace.append(a)
    assert trace[22]==trace[10]
old=(p/'body.lean').read_text();prefix=old.split('set_option maxRecDepth',1)[0].split('theorem phi_',1)[0]
lemma=''
for name,vals,f in [('phi',phis,'Nat.totient'),('sigma',sigs,'sigma')]:
    for a,b in sorted(vals.items()):
        lemma+=f'set_option maxRecDepth 4096 in\ntheorem {name}_{a} : {f} {a} = {b} := by decide\n'
names=[f'{name}_{a}' for name,vals in [('phi',phis),('sigma',sigs)] for a in sorted(vals)]
cert='\nset_option maxRecDepth 4096 in\nset_option maxHeartbeats 2000000 in\ntheorem checked_seeds : ∀ n : Fin 101, T n.val 22 = T n.val 10 := by\n  intro n\n  fin_cases n <;> norm_num only [T, Nat.even_iff, if_true, if_false, '+', '.join(names)+']\n'
suffix='end A036840FiniteSeeds'+old.split('end A036840FiniteSeeds',1)[1]
body=prefix+lemma+cert+'\n'+suffix
body=body.replace('The finite certificate is checked by the Lean kernel using `decide`.','Each distinct numerical transition is checked by the Lean kernel using\n`decide`; the finite seed traces are then rewritten using those lemmas.')
(p/'body.lean').write_text(body)
s=(p/'statement.lean').read_text();defs=s.split('namespace OMA.S_oeis_a036840',1)[1].split('/-- The conjecture',1)[0]
r=(p/'parent.lean').read_text();h1='def H1 : Prop :='+r.split('def H1 : Prop :=',1)[1].split('/-- Tail:',1)[0]
imports='import Mathlib.Data.Nat.Totient\nimport Mathlib.Algebra.Group.Nat.Even\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.NormNum\n'
local=imports+'namespace OMA.S_oeis_a036840\n'+defs+'\nend OMA.S_oeis_a036840\nnamespace OMA.R_oeis_a036840_R1\nopen OMA.S_oeis_a036840\n'+h1+'\nend OMA.R_oeis_a036840_R1\n'
(p/'Standalone.lean').write_text(local+body+'\n#print axioms OMA.solution\n')
(p/'proofs/oeis-a036840.R1.H1.lean').write_text('import OMAReductions.R_oeis_a036840_R1\nimport Mathlib\n\n'+body)
print({'phi_transitions':len(phis),'sigma_transitions':len(sigs),'proof_bytes':len(body.encode())})
