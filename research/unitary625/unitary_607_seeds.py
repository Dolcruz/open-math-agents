"""Follow the simple prime factors forced by a specified successor divisor."""

from collections import deque
from fractions import Fraction as F
from math import prod
from sympy import primerange

from unitary625_small import checked_factors
from unitary_607_certificates import FACTORS


CORE = (65537, *FACTORS)
PREFIX = (3, 5, 7, 19, 31, 223, 607)


def closure(support,seeds):
    known=set(PREFIX)
    used=set()
    todo=deque([*(p+1 for p in PREFIX),*seeds])
    while todo:
        for q,e in checked_factors(todo.popleft()).items():
            if q==2 or q in support:continue
            if q in used or e>1 or (q<5707 and q not in PREFIX and q!=3967):
                return None
            used.add(q)
            if q not in known:
                known.add(q)
                todo.append(q+1)
    return tuple(sorted(known)),used


def rank_seven(parts=(1,2,4)):
    groups={i:[] for i in parts}
    candidates=[]
    for z in primerange(5707,41000):
        S=(*CORE,z)
        if prod(F(q+1,q-9) for q in S)>F(2101,2097):continue
        if prod(1+F(5,q) for q in S)<=F(5001,5000):continue
        candidates.append(z)
        for d in groups:
            if closure(S,[z**d+1]) is not None:
                groups[d].append(z)
    return candidates,groups


if __name__=="__main__":
    candidates,groups=rank_seven()
    assert len(candidates)==3522 and (min(candidates),max(candidates))==(5717,40823)
    assert groups=={1:[7933,8191,16381,19423,37633],2:[],4:[]}
    for d,values in groups.items():
        print("dyadic part",d,"survivors",len(values),values,flush=True)
    p=4365089
    for t,w in enumerate((3,84589,87121,97,193,769)):
        assert checked_factors(w)=={w:1} and pow(p,2**t,w)==w-1
    assert 84589>max(candidates) and 87121>max(candidates)
    assert 84589 not in CORE and 87121 not in CORE
    assert (84589+1)%11==0 and (87121+1)%127==0
    assert {11,127,97,193,769}.isdisjoint(PREFIX)
    divisor=2**48*prod(PREFIX)*prod(q**e for q,e in zip(CORE,(16,64,8,16,4,16)))
    assert divisor>10**1371
    print('Forced divisor has',len(str(divisor)),'digits.')
