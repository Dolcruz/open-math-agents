"""Bound the 2-adic contribution of the subtree rooted in 3^e+1."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import prod

from unitary_single_paths import possible_prime


def check(u, exponent=914):
    # The other subtree contributes 3^h, so 1 < 2^u/3^h < 2.
    h=0
    while 3**(h+1)<2**u:
        h+=1
    target=F(2**u,3**h)
    lower=target*3**exponent/(3**exponent+1)
    states=0
    assert u>=2
    if target>=2 or target<=F(6,5):return states

    @cache
    def prime_candidate(p):return possible_prime(p)

    def visit(minimum,free,ratio,remaining):
        nonlocal states
        states+=1
        if ratio>=target:return
        if ratio>=lower:
            raise ArithmeticError(('unresolved ratio',u,free,ratio))
        if remaining==0:return
        # If p is the next prime then every remaining factor is <=1+1/p.
        # For p>k, (1+1/p)^k <= 1/(1-k/p).
        low=max(minimum, int(ratio/(target-ratio))+1)
        high=int(remaining*lower/(lower-ratio))
        if low>high:return
        for size in range(len(free)+1):
            for group in combinations(free,size):
                odd=prod(group)
                while 2*odd<=high+1:
                    start=max(1,((low+odd-1)//odd).bit_length()-1)
                    for i in range(start,remaining+1):
                        p=(odd<<i)-1
                        if p>high:break
                        if p<low or p in (3,5) or not prime_candidate(p):continue
                        # Unused primes not dividing 3^e+1 require a future
                        # successor. One such successor can absorb several.
                        nxt=tuple(q for q in free if q not in group)+(p,)
                        if remaining==i and any(q<1829 or q%4!=1 for q in nxt):continue
                        visit(p+1,nxt,ratio*F(p+1,p),remaining-i)
                    odd*=3
    # 3^e+1 contributes one factor 2; 5+1 contributes another.
    visit(7,(),F(6,5),u-2)
    return states


if __name__=='__main__':
    import sys
    for u in range(2, int(sys.argv[1])+1):
        print(u,check(u),flush=True)
