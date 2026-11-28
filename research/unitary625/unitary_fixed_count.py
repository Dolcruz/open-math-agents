"""Enumerate unitary perfect numbers by distinct prime-power components."""

from collections import Counter
from itertools import chain
from math import gcd, prod
import sys

from sympy import integer_nthroot, isprime, perfect_power, primerange
from unitary625_small import checked_factors


def powers(low,high):
    for p in primerange(low,high+1):
        yield int(p),1,int(p)
    for e in range(2,high.bit_length()):
        a = int(integer_nthroot(low-1,e)[0])+1
        b = int(integer_nthroot(high,e)[0])
        for p in primerange(a,b+1):
            yield int(p),e,int(p)**e


def fixed_powers(p,minimum,low,high):
    v = p**minimum
    while v < low:
        v *= p
        minimum += 1
    while v <= high:
        yield p,minimum,v
        v *= p
        minimum += 1


def smooth_successors(used,needed,forced,low,high,remaining):
    factors = [(p, -needed.get(p,0)-(remaining-1 if p==2 else 0)) for p in used]
    factors += [(p,None) for p in forced]
    def generate(i,v):
        if i==len(factors):
            x=v-1
            if low<=x<=high:
                pp=perfect_power(x)
                p,e=map(int,pp) if pp else (x,1)
                if p not in used and p not in forced and isprime(p):
                    yield p,e,x
            return
        p,cap=factors[i]
        j=0
        while v<=high+1 and (cap is None or j<=cap):
            yield from generate(i+1,v)
            v*=p
            j+=1
    yield from generate(0,1)


def search(total):
    stats = Counter()
    answers = set()

    def visit(A,B,used,needed,low,remaining):
        stats[remaining] += 1
        gap = 2*B-A
        if gap <= 0:
            return
        forced = {p:e for p,e in needed.items() if e>0}
        if forced.keys() & used.keys():
            return
        if 2 in used:
            if -needed.get(2,0) < remaining:
                return
        else:
            forced[2] = max(1,needed.get(2,0)+remaining-1)
        if len(forced)>remaining:
            return
        if remaining == 2:
            # The factorization (gap*x-A)(gap*y-A)=2*A*B
            # bounds either component, even if the selected base is the larger.
            assert forced
            p = max(forced)
            last = (2*A*B+A)//gap
            for _,e,x in fixed_powers(p,forced[p],max(low,A//gap+1),last):
                y,rem = divmod(A*(x+1),gap*x-A)
                if rem or y<low or gcd(y,x*prod(used))>1:
                    continue
                factors=checked_factors(y)
                if len(factors)!=1:
                    continue
                q,f=next(iter(factors.items()))
                powerset=dict(used)|{p:e,q:f}
                vs=[a**b for a,b in powerset.items()]
                assert len(vs)==total and prod(v+1 for v in vs)==2*prod(vs)
                answers.add(prod(vs))
            return
        # If every unassigned value is >=x, its reciprocal product gives
        # A/(2B) >= 1-remaining/(x+1).
        high = 2*B*remaining//gap-1
        low = max(low,A//gap+1)
        if low>high:
            return
        def enough(t):
            a = A*(t+1)**(remaining-len(forced))
            b = 2*B*t**(remaining-len(forced))
            for p,e in forced.items():
                power = p**e
                while power < t:
                    power *= p
                a *= power+1
                b *= power
            return a>=b
        if not enough(low):
            return
        if not enough(high):
            left,right = low,high
            while right-left>1:
                mid=(left+right)//2
                if enough(mid):
                    left=mid
                else:
                    right=mid
            high=left
        if len(forced)>=remaining-1:
            required=(t for p,e in forced.items() for t in fixed_powers(p,e,low,high))
            extra = smooth_successors(used,needed,forced,low,high,remaining) if len(forced)<remaining else ()
            candidates=chain(required,extra)
        else:
            candidates=powers(low,high)
        for p,e,x in candidates:
            if p in used or e<forced.get(p,0):
                continue
            if any((x+1) % (q**(1-needed.get(q,0))) == 0 for q in used):
                continue
            AA,BB=A*(x+1),B*x
            g=gcd(AA,BB)
            nd=needed.copy()
            nd[p]=nd.get(p,0)-e
            for q,f in checked_factors(x+1).items():
                nd[q]=nd.get(q,0)+f
            visit(AA//g,BB//g,used|{p:e},nd,x+1,remaining-1)

    visit(1,1,{}, {2:-1},2,total)
    print(total,'components',sorted(answers),'visited',dict(sorted(stats.items())),flush=True)
    return answers


if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        search(n)
