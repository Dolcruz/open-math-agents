"""Independent completion by the smallest prime power among required bases."""

from collections import Counter
from math import gcd, prod
import sys

from sympy import integer_nthroot, isprime, perfect_power, primerange
from unitary625_small import checked_factors


def prime_base(v):
    if v < 2:
        return None
    for p in (2,3,5,7,11,13):
        if v%p==0:
            e=0
            while v%p==0:
                v//=p
                e+=1
            return (p,e) if v==1 else None
    if isprime(v):
        return v,1
    power = perfect_power(v)
    if power:
        p,e=map(int,power)
        if isprime(p):
            return p,e
    return None


def all_powers(a,b):
    for e in range(1,b.bit_length()):
        lo = int(integer_nthroot(a-1,e)[0])+1
        hi = int(integer_nthroot(b,e)[0])
        for p in primerange(lo,hi+1):
            yield int(p), int(p)**e


def search(k):
    answers=set()
    counts=Counter()

    def walk(N,D,selected,lower,unknown_min,s):
        # N/D = required product of the remaining abundancies, in lowest terms.
        counts[s] += 1
        if N<=D or gcd(D,selected)>1:
            return
        if s==1:
            x,rem=divmod(D,N-D)
            if rem or x<unknown_min or gcd(x,selected)>1:
                return
            pp=prime_base(x)
            if pp is None:
                return
            p,e=pp
            if any(q!=p or x<b for q,b in lower.items()):
                return
            assert checked_factors(x)=={p:e}
            answers.add(selected*x)
            return
        need=dict(lower)
        core=D
        for p,bound in tuple(need.items()):
            power=1
            while core%p==0:
                core//=p
                power*=p
            need[p]=max(bound,power)
        if core>1:
            space=s-len(need)
            if space<=0:
                return
            if space==1:
                pe=prime_base(core)
                if pe is None:
                    return
                p,e=pe
                need[p]=max(core,unknown_min)
            else:
                for p,e in checked_factors(core).items():
                    need[p]=max(p**e,unknown_min)
        if len(need)>s:
            return

        def recurse(p,x,bounds,lo):
            a,b=N*x,D*(x+1)
            common=gcd(a,b)
            walk(a//common,b//common,selected*x,bounds,lo,s-1)

        if 2 in need:
            # In N/D, v2(D)-v2(N) is the current binary valuation
            # deficit. All remaining nonbinary successors are even.
            deficit=((D&-D).bit_length()-(N&-N).bit_length())+s-1
            need[2]=max(need[2],1<<max(0,deficit))
        elif selected%2==0 and (N&-N).bit_length()-1<s:
            return
        gap=N-D
        first_bound=s*N//gap-1
        floor=max(unknown_min,D//gap+1)
        if floor>first_bound:
            return
        free=s-len(need)
        if free>1:
            def feasible(t):
                a,b=D*(t+1)**free,N*t**free
                for p,bound in need.items():
                    x=p
                    while x<max(t,bound):
                        x*=p
                    a*=x+1
                    b*=x
                return a>=b
            if not feasible(floor):
                return
            if not feasible(first_bound):
                left,right=floor,first_bound
                while right-left>1:
                    mid=(left+right)//2
                    if feasible(mid):
                        left=mid
                    else:
                        right=mid
                first_bound=left
            for p,x in all_powers(floor,first_bound):
                if selected%p==0 or x<need.get(p,0):
                    continue
                nxt={q:max(v,x+1) for q,v in need.items() if q!=p}
                recurse(p,x,nxt,x+1)
            return
        # At most one unknown prime can precede the least required value.
        ceiling=first_bound
        if free:
            ceiling=max(ceiling,(s-1)*N*floor//(gap*floor-D)-1)
        for p,bound in need.items():
            x=p
            while x<max(bound,floor):
                x*=p
            while x<=ceiling:
                nxt={q:max(v,x+1) for q,v in need.items() if q!=p}
                recurse(p,x,nxt,unknown_min if free else x+1)
                x*=p

    walk(2,1,1,{2:2},2,k)
    print(k,sorted(answers),dict(sorted(counts.items())),flush=True)
    return answers


if __name__=='__main__':
    for k in map(int,sys.argv[1:]):
        search(k)
