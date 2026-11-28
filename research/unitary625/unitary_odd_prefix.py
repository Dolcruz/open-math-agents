"""Bounds for completions of a specified set of small simple primes."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod

from unitary_odd_repeats import g, prime, tail
from unitary625_small import checked_factors


@cache
def odd_factors(n):
    while n%2==0:
        n//=2
    out=[]
    d=3
    while d*d<=n:
        while n%d==0:
            out.append(d)
            n//=d
        d+=2
    if n>1:
        out.append(n)
    return tuple(out)


def supplied(bases,exact,unknown_mass=0):
    pending=[z**e+1 for z,e in exact.items()]
    fixed=set()
    mult={z:0 for z in bases}
    while pending:
        for p,e in checked_factors(pending.pop()).items():
            if p==2:
                continue
            if p in bases:
                mult[p]+=e
                if p in exact and mult[p]>exact[p]:
                    return None
                continue
            if unknown_mass and p*unknown_mass>=1:
                # This divisor may be an additional repeated prime. Leave it
                # in the general bound and draw no conclusions from its seed.
                continue
            if p%3!=1 or e>1 or p in fixed:
                return None
            fixed.add(p)
            pending.append(p+1)
    return fixed,mult


def prefix_bound(bases,delta,H,minimum=None,exact=None,cut=2**14):
    assert not delta or H*delta<1
    exact=exact or {}
    minimum=minimum or {}
    base=supplied(bases,exact,delta)
    if base is None:
        return F(0),()
    fixed,mult=base
    basic=F(1025,1024)*g(3)
    basic*=prod(g(p) for p in fixed)
    extra=F(4,3)*prod(F(z,z-1) for z in bases)*delta/(1-delta)
    basic/=((1-extra)*(1-delta*delta))
    P=[p for p in range(7,H+1,6) if p not in bases and p not in fixed and prime(p)]
    S=set(bases)

    smooth=[]
    def scan(d,rest):
        if not rest:
            v=2*d
            while v<=cut:
                q=v-1
                if q>H and q%3==1 and q not in S and q not in fixed and prime(q):
                    smooth.append(q)
                v*=2
            return F(4,v)
        z,*rs=rest
        loss=F(0)
        while 2*d<=cut:
            loss+=scan(d,rs)
            d*=z
        return loss+F(2*z,d*(z-1))*prod(F(p,p-1) for p in rs)
    basic/=1-scan(1,bases)

    def complete(X,free):
        def eligible(k):
            fs=odd_factors(k)
            # A known closed, absent or nonsimple smaller factor cannot occur.
            return all(c in S or (c not in fixed and (c>H or c in free)
                                  and c%3==1 and fs.count(c)==1) for c in fs)
        # This small multiplier test is used only below 104. An additional
        # repeated prime must exceed that range whenever delta is nonzero.
        assert not delta or 104*delta<1

        @cache
        def path(p,depth):
            if not depth:
                return tail(p)
            best=F(1)
            for k in range(2,101,6):
                q=k*p-1
                if tail(q)<=best:
                    break
                if q not in S and q not in fixed and k%p and eligible(k) and prime(q):
                    best=max(best,path(q,depth-1))
            else:
                q=104*p-1
            return g(p)*max(best,tail(q))

        U=basic*prod(g(p) for p in X)
        budgets={}
        for z in bases:
            used=mult[z]+sum(odd_factors(p+1).count(z) for p in X)
            if z in exact and used>exact[z]:
                return F(0)
            if z in exact:
                budgets[z]=exact[z]-used
            U*=g(z**max(2,used,exact.get(z,0),minimum.get(z,0)))
        weights=[(p,path(p,3)) for p in smooth]
        end_product=prod(w for _,w in weights)
        for z,budget in budgets.items():
            no_charge=F(1)
            best=[F(1)]*(budget+1)
            for p,w in weights:
                charge=odd_factors(p+1).count(z)
                if not charge:
                    no_charge*=w
                    continue
                for j in range(budget,charge-1,-1):
                    best[j]=max(best[j],best[j-charge]*w)
            end_product=min(end_product,no_charge*best[-1])
        U*=end_product
        for c in free:
            # Only weaker necessary conditions are used here. A large simple
            # factor of (q+1)/c is allowed in this upper bound.
            q=2*c*((H+1+2*c)//(2*c))-1
            best=F(1)
            while q<cut and tail(q)>best:
                k=(q+1)//c
                if (q%3==1 and q not in S and q not in fixed and k%c and prime(q)
                    and not fixed.intersection(odd_factors(k))
                    and all(p in S or (p in free and odd_factors(k).count(p)==1)
                            for p in odd_factors(k) if p<=H)):
                    best=max(best,path(q,3))
                q+=2*c
            U*=max(best,tail(q))
        return U

    def choices(i,X,free):
        if i==len(P):
            yield complete(X,free),X
            return
        p=P[i]
        yield from choices(i+1,X,free)
        fs=[q for q in odd_factors(p+1) if q not in S]
        if len(set(fs))==len(fs) and all(q in free for q in fs):
            yield from choices(i+1,X+(p,), (free-set(fs))|{p})
    return max(choices(0,(),set()))


def four(d=F(1,8192)):
    from unitary_odd_repeats import fixed_bases
    w_limit=(1/(F(1,4096)-d)).__ceil__()
    r_limit=(2/(F(1,150)-d)).__ceil__()
    y_limit=(3/(F(1,28)-d)).__ceil__()
    primes=[p for p in range(7,w_limit) if prime(p)]
    small=[p for p in primes if p<r_limit]
    counts=dict(triples=0,quartets=0,powers=0)
    residual=[]
    for b in combinations(small,3):
        z,y,r=b
        if y>=y_limit or F(1,y)+F(2,r)+d<=F(1,28):
            continue
        wmin=next(p for p in primes if p>r)
        if F(1,r)+F(1,wmin)+d<=F(1,150):
            continue
        counts['triples']+=1
        base=fixed_bases(b,F(0))
        detailed=None
        coefficient=F(4,3)*prod(F(p,p-1) for p in b)
        for w in primes:
            if w<=r:
                continue
            h=F(1,w)+d
            if F(1,y)+F(1,r)+h<=F(1,28) or F(1,r)+h<=F(1,150):
                break
            room=2*(1-h*h)*(1-coefficient*h/(1-h))
            if base<room:
                break
            if w>104:
                if detailed is None:
                    detailed=fixed_bases(b,F(0),detailed=True)
                if detailed<room:
                    break
            A=b+(w,)
            counts['quartets']+=1
            if fixed_bases(A,d)<2 or fixed_bases(A,d,detailed=True)<2:
                continue
            counts['powers']+=1
            for es in product((2,3,4),repeat=4):
                exact={p:e for p,e in zip(A,es) if e<4}
                kwargs=dict(minimum=dict(zip(A,es)),exact=exact)
                U,_=prefix_bound(A,d,43,**kwargs)
                if U>=2:
                    U,_=prefix_bound(A,d,43,cut=2**18,**kwargs)
                if U>=2:
                    residual.append((A,es,U))
    print(counts,'unresolved',[(A,es,float(U)) for A,es,U in residual],flush=True)
    assert not residual


if __name__=='__main__':
    four()
