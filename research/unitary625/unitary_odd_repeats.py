"""Exact path bounds for odd v2(n), with an arbitrary number of repeated primes."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt, prod


@cache
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def g(p):
    return F(p+1,p)


def tail(p):
    return F(p+1,p-1)


@cache
def path(p,bases,steps):
    if steps==0:
        return tail(p)
    # The parent has the form 2*k*p-1. Every unseen parent is at least 8*p-1.
    best=tail(8*p-1)
    for multiplier in (2,4,6):
        q=multiplier*p-1
        if q%3==1 and q not in bases and prime(q):
            best=max(best,path(q,bases,steps-1))
    return g(p)*best


@cache
def admissible_multiplier(k,bases):
    for p in range(3,k+1,2):
        if k%p==0 and prime(p) and p not in bases:
            if p%3!=1 or k%(p*p)==0:
                return False
    return True


@cache
def detailed_path(p,bases,steps,root31):
    if root31 and p==31:
        return g(31)*g(61)
    if not steps:
        return tail(p)
    best=F(1)
    for k in range(2,101,6):
        q=k*p-1
        if tail(q)<=best:
            break
        if q not in bases and k%p and admissible_multiplier(k,bases) and prime(q):
            best=max(best,detailed_path(q,bases,steps-1,root31))
    else:
        q=104*p-1
    return g(p)*max(best,tail(q))


def fixed_bases(bases,delta,detailed=False,root31=False):
    upper=g(3)*F(1025,1024)*prod(g(z*z) for z in bases)
    cutoff=2**14
    def contribution(d,remaining):
        nonlocal upper
        if not remaining:
            v=2*d
            while v<=cutoff:
                q=v-1
                if q>=4 and q%3==1 and q not in bases and prime(q):
                    upper*=detailed_path(q,bases,3,root31) if detailed else path(q,bases,3)
                v*=2
            return F(4,v)
        z,*rest=remaining
        tail_loss=F(0)
        while 2*d<=cutoff:
            tail_loss+=contribution(d,rest)
            d*=z
        return tail_loss+F(2*z,d*(z-1))*prod(F(y,y-1) for y in rest)
    rem=contribution(1,bases)
    extra=F(4,3)*prod(F(z,z-1) for z in bases)*delta/(1-delta)
    assert rem<1 and extra<1
    return upper/((1-rem)*(1-extra)*(1-delta*delta))


def run():
    ds=(7,13,19,31,37,43,61,67)
    for m in (3,5,7,9):
        assert g(2**m)*g(3)*prod(g(p) for p in ds[:m-1])<2
    # The three first Mersenne ends, using the first possible parents.
    U7=g(7)*max(tail(41),g(13)*tail(103))
    U31=g(31)*max(tail(123),g(61)*tail(487))
    U127=g(127)*tail(507)
    for q in (25,51,77,121,243,365,253):
        assert not prime(q)
    K=g(3)*F(1025,1024)*U7*U31*U127*F(512,511)
    assert K==F(8598323200,4806612657)
    delta=F(1,28)
    h=delta+F(1,29)
    assert K<2*(1+h)*(1-F(7,3)*h)
    for z in (7,11,13,17,19,23):
        U=fixed_bases((z,),delta)
        print(z, (10000*U).__ceil__(),flush=True)
        assert U<2
    delta=F(1,150)
    assert F(1,37)+delta<=F(1,28)
    pairs=list(combinations((7,11,13,17,19,23,29,31),2))
    upper,bases=max((fixed_bases(b,delta),b) for b in pairs)
    print('two smallest',len(pairs),bases,(100000*upper).__ceil__())
    assert upper<2
    delta=F(1,4096)
    assert F(1,157)+delta<=F(1,150)
    primes=[p for p in range(7,157) if prime(p)]
    triples=[b for b in combinations(primes,3) if F(1,b[1])+F(1,b[2])+delta>F(1,28)]
    residual=[b for b in triples if fixed_bases(b,delta)>=2]
    print('three smallest',len(triples),'first residuals',len(residual))
    residual=[b for b in residual if fixed_bases(b,delta,detailed=True)>=2]
    assert residual==[(11,17,19)]
    b=residual[0]
    correction=g(17**4)*g(19**4)/(g(17**2)*g(19**2))
    high=fixed_bases(b,delta,detailed=True)*correction*g(11**4)/g(11**2)
    low=fixed_bases(b,delta,detailed=True,root31=True)*correction
    print('last triple',b,(high*100000).__ceil__(),(low*100000).__ceil__())
    assert max(high,low)<2


if __name__=='__main__':
    run()
