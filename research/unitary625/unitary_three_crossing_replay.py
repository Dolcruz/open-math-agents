"""Independent integer replay of the mass and count bounds for one source."""

from itertools import combinations
from math import prod

from sympy import isprime


def replay(u, exponent):
    power=2**u
    three=1
    while 3*three<power:
        three*=3
    if power>=2*three or 5*power<=6*three:return 0
    lower_num=power*3**exponent
    lower_den=three*(3**exponent+1)
    stack=[(7,6,5,(),u-2)]
    seen=0
    while stack:
        lo,n,d,available,k=stack.pop()
        seen+=1
        if n*three>=power*d:continue
        gap=lower_num*d-lower_den*n
        if gap<=0:raise ArithmeticError(('unresolved approximation',u,n,d))
        if k==0:continue
        lo=max(lo,n*three//(power*d-n*three)+1)
        hi=k*lower_num*d//gap
        if lo>hi:continue
        # Test the true supremum when all k remaining primes are >=lo.
        if lower_den*n*(lo+1)**k<lower_num*d*lo**k:continue
        for count in range(len(available)+1):
            for used in combinations(available,count):
                start=prod(used)
                for twos in range(1,k+1):
                    w=start<<twos
                    if w>hi+1:break
                    while w-1<lo:w*=3
                    while w<=hi+1:
                        q=w-1
                        # A negative sympy.isprime for values over 2^64 still
                        # needs a compositeness witness for a rigorous exclusion.
                        if isprime(q) or (q>=2**64 and not has_witness(q)):
                            nxt=tuple(x for x in available if x not in used)+(q,)
                            stack.append((q+1,n*(q+1),d*q,nxt,k-twos))
                        w*=3
    return seen


def has_witness(n):
    d=n-1
    s=0
    while d%2==0:d//=2;s+=1
    for a in range(2,n):
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return True
    return False


if __name__=='__main__':
    import sys
    for u in range(2,int(sys.argv[1])+1):
        print(u,replay(u,int(sys.argv[2])),flush=True)
