"""Exhaust the unitary-perfect equation up to an inclusive integer bound."""

from collections import Counter
from math import gcd, prod
import sys

from sympy import nextprime
from unitary625_small import checked_factors


def search(limit):
    solutions = []
    stats = Counter()

    def visit(selected, N, D):
        # N/D is the product of the abundancies still required.
        stats['nodes'] += 1
        if gcd(selected,D)>1 or selected*D>limit or N<D:
            return
        if N==D:
            assert D==1
            factors=checked_factors(selected)
            assert prod(p**e+1 for p,e in factors.items())==2*selected
            solutions.append(selected)
            return
        # The selected binary component makes 1 < N/D < 2 here.
        assert D>1
        bits=(N&-N).bit_length()-1
        if bits==0:
            return
        forced=checked_factors(D)
        if len(forced)>bits:
            return
        room=limit//(selected*D)
        a,b=D,N
        for p,e in forced.items():
            power=p**e
            a*=power+1
            b*=power
        q=3
        for _ in range(bits-len(forced)):
            while selected%q==0 or q in forced:
                q=int(nextprime(q))
            if q>room:
                break
            room//=q
            a*=q+1
            b*=q
            q=int(nextprime(q))
        if a<b:
            return
        p=max(forced)
        x=p**forced[p]
        max_power=(limit//(selected*D))*x
        while x<=max_power:
            top,bottom=N*x,D*(x+1)
            common=gcd(top,bottom)
            visit(selected*x,top//common,bottom//common)
            x*=p

    x=2
    while x*(x+1)<=limit:
        visit(x,2*x,x+1)
        x*=2
    result=sorted(solutions)
    assert len(set(result))==len(result)
    print('limit',limit,'solutions',result,'visited',dict(stats),flush=True)
    return result


if __name__=='__main__':
    for digits in map(int,sys.argv[1:]):
        search(10**digits)
