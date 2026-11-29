"""Independent bounded-forest replay, using integer comparisons and one tail bound."""

from functools import cache
from itertools import combinations
from math import prod

from flint import fmpz


@cache
def prime(x):
    return bool(fmpz(x).is_prime())


def replay(num,den,tokens,available):
    scale = 2**48
    low,high,base = num*(scale-1),num*(scale+1),den*scale
    count = maximum = 0

    def visit(n,d,free,j,start,depth):
        nonlocal count,maximum
        count += 1
        maximum = max(maximum,depth)
        if base*n >= high*d:
            return
        if base*n >= low*d:
            raise ArithmeticError("unresolved forest in the target interval")
        start = max(start,base*n//(high*d-base*n)+1)
        k = j+len(free)
        def below(x):
            return base*n*(x+1)**(k+1) < low*d*(x-1)**k*(x-3)
        if below(start):
            return
        stop = start
        while not below(stop):
            stop *= 2
        for length in range(len(free)+1):
            for subset in combinations(free,length):
                rest = tuple(p for p in free if p not in subset)
                for cost in range(j+1):
                    m = 2*3**cost*prod(subset)
                    while m-1 < start:
                        m *= 2
                    while m-1 < stop:
                        p = m-1
                        if not below(p) and p not in (3,7,17,67,83,331,661) and prime(p):
                            visit(n*m,d*p,rest+(p,),j-cost,p+1,depth+1)
                        m *= 2
    visit(1,1,available,tokens,5,0)
    return count,maximum


if __name__ == "__main__":
    for p in (3,5,7,11,13):
        print(2**p+1,2**p,replay(2**p+1,2**p,1,()),flush=True)
    print(135,128,replay(135,128,2,(5,)),flush=True)
