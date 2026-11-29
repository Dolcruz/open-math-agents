"""Search the component of the binary factor containing 5 and 19."""

from flint import fmpq as Q
from unitary_eleven_forest import candidates, tail_ratio


def check(tokens, bits=390, target=Q(513,512), available=(19,), forbidden=()):
    lower = target*(1-Q(1,2**bits))
    upper = target*(1+Q(1,2**bits))
    visited = deepest = 0

    def visit(first, weight, free, remaining, depth):
        nonlocal visited, deepest
        visited += 1
        deepest = max(deepest,depth)
        if weight >= upper:
            return
        if weight >= lower:
            raise ArithmeticError(("near the limiting abundance",weight,depth))
        first = max(first,int(weight/(upper-weight))+1)
        if weight*tail_ratio(first,free,remaining)<lower:
            return
        k = len(free)+remaining
        def fails(m):
            return weight*(m+1)**(k+1) < lower*(m-1)**k*(m-3)
        last = 2*first
        while not fails(last):
            last *= 2
        for p,group,j in candidates(free,remaining,first,last-1):
            if p in forbidden or fails(p):
                continue
            visit(p+1,weight*Q(p+1,p),tuple(q for q in free if q not in group)+(p,),
                  remaining-j,depth+1)

    visit(5,Q(1),available,tokens,0)
    return visited,deepest


if __name__ == "__main__":
    for s in (2,3):
        print(s,check(s),flush=True)
    for p in (3,5,7):
        target = Q(2**p+1,2**p)
        print("one three",p,check(1,target=target,available=()),flush=True)
