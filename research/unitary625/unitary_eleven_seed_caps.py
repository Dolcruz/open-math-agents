"""Upper abundance after prescribing a closed finite set of simple primes."""

from functools import cache
from fractions import Fraction as Q
from math import prod
from collections import Counter
from sympy import factorint

from unitary_eleven_donors import FORBIDDEN, prime, ceiling


@cache
def factors(n):
    fs = tuple((int(p), int(a)) for p, a in factorint(n).items())
    assert prod(p**a for p, a in fs) == n and all(prime(p) for p, _ in fs)
    return fs


def cap(seeds, *, absent=(), binary=(), reserved=0, depth=4):
    blocked = FORBIDDEN | set(absent)
    known = set()
    due = list(seeds)
    spent = Counter(binary)
    while due:
        p = due.pop()
        if p in known:
            continue
        if p in blocked or not prime(p):
            return Q(0)
        known.add(p)
        for r, e in factors(p+1):
            if r != 2:
                spent[r] += e
                if r != 3:
                    due.append(r)
    tokens = 8-spent[3]-reserved
    if tokens < 0 or any(r != 3 and j > 1 for r, j in spent.items()):
        return Q(0)

    @cache
    def feasible(p):
        if p in known:
            return True
        if p in blocked:
            return False
        return all(r == 2 or (e <= 8-spent[3] if r == 3 else
                               e == 1 and not spent[r] and feasible(r))
                   for r, e in factors(p+1))

    @cache
    def multiplier(m):
        fs = dict(factors(m))
        j = fs.pop(3, 0)
        fs.pop(2, None)
        if any(e != 1 or spent[r] or not feasible(r) for r, e in fs.items()):
            return None
        return j, fs

    @cache
    def extension(p, d, k):
        if d == 0:
            return ceiling(2*p-1)
        best = Q(1)
        for m in range(2, 1000, 2):
            q = m*p-1
            if ceiling(q) <= best:
                break
            admissible = multiplier(m)
            if admissible is None:
                continue
            j, others = admissible
            if j > k or p in others or q in known or q in blocked or not prime(q):
                continue
            best = max(best, Q(q+1, q)*extension(q, d-1, k-j))
        else:
            best = max(best, ceiling(1000*p-1))
        return best

    base = prod(Q(p+1, p) for p in known)
    best = [base]* (tokens+1)
    for p in sorted(known):
        if not spent[p]:
            before = best.copy()
            for k in range(tokens+1):
                best[k] = max(before[k-j]*extension(p, depth, j) for j in range(k+1))
    for j in range(tokens+1):
        for i in range(1, 32):
            p = 2**i*3**j-1
            if p in known or p in blocked or not prime(p):
                continue
            old = best.copy()
            for k in range(j, tokens+1):
                best[k] = max([old[k]]+
                              [old[k-j-h]*Q(p+1, p)*extension(p,depth,h)
                               for h in range(k-j+1)])
    return best[tokens]/(1-Q(6,2**32))


if __name__ == "__main__":
    for donor, seeds in [(19,(5,11,19)), (29,(5,11,23,29,31,43,47,61)),
                         (79,(5,11,23,31,43,47,61,79,127,157))]:
        print(donor, "normal", float(cap(seeds)),
              "8 mod 16", float(cap((*seeds,257), binary=(257,))),
              "128 divides", float(cap(seeds, reserved=1)*Q(1026,1025)), flush=True)
    target = Q(6561,4096)*Q(2**128,2**128+1)
    seed79 = (5,11,23,31,43,47,61,79,127,157)
    assert cap(seed79,reserved=1)*Q(1026,1025) < min(target, Q(1599,1000))
    seed29 = [5,11,23,29,31,43,47,61]
    for p in (71,127,283,367):
        bound = cap(seed29,absent=(p,),reserved=1)*Q(11778,11777)
        assert bound < Q(16018,10000) < target
        print("29 without", p, "at most", float(bound))
        seed29.append(p)
