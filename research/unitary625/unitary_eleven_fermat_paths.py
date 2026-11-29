"""Check the 29 case using the unique unsupplied prime that is 2 modulo 3."""

from functools import cache
from itertools import combinations
from math import prod

from flint import fmpq as Q
from unitary_eleven_forest import FORBIDDEN, UPPER, candidates, path, prime, tail_ratio


SEEDS = (5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367)
PAID = frozenset(p for p in SEEDS if any((q+1) % p == 0 for q in SEEDS))


@cache
def suffix(p, depth):
    if not depth:
        return path(p)
    best = path(26*p-1)
    for m in range(2, 26, 2):
        q = m*p-1
        if path(q) <= best:
            break
        if q % 3 != 1 or q in SEEDS or q in FORBIDDEN or not prime(q):
            continue
        if any((q+1) % t == 0 for t in PAID | FORBIDDEN) or m % p == 0:
            continue
        best = max(best, suffix(q, depth-1))
    return Q(p+1,p)*best


def closed_root_cap(first, last, free):
    # Direct an edge to a smaller unseen divisor whenever one exists.
    # Every path then starts with a successor supported by the known set.
    weights = {p: path(last) for p in free}
    pure = Q(1)
    for size in range(len(free)+1):
        for group in combinations(free,size):
            d = prod(group)
            x = d << max(1,(first//d).bit_length())
            while x-1 < last:
                p = x-1
                if p % 3 == 1 and p not in SEEDS and p not in FORBIDDEN and prime(p):
                    bound = suffix(p, 3)
                    if group:
                        weights[group[0]] = max(weights[group[0]], bound)
                    else:
                        pure *= bound
                x *= 2
    # Undisplayed pure starts have 2^i >= last+1.
    start = 1 << last.bit_length()
    return pure * Q(start,start-4) * prod(weights.values())


@cache
def fermat_factor(p):
    if p < 11777 or p % 256 != 1 or p % 9 not in (2, 5):
        return False
    power_of_two = (p-1) & -(p-1)
    if pow(2, power_of_two, p) != 1:
        return False
    return pow(2, 128, p) != 1


def check():
    lower = UPPER * Q(2**128, 2**128+1)
    product = prod(p+1 for p in SEEDS)
    free = tuple(p for p in SEEDS if product % p)
    ratio = prod(Q(p+1, p) for p in SEEDS)
    visited = 0
    largest = 0
    deepest = 0

    def visit(first, ratio, free, reserve, depth):
        nonlocal visited, largest, deepest
        visited += 1
        deepest = max(deepest, depth)
        if ratio >= UPPER:
            return
        if ratio >= lower:
            raise ArithmeticError(('prefix in binary tolerance', first, ratio))
        first = max(first, int(ratio / (UPPER-ratio))+1)
        # Until the source prime is selected it cannot support any larger
        # successor. Deleting it costs at most 1 + 1/max(11777,first).
        correction = Q(max(first, 11777)+1, max(first, 11777)) if reserve else Q(1)
        if ratio*correction*tail_ratio(first, free, 0) < lower:
            return
        def impossible(m):
            k = len(free)
            c = Q(max(m,11777)+1,max(m,11777)) if reserve else Q(1)
            return c*ratio*(m+1)**(k+1) < lower*(m-1)**k*(m-3)
        last = 2*first
        while not impossible(last):
            last *= 2
        largest = max(largest, last)
        if ratio*correction*closed_root_cap(first,last,free) < lower:
            return
        for p, group, j in candidates(free, int(reserve), first, last-1):
            if p in SEEDS or impossible(p):
                continue
            source = p % 3 == 2
            if source and (not reserve or j != 1 or not fermat_factor(p)):
                continue
            remaining = tuple(q for q in free if q not in group)
            if not source:
                remaining += (p,)
            visit(p+1, ratio*Q(p+1,p), remaining, reserve and not source, depth+1)

    visit(5, ratio, free, True, 0)
    return visited, deepest, largest


if __name__ == '__main__':
    print('prefixes, maximum depth, maximum cutoff:', check())
