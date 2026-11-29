"""Exclude odd binary exponents divisible by 9, 11, or 13."""

from collections import deque
from fractions import Fraction
from math import prod

from flint import fmpq as Q, fmpz
from unitary_eleven_forest import UPPER, candidates, tail_ratio
from unitary_eleven_seed_caps import cap, factors


def small_exponent(a):
    """Every simple prime is reached from one of the two nonsimple bases."""
    roots = deque([(2, 2**a + 1), (3, 3**11 + 1)])
    parents = {}
    leaves = {2: 0, 3: 0}
    while roots:
        parent, x = roots.popleft()
        factors = [(int(p), int(k)) for p, k in fmpz(x).factor()]
        assert prod(p**k for p, k in factors) == x
        for p, k in factors:
            assert fmpz(p).is_prime() and k > 0
            if p in leaves:
                leaves[p] += k
            elif k > 1 or p in parents:
                return ("collision", p, parent, parents.get(p, parent))
            else:
                parents[p] = parent
                roots.append((p, p+1))
    assert (leaves[2], leaves[3]) != (a+1, 11)
    return ("terminal exponents", leaves[2], leaves[3])


def exhaust(seeds, bits, binary, threes, trace=False):
    lower = UPPER * Q(2**bits, 2**bits + 1)
    source = prod(binary) * prod(p + 1 for p in seeds)
    budget = 8 - threes
    while source % 3 == 0:
        source //= 3
        budget -= 1
    assert budget >= 0
    free = tuple(p for p in seeds if source % p)
    visited = deepest = largest = 0

    def visit(first, ratio, free, remaining, prefix):
        nonlocal visited, deepest, largest
        visited += 1
        deepest = max(deepest, len(prefix))
        if trace and visited % 100000 == 0:
            print("prefixes", visited, "current depth", len(prefix), flush=True)
        if ratio >= UPPER:
            return
        if ratio >= lower:
            raise ArithmeticError(("prefix reaches the tolerance", prefix, str(ratio)))
        first = max(first, int(ratio/(UPPER-ratio))+1)
        if ratio*tail_ratio(first, free, remaining) < lower:
            return
        k = len(free) + remaining

        def too_large(m):
            return ratio*(m+1)**(k+1) < lower*(m-1)**k*(m-3)

        last = 2*first
        while not too_large(last):
            last *= 2
        largest = max(largest, last)
        for p, group, j in candidates(free, remaining, first, last-1):
            if p in seeds or too_large(p):
                continue
            available = tuple(q for q in free if q not in group) + (p,)
            visit(p+1, ratio*Q(p+1,p), available, remaining-j, prefix+(p,))

    visit(5, prod(Q(p+1,p) for p in seeds), free, budget, ())
    return visited, deepest, largest


def check(d, trace=False):
    for a in range(d, 128, 2*d):
        print(a, small_exponent(a), flush=True)
    roots = dict(factors(2**d+1))
    threes = roots.pop(3)
    assert all(k == 1 for k in roots.values())
    binary = tuple(roots)
    seeds = set(binary)
    queue = list(binary)
    while queue:
        p = queue.pop()
        for q, _ in factors(p+1):
            if q > 3 and q not in seeds:
                seeds.add(q)
                queue.append(q)
    if d in (3,5,7):
        # The general 19-supplier theorem applies once the binary exponent
        # reaches 128. These are the seeds of that alternative.
        seeds.update((5,11,19))
    threshold = Fraction(6561 * 2**128, 4096 * (2**128+1))
    additions = {3: (), 5: (31,), 7: ()}.get(d, (11,23,31,43,47,61,127))
    for p in additions:
        if p not in seeds:
            assert cap(seeds, absent=(p,), reserved=threes, binary=binary, depth=5) < threshold
            seeds.add(p)
    print("d", d, "prefixes, maximum depth, maximum cutoff",
          exhaust(sorted(seeds), 128, binary, threes, trace=trace), flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, choices=(3,5,7,9,11,13))
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    check(args.d, args.trace)
