"""Search the stripped balance for a single repeated odd prime 3 of exponent 11."""

from functools import cache
from math import prod
import argparse

from flint import fmpq as Q, fmpz


FORBIDDEN = frozenset((3, 7, 17, 67, 83, 331, 661))
UPPER = Q(6561, 4096)


@cache
def prime(p):
    return bool(fmpz(p).is_prime())


def path(p):
    return Q(p+1, p-1)


def candidates(free, tokens, first, last):
    """All possible least new primes, with their already-paid odd factors."""
    limit = (last+1)//2

    def groups(start, group, d):
        yield group, d
        for i in range(start, len(free)):
            new_d = d*free[i]
            if new_d <= limit:
                yield from groups(i+1, group+(free[i],), new_d)

    for group, d in groups(0, (), 1):
        for j in range(tokens+1):
            if d > limit:
                break
            power = d << max(1, (first//d).bit_length())
            while power <= last+1:
                p = power-1
                if p not in FORBIDDEN and prime(p):
                    yield p, group, j
                power *= 2
            d *= 3


def tail_ratio(first, free, tokens):
    """Upper product of unseen factors for a lower bound on their least prime."""
    # In this interval the designated smaller odd divisor of any new prime
    # must already be known. Another new prime would give q+1 >= 2*first.
    last = 2*first-2
    later = path(last+1)
    by_root = {p: later for p in free}
    # Unseen positive-three-cost smooth ends beyond last cost at least one
    # token apiece. Each can produce a chain of weight at most later.
    pool = [later**k for k in range(tokens+1)]
    pure = Q(1)
    for p, group, j in candidates(free, tokens, first, last):
        ceiling = path(p)
        if group:
            # Charging any one element of the group suffices for an upper bound.
            q = group[0]
            by_root[q] = max(by_root[q], ceiling)
        elif j:
            for k in range(tokens, j-1, -1):
                pool[k] = max(pool[k], pool[k-j]*ceiling)
        else:
            pure *= ceiling
    # Pure ends are 2^i-1. After last the sum of 2/2^i is 4/2^i0.
    start = 1 << (last+1).bit_length()
    pure *= Q(start, start-4)
    return pure*pool[tokens]*prod(by_root.values())


def search(bits, donor, trace=False):
    lower = UPPER*Q(2**bits, 2**bits+1)
    seeds = {19: (5, 11, 19),
             29: (5, 11, 23, 29, 31, 43, 47, 61),
             79: (5, 11, 23, 31, 43, 47, 61, 79, 127, 157)}
    chosen = set(seeds[donor])
    product = prod(p+1 for p in chosen)
    tokens = 8
    while product % 3 == 0:
        product //= 3
        tokens -= 1
    initial = prod(Q(p+1, p) for p in chosen)
    available = tuple(p for p in sorted(chosen) if product % p)
    visited = 0
    deepest = 0
    largest = 0

    def visit(first, ratio, free, budget, prefix):
        nonlocal visited, deepest, largest
        visited += 1
        deepest = max(deepest, len(prefix))
        if trace and visited % 100000 == 0:
            print("prefixes", visited, "depth", deepest, "current", prefix, flush=True)
        if ratio >= UPPER:
            return
        if ratio >= lower:
            raise ArithmeticError(("prefix in binary tolerance", prefix, str(ratio)))
        first = max(first, int(ratio/(UPPER-ratio))+1)
        if ratio*tail_ratio(first, free, budget) < lower:
            return
        # Use an analytic, monotone bound to discard all large least primes.
        # With k non-pure starts their chains cost at most path(m)^k,
        # while all pure starts together cost at most (m+1)/(m-3).
        def impossible(m):
            t = len(free)+budget
            return ratio*(m+1)**(t+1) < lower*(m-1)**t*(m-3)
        last = 2*first
        while not impossible(last):
            last *= 2
        largest = max(largest, last)
        for p, group, j in candidates(free, budget, first, last-1):
            if p in chosen or impossible(p):
                continue
            next_free = tuple(q for q in free if q not in group)+(p,)
            visit(p+1, ratio*Q(p+1, p), next_free, budget-j, prefix+(p,))

    visit(5, initial, available, tokens, ())
    print("donor", donor, "binary exponent >=", bits, "prefixes", visited,
          "max depth", deepest, "max least-prime cutoff", largest, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("donor", type=int, choices=(19, 29, 79))
    parser.add_argument("--bits", type=int, default=128)
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    search(args.bits, args.donor, args.trace)
