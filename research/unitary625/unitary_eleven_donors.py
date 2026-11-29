"""Rational upper bounds on paths in the exponent-eleven stripped balance."""

from functools import cache
from fractions import Fraction as Q

from flint import fmpz


FORBIDDEN = frozenset((2, 3, 7, 17, 67, 83, 331, 661))
LOWER = Q(6561, 4096)*Q(2**12, 2**12+1)


@cache
def prime(p):
    return bool(fmpz(p).is_prime())


def v3(n):
    e = 0
    while n % 3 == 0:
        n //= 3
        e += 1
    return e


def ceiling(p):
    return Q(p+1, p-1)


def bounds(absent=0, reserved=0):
    forbidden = FORBIDDEN | {absent}

    @cache
    def chain(p, depth, tokens):
        if not depth:
            return ceiling(p)
        # The analytic estimate also covers every untested multiplier.
        best = Q(1)
        for m in range(2, 1000, 2):
            q = m*p-1
            if ceiling(q) <= best:
                break
            if (q in forbidden or any(m % r == 0 for r in (5, 7, 17, p))
                    or not prime(q)):
                continue
            cost = v3(m)
            if cost <= tokens:
                best = max(best, chain(q, depth-1, tokens-cost))
        else:
            best = max(best, ceiling(1000*p-1))
        return Q(p+1, p)*best

    # Exponents i >= 32 contribute at most the inverse of one minus
    # sum_{j>=0,i>=32} 2/(2^i 3^j) = 6/2^32.
    far = 1/(1-Q(6, 2**32))
    best = [Q(1)]*9
    for j in range(9):
        for i in range(1, 32):
            p = 2**i * 3**j - 1
            if p == 5 or p in forbidden or not prime(p):
                continue
            before = best.copy()
            for b in range(j, 9):
                best[b] = max([before[b]] +
                              [before[b-j-l]*chain(p, 3, l) for l in range(b-j+1)])
    ordinary = [v*far for v in best]
    # In each case distinguish the path descending through 5. No other
    # distinguished path may then use 5 in one of its multipliers.
    cap_without_five = ordinary[8-reserved]
    cap_no_donor = Q(6, 5)*ordinary[7-reserved]
    def with_donor(q):
        cost = v3(q+1)
        return Q(6, 5)*max(ordinary[7-reserved-cost-l]*chain(q, 3, l)
                           for l in range(8-reserved-cost))
    return cap_without_five, cap_no_donor, with_donor


def results():
    no_five, no_donor, bound = bounds()
    assert no_five < LOWER and no_donor < LOWER
    # For q >= 127 the whole additional chain is at most 128/126.
    assert no_donor*ceiling(127) < LOWER
    possible = [q for q in range(5, 127) if (q+1) % 5 == 0 and prime(q)]
    survivors = [q for q in possible if bound(q) >= LOWER]
    assert survivors == [19, 29, 79]
    print("donors", survivors, "threshold", float(LOWER))
    for q in possible:
        print(q, float(bound(q)))
    forced = {q: {5, q} for q in survivors}
    for p in (11, 23, 31, 43, 47, 53, 61, 127, 157, 191, 257, 313):
        _, _, when_absent = bounds(p)
        for q in survivors:
            if when_absent(q) < LOWER:
                forced[q].add(p)
    for q in survivors:
        print("donor", q, "forces", sorted(forced[q]))
    _, _, with_reserved = bounds(reserved=1)
    high_cap = Q(11778,11777)*with_reserved(79)
    assert high_cap < Q(6561,4096)*Q(2**128,2**128+1)
    print("128 divides the binary exponent, donor 79", float(high_cap))
    return forced


if __name__ == "__main__":
    results()
