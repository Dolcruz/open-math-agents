"""Exact finite checks for simultaneous divisibility in a descending window."""

from bisect import bisect_left, bisect_right
from itertools import combinations
from math import comb, gcd, isqrt, prod


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def max_rows(n, width):
    """Exhaust all feasible subsets by exact division of the remaining budget."""
    budget = comb(2*n, n)
    rows = [x for x in range(n-width+1, n+1) if budget % x == 0]
    best = []

    def visit(j, remaining, chosen):
        nonlocal best
        if len(chosen) > len(best):
            best = list(chosen)
        for k in range(j, len(rows)):
            if len(chosen) + len(rows)-k <= len(best):
                break
            x = rows[k]
            if remaining % x == 0:
                visit(k+1, remaining//x, chosen+[x])

    visit(0, budget, [])
    assert budget % prod(best) == 0
    return best


def primes_up_to(y):
    sieve = bytearray([1])*(y+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(y)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((y-p*p)//p+1)
    return [p for p in range(2, y+1) if sieve[p]]


def balanced_count(x):
    primes = primes_up_to(2*isqrt(2*x)+4)
    count = 0
    for p in primes:
        if 3*p*p >= 4*x:
            break
        lo = max((3*p+1)//2, (x+p-1)//p)
        hi = min(2*p, (2*x-1)//p)
        if hi >= lo:
            count += bisect_right(primes, hi) - bisect_left(primes, lo)
    return count


def check():
    for n in range(10, 120):
        central = comb(2*n, n)
        for width in range(1, 10):
            rows = range(n-width+1, n+1)
            max_by_enumeration = max(k for k in range(width+1)
                if any(central % prod(s) == 0 for s in combinations(rows, k)))
            assert len(max_rows(n, width)) == max_by_enumeration
            w = prod(rows)
            assert valuation(w,2) + n.bit_count() == width+(n-width).bit_count()
            for power in (1,2,3):
                assert (power*valuation(w,2) <= valuation(central,2)) == (
                    power*(width+(n-width).bit_count()) <= (power+1)*n.bit_count())

    for p,q in combinations(primes_up_to(80),2):
        if p < 5:
            continue
        m = p*q
        for i in (0, 1, (p-1)//2):
            n = m+i
            # Kummer's test by the exact factorial valuation formula.
            def supplied(r):
                j, count = r, 0
                while j <= 2*n:
                    count += 2*(n%j) >= j
                    j *= r
                return count
            assert (supplied(p)>0 and supplied(q)>0) == (3*p <= 2*q and q <= 2*p)
    for n,h in ((100,18),(2026,40),(4095,80)):
        best = max_rows(n,h)
        print(f"n={n}, H={h}: maximum {len(best)}, one attaining set {best}")
    for x in (10**6, 10**8, 10**10):
        print(f"balanced semiprimes in [{x}, {2*x}): {balanced_count(x)}")


if __name__ == "__main__":
    check()
