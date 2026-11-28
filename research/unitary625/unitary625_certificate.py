"""Check the 5^4 exponent bound by least-prime descent and a uniform tail estimate."""

from functools import reduce
from itertools import combinations
from math import gcd
from sympy import isprime


def check(X=(79, 157, 313), start=3, seed=(5,), exponent=128):
    visits = splits = cutoff_max = deepest = 0

    def visit(X, N, numer, denom, opens, budget):
        nonlocal visits, splits, cutoff_max, deepest
        visits += 1
        deepest = max(deepest, len(X))
        # numer / denom is the known abundance divided by 625/313.
        gap = denom - numer
        if gap <= 0:
            return
        N = max(5, N, numer // gap + 1) if 3 in X or N > 3 else max(N, numer // gap + 1)
        t = len(opens) + budget

        def tail_small(n):
            return (n >= 5 and ((1 << exponent) + 1) * numer * (n + 1)**(t + 1)
                    < (1 << exponent) * denom * (n - 1)**t * (n - 3))

        if tail_small(N):
            return
        # This guards against a prefix already approximating the target within
        # the requested exponent window. The caller can use a larger exponent.
        if ((1 << exponent) + 1) * numer >= (1 << exponent) * denom:
            raise ArithmeticError(('unresolved prefix', X, N))
        B = max(N, 5)
        while not tail_small(B):
            B *= 2
        cutoff_max = max(cutoff_max, B)
        candidates = []
        for size in range(len(opens) + 1):
            for group in combinations(opens, size):
                d = reduce(int.__mul__, group, 1)
                if 2 * d > B:
                    continue
                for j in range(budget + 1):
                    if 2 * d > B:
                        break
                    v = 2 * d
                    v <<= max(0, (N // v).bit_length())
                    while v - 1 < B:
                        p = v - 1
                        if p >= N and p != 5 and p not in X and isprime(p):
                            candidates.append((p, group, j))
                        v *= 2
                    d *= 5
        for p, group, j in sorted(candidates):
            if tail_small(p):
                break
            splits += 1
            a, b = numer * (p + 1), denom * p
            g = gcd(a, b)
            visit(X + (p,), p + 1, a // g, b // g,
                  tuple(c for c in opens if c not in group) + (p,), budget - j)

    from unitary625_prefix import state_data
    opens, budget = state_data(X, seed)
    num = reduce(int.__mul__, (p + 1 for p in X), 313)
    den = reduce(int.__mul__, X, 625)
    g = gcd(num, den)
    visit(X, start, num // g, den // g, tuple(opens), budget)
    return dict(visited=visits, splits=splits, largest_cutoff=cutoff_max, max_primes=deepest)
