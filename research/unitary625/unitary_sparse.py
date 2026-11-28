"""Least-prime descent for an arbitrary repeated odd part of small reciprocal mass."""

from functools import cache
from itertools import combinations
from math import gcd, prod
from sympy import factorint, isprime
from unitary625_small import checked_factors


def check(bits=39):
    # Assume sum 1/z <= 2^-bits and m >= bits. A repeated prime cannot occur
    # in an even successor p+1 < 2^(bits+1). Its remaining global contribution is
    # bounded together with its paths by 1/((1+h)(1-3h)).
    D = 1 << bits
    stats = dict(visited=0, max_primes=0, max_cutoff=0, closest_bits=0)

    @cache
    def possible_prime(p):
        if isprime(p):
            return True
        return not any(1 < d < p and p % d == 0 for d in factorint(p))

    def visit(X, N, num, den, free):
        stats['visited'] += 1
        stats['max_primes'] = max(stats['max_primes'], len(X))
        if num >= 2*den:
            return
        # Required simple abundance after the repeated-prime paths are covered:
        # 2 * D/(D+1) * (1+1/D)(1-3/D) = 2 * (D-3)/D.
        target = 2*(D-3)*den
        actual = D*num
        if target <= actual:
            raise ArithmeticError(('prefix meets tolerance', X, num, den, stats))
        gap = 2*den-num
        J = max(N, num//gap + 1)
        t = len(free)

        def small(n):
            return n >= 5 and actual*(n+1)**(t+1) < target*(n-1)**t*(n-3)

        if small(J):
            return
        B = max(J, 5, (2*t+4)*target//(target-actual)+1)
        while not small(B):
            B *= 2
        if B >= 2*D:
            raise ArithmeticError(('cutoff reaches a possible repeated prime', X, B, stats))
        stats['max_cutoff'] = max(stats['max_cutoff'], B)
        stats['closest_bits'] = max(stats['closest_bits'], (2*den//gap).bit_length())
        for k in range(t+1):
            for group in combinations(free,k):
                factor = prod(group)
                v = factor << max(1, (J//factor).bit_length())
                while v <= B:
                    p = v-1
                    if p >= J and possible_prime(p):
                        if small(p):
                            break
                        a, b = num*(p+1), den*p
                        common = gcd(a,b)
                        visit((*X,p), p+1, a//common, b//common,
                              tuple(c for c in free if c not in group) + (p,))
                    v *= 2

    visit((), 3, 1, 1, ())
    return stats


def check_small(bits=39):
    """A repeated source below 2^bits forces a repeated prime below 2^bits."""
    survivors = {}
    for m in range(1, bits):
        seen = set()
        pending = [2**m+1]
        collides = False
        while pending and not collides:
            for p, exponent in checked_factors(pending.pop()).items():
                if p == 2:
                    continue
                assert p < 2**bits
                if exponent > 1 or p in seen:
                    collides = True
                    break
                seen.add(p)
                pending.append(p+1)
        if not collides:
            n = 2**m * prod(seen)
            assert (2**m+1)*prod(p+1 for p in seen) == 2*n
            survivors[m] = n
    return survivors


if __name__ == '__main__':
    print(check())
    print(check_small())
