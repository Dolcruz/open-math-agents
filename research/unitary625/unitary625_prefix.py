"""Exact path bounds for the 5^4 balance at binary exponents 2 modulo 4."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod
from sympy import isprime


TARGET = Fraction(625, 313)


def abundance(p):
    return Fraction(p + 1, p)


def path(p):
    return Fraction(p + 1, p - 1)


def state_data(known, seed):
    used = set(seed) - {5}
    used.add(313)
    fives = sum(p == 5 for p in seed)
    for p in known:
        q = p + 1
        while q % 2 == 0:
            q //= 2
        while q % 5 == 0:
            fives += 1
            q //= 5
        for c in known:
            if q % c == 0:
                assert c not in used, (c, p, known)
                used.add(c)
                q //= c
        assert q == 1
    assert fives <= 4
    return sorted(set(known) - used), 4 - fives


def subsets(items):
    return (s for size in range(len(items) + 1) for s in combinations(items, size))


def possible_values(odd_part, minimum, ceiling):
    v = 2 * odd_part
    while v - 1 < minimum:
        v *= 2
    while v - 1 < ceiling:
        yield v - 1
        v *= 2


def upper_tail(first_exponent):
    d = 2 ** (first_exponent - 2)
    return Fraction(d, d - 1)


def search(known=(79, 157, 313), minimum=3, seed=(5,), progress=None):
    """Prove boundedness uniformly over all completions of one prefix."""
    counts = {'visited': 0, 'closed': 0, 'max_bound': 0, 'max_depth': 0}
    witness = {}

    def visit(X, N, R, depth):
        counts['visited'] += 1
        counts['max_depth'] = max(counts['max_depth'], depth)
        if R >= TARGET:
            return
        if progress and counts['visited'] % progress == 0:
            print(counts, X, N, flush=True)
        # R(1+1/p)<TARGET for every additional prime.
        gap = R / (TARGET - R)
        N = max(N, gap.numerator // gap.denominator + 1)
        opens, ledger = state_data(X, seed)
        closed = set(X) - set(opens)
        # Find a finite mathematical cutoff at which even the crude bound suffices.
        B = max(8, 2 * N)
        while R * path(B) ** (len(opens) + ledger) * Fraction(B + 1, B - 3) >= TARGET:
            B *= 2

        def legal(v):
            return v != 5 and v not in X and isprime(v) and R * abundance(v) < TARGET

        @cache
        def chain(v):
            # A parent is an even multiple of v minus one. At and above B the
            # unrestricted path bound covers its entire remaining chain.
            if v >= B:
                return path(v)
            child_bound = path(max(B, 2 * v - 1))
            parent = 2 * v - 1
            while parent < B:
                if path(parent) <= child_bound:
                    break
                if (legal(parent) and all((parent + 1) % c for c in closed)
                        and (parent + 1) % (5 ** (ledger + 1))):
                    child_bound = max(child_bound, chain(parent))
                parent += 2 * v
            return abundance(v) * child_bound

        # Each terminal contributes a disjoint subset of the open primes
        # and a number of copies of 5, or it is a Mersenne prime.
        candidates = set()
        weights = {}
        pure = Fraction(1)
        top = B.bit_length()
        if 2**top - 1 < B:
            top += 1
        pure *= upper_tail(top)
        for j in range(ledger + 1):
            for group in subsets(range(len(opens))):
                d = 5**j * prod(opens[i] for i in group)
                mask = sum(1 << i for i in group)
                upper = path(B)
                for v in possible_values(d, N, B):
                    if v < 3 or not legal(v):
                        continue
                    candidates.add(v)
                    if d == 1:
                        pure *= chain(v)
                    else:
                        upper = max(upper, chain(v))
                if d != 1:
                    weights[mask, j] = upper

        @cache
        def allocate(mask, j):
            if mask:
                bit = mask & -mask
                best = allocate(mask ^ bit, j)
                sub = mask
                while sub:
                    if sub & bit:
                        for e in range(j + 1):
                            best = max(best, weights[sub, e] * allocate(mask ^ sub, j - e))
                    sub = (sub - 1) & mask
                return best
            return max([Fraction(1)] + [weights[0, e] * allocate(0, j - e) for e in range(1, j + 1)])

        U = R * pure * allocate((1 << len(opens)) - 1, ledger)
        if U < TARGET:
            ratio = U / (TARGET - U)
            exp_bound = (ratio.numerator // ratio.denominator).bit_length() - 1
            if exp_bound > counts['max_bound']:
                counts['max_bound'] = exp_bound
                witness['X'], witness['U'] = X, U
            counts['closed'] += 1
            return
        # If the least missing prime is >= B, the crude cutoff already closes
        # that case. Each smaller possibility was enumerated with all its
        # odd factors in X and with its full ledger charge.
        U0 = R * path(B) ** (len(opens) + ledger) * Fraction(B + 1, B - 3)
        ratio = U0 / (TARGET - U0)
        counts['max_bound'] = max(counts['max_bound'], (ratio.numerator // ratio.denominator).bit_length() - 1)
        counts['closed'] += 1
        for p in sorted(candidates):
            visit(tuple(sorted((*X, p))), p + 1, R * abundance(p), depth + 1)

    visit(tuple(sorted(known)), minimum, prod(abundance(p) for p in known), 0)
    return counts, witness
