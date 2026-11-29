"""Certificates for a single repeated odd prime of exponent two, three or four."""
from collections import deque
from itertools import combinations
from math import prod

from unitary625_small import checked_factors
from unitary_single_paths import possible_prime
from unitary_single_seeds import forced


def fixed_exponent(p, e, a):
    core = p**e
    pending = deque([core+1, 2**a+1])
    ordinary = set()
    supplied = 0
    while pending:
        for q, multiplicity in checked_factors(pending.popleft()).items():
            if q == 2:
                continue
            if q == p:
                supplied += multiplicity
                if supplied > e:
                    return None
            elif multiplicity > 1 or q in ordinary:
                return None
            else:
                ordinary.add(q)
                pending.append(q+1)
    n = 2**a * core * prod(ordinary)
    sigma = (2**a + 1) * (core+1) * prod(q+1 for q in ordinary)
    return n if supplied == e and sigma == 2*n else None


def large_exponents(p, e, mandatory):
    """Exclude every binary exponent at least 128 by an exact finite tree."""
    binary = 2**128
    core = p**e
    budget = e - sum(checked_factors(q+1).get(p, 0) for q in mandatory)
    numer = (core+1) * prod(q+1 for q in mandatory)
    denom = 2*core * prod(mandatory)
    nodes = 0

    def visit(first, free, remaining, num, den):
        nonlocal nodes
        nodes += 1
        if num >= den:
            return
        upper_num, target = (binary+1)*num, binary*den
        assert upper_num < target, ('unresolved prefix', p, free)
        first = max(first, num//(den-num) + 1)
        count = len(free) + remaining

        def too_small(q):
            return (q >= 5 and upper_num*(q+1)**(count+1)
                    < target*(q-1)**count*(q-3))

        if too_small(first):
            return
        cut = max(5, first, (2*count+4)*target//(target-upper_num) + 1)
        assert too_small(cut)
        for size in range(len(free)+1):
            for subset in combinations(free, size):
                divisor = prod(subset)
                for used in range(remaining+1):
                    if 2*divisor > cut:
                        break
                    power = divisor << max(1, (first//divisor).bit_length())
                    while power-1 < cut:
                        q = power-1
                        if too_small(q):
                            break
                        if q != p and q not in mandatory and possible_prime(q):
                            available = tuple(v for v in free if v not in subset) + (q,)
                            visit(q+1, available, remaining-used, num*(q+1), den*q)
                        power *= 2
                    divisor *= p

    if budget >= 0:
        visit(3, (), budget, numer, denom)
    return nodes


if __name__ == '__main__':
    for e in (2, 3, 4):
        survivors = []
        for p in range(3, 2100, 2):
            if checked_factors(p) != {p: 1}:
                continue
            seed = forced(p, [(p**e+1, True)])
            if seed is not None:
                survivors.append((p, set(seed[0])))
        print('Exponent', e, 'surviving bases', [p for p,_ in survivors], flush=True)
        for p, mandatory in survivors:
            cases = [(a,n) for a in range(1,128) if (n:=fixed_exponent(p,e,a)) is not None]
            expected = {(3,2): [(1,90)], (5,4): [(18,146361946186458562560000)]}
            assert cases == expected.get((p,e), [])
            if (p,e) == (5,4):
                print(p, 'large exponents covered by Unitary625Even.md', cases, flush=True)
                continue
            nodes = large_exponents(p, e, mandatory)
            print(p, nodes, cases, flush=True)
