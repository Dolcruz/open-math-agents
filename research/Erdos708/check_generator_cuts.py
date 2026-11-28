"""Finite examples for sparse divisor cuts, packing, and exceptional-prime cells."""

from collections import Counter
from itertools import combinations
from math import comb, gcd, lcm, prod


def prefix_gcd(generators, length):
    values = [0] * (length + 1)
    for g in generators:
        for a in range(g, length + 1, g):
            values[a] = gcd(values[a], g)
    return values


def prime_factors(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def remove_power(n, p):
    while n % p == 0:
        n //= p
    return n


def exceptional_part(n, primes):
    residual = n
    for p in primes:
        residual = remove_power(residual, p)
    return n // residual


def check_compression(shift, length, prefix, occupied):
    k = 7
    verified = 0
    for q in (5, 11, 17, 31):
        counts = Counter((shift+i) % q for i in occupied)
        r = min(range(q), key=counts.__getitem__)
        cell = {(shift+i-r)//q for i in occupied if (shift+i) % q == r}
        assert q * len(cell) <= len(occupied)
        steps = set()
        for d in range(1, length//(k*q) + 1):
            if not prefix[d] or d % q == 0:
                continue
            first = shift//d + 1
            multiplier = first + ((r * pow(d, -1, q) - first) % q)
            start = (multiplier*d - r)//q
            assert all(start+j*d in cell for j in range(k))
            steps.add(d)
        assert len(steps)**4 <= len(cell)**7
        verified += len(steps)
    return verified


def check(name, generators, exceptional, length, divisor_max):
    assert all(g > 1 and all(g % h for h in generators if h != g)
               for g in generators)
    uses = Counter(p for g in generators for p in prime_factors(g))
    assert max(v for p, v in uses.items() if p not in exceptional) == 2
    prefix = prefix_gcd(generators, length)
    interior = {a for a in range(2, length + 1) if prefix[a] == 1}
    for a in range(2, length + 1):
        assert (a in interior) == all(prefix[remove_power(a, p)] != 0
                                       for p in prime_factors(a))
    parts = {g: exceptional_part(g, exceptional) for g in generators}
    profiles = {exceptional_part(a, exceptional) for a in range(1, length + 1)}
    for t in profiles:
        residuals = {g // parts[g] for g in generators if t % parts[g] == 0}
        local = prefix_gcd(residuals, length // t)
        for u in range(1, len(local)):
            if gcd(u, prod(exceptional)) == 1:
                assert bool(prefix[t*u]) == bool(local[u])
                if t*u in interior:
                    assert local[u] == 1
    for shift in (0, 4321, 10**9 + 123, lcm(*generators) - length // 2):
        occupied = {i for g in generators for i in range((-shift-1) % g + 1, length + 1, g)}
        hosts = len(occupied)
        by_cell = Counter(exceptional_part(shift+i, exceptional) for i in occupied)
        for t, count in by_cell.items():
            residuals = {g // parts[g] for g in generators if t % parts[g] == 0}
            lower, upper = shift // t, (shift+length) // t
            actual = {v for d in residuals for v in range((lower//d+1)*d, upper+1, d)
                      if gcd(v, prod(exceptional)) == 1}
            assert len(actual) == count
        total = [0]
        for value in prefix[1:]:
            total.append(total[-1] + bool(value))
        for p in range(2, length + 1):
            assert total[length//p] * comb(p, 2) <= divisor_max * comb(hosts, 2)
        progressions = check_compression(shift, length, prefix, occupied)
        print(name, "shift", shift, "hosts", hosts, "interior", len(interior),
              "occupied profiles", len(by_cell), "progressions", progressions)
    print(name, "prime multiplicities above two", {p:v for p,v in uses.items() if v > 2})


if __name__ == "__main__":
    length = 100_000
    counts = [0] * length
    for d in range(1, length):
        for i in range(d, length, d):
            counts[i] += 1
    divisor_max = max(counts)
    triangles = {(a*b) for triple in ((17, 19, 23), (29, 31, 37), (41, 43, 47))
                 for a, b in combinations(triple, 2)}
    bounded = triangles | {30, 154, 273, 715, 317, 331, 337}
    assert all(gcd(a, b) > 1 for a, b in combinations((17*19, 17*23, 19*23), 2))
    assert lcm(17*19, 17*23, 19*23) <= length
    check("bounded", bounded, (), length, divisor_max)
    exceptional_family = set()
    for i, (q, r) in enumerate(((17, 19), (23, 29), (31, 37), (41, 43),
                                (47, 53), (59, 61), (67, 71), (73, 79))):
        exceptional_family.update({2**(1+i%4)*q, q*r, 2**(1+(i+1)%4)*r})
    check("exceptional", exceptional_family, (2,), length, divisor_max)
    mixed = exceptional_family | {2**5 * 3**2}
    for i, (q, r) in enumerate(((83, 89), (97, 101), (103, 107), (109, 113))):
        mixed.update({3**(1+i%3)*q, q*r, 3**(1+(i+1)%3)*r})
    check("two exceptional primes", mixed, (2, 3), length, divisor_max)
