"""Construct distinct interval factors and verify the final product by division."""

from collections import Counter
from itertools import combinations
from math import prod, lcm

from adaptive_matching import matching
from check_generator_cuts import prime_factors


def representatives(prescribed, shift, length):
    labels = [[] for _ in range(length + 1)]
    residues = [0] * (length + 1)
    for a, d in prescribed.items():
        labels[a] = [d]
        residues[d] = shift % d
    ok, pairs = matching(length, labels, residues, min_support=1, return_pairs=True)
    assert ok, pairs
    hosts = {shift + i for _, i in pairs}
    assert len(hosts) == len(prescribed)
    assert all((shift + i) % prescribed[a] == 0 for a, i in pairs)
    return hosts


def repair(inputs, hosts, shift, length):
    demand = Counter()
    for a in inputs:
        for p in prime_factors(a):
            power = p
            while a % power == 0:
                demand[p, power] += 1
                power *= p
    for (p, power), count in sorted(demand.items(), reverse=True):
        deficit = count - sum(b % power == 0 for b in hosts)
        if deficit > 0:
            first = (shift//power + 1)*power
            for b in range(first, shift+length+1, power):
                if b not in hosts:
                    hosts.add(b)
                    deficit -= 1
                    if deficit == 0:
                        break
            assert deficit == 0


def verify(inputs, hosts, shift, length):
    assert all(shift < b <= shift+length for b in hosts)
    assert len(hosts) <= 2*len(inputs)
    assert prod(hosts) % prod(inputs) == 0
    print("inputs", len(inputs), "M", length, "shift", shift, "selected", len(hosts))


if __name__ == "__main__":
    cofactors = (6, 10, 14, 15, 21, 22, 26, 33, 34, 35)
    primes = [q for q in range(37, 140) if list(prime_factors(q)) == [q]]
    prescribed = {d*q: d for d in cofactors for q in primes}
    inputs = set(prescribed) | {2**8, 3**6, 5*17, 19**2, 7**3}
    length = max(inputs)
    assert max(Counter(prescribed.values()).values()) == len(primes) > 10
    assert max(cofactors)*len(inputs) > length
    for shift in (0, 477, 10**9+91, lcm(*cofactors, *primes) - length//2):
        selected = representatives(prescribed, shift, length)
        repair(inputs, selected, shift, length)
        verify(inputs, selected, shift, length)
    common = 2**3*3*5
    for quotients in (range(1, 32), range(3, 96, 3)):
        prescribed = {common*d: d for d in quotients}
        length = max(prescribed)
        shift = 10**9 + 51
        multiples = range((shift//common+1)*common, shift+length+1, common)
        if len(multiples) <= 2*len(prescribed):
            selected = set(multiples)
        else:
            selected = representatives(prescribed, shift, length)
            extra = [b for b in multiples if b not in selected][:len(prescribed)]
            assert len(extra) == len(prescribed)
            selected.update(extra)
        verify(set(prescribed), selected, shift, length)

    powers = (8, 9, 25, 7, 11, 13, 17, 19, 23, 29, 31)
    triples = {prod(row): sorted(row, reverse=True) for row in combinations(powers, 3)}
    mixed = dict(triples)
    for a, row in sorted(triples.items())[:45]:
        if a % 2:
            mixed[2*a] = row
    for family in (triples, mixed):
        length = max(family)
        labels = [[] for _ in range(length+1)]
        for a, row in family.items():
            labels[a] = [a//u for u in row]
        projections = [{labels[a][i] for a in family} for i in range(3)]
        assert len(family)**2 <= prod(map(len, projections))
        for shift in (5123, lcm(*powers)*303 - length//2):
            residues = [0] + [shift % d for d in range(1, length+1)]
            ok, pairs = matching(length, labels, residues, min_support=3, return_pairs=True)
            assert ok, pairs
            selected = {shift+i for _, i in pairs}
            assert all(any((shift+i) % d == 0 for d in labels[a]) for a, i in pairs)
            repair(set(family), selected, shift, length)
            verify(set(family), selected, shift, length)
