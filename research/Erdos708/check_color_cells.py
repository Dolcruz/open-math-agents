"""Exact finite checks for paired prime colors and short quotient intervals."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm, prod


def colors(pairs, mask):
    return [{pair[bit ^ color] for pair, bit in zip(pairs, mask)} for color in (0, 1)]


def cover(inputs, shift, classes):
    values = [prod(p**e for p, e in factors.items()) for factors in inputs]
    assert len(set(values)) == len(values)
    length = max(values)
    groups = defaultdict(list)
    for factors in inputs:
        cores = [prod(p**e for p, e in factors.items() if p in group) for group in classes]
        rough = sorted((p**e for p, e in factors.items() if all(p not in c for c in classes)),
                       reverse=True)
        labels = [1, 1]
        for power in rough:
            j = min(range(2), key=lambda i: cores[i]*labels[i])
            labels[j] *= power
        assert prod(cores)*prod(labels) == prod(p**e for p, e in factors.items())
        for j in range(2):
            groups[j, cores[j]].append(labels[j])
    selected = set()
    mixed = 0
    for (j, c), labels in groups.items():
        low, high = shift+length*j//2, shift+length*(j+1)//2
        small = prod(classes[j])
        used = {}
        for d in sorted((x for x in labels if x > 1), reverse=True):
            for h in range(low//(c*d)+1, high//(c*d)+1):
                b = c*d*h
                if gcd(h, small*d) == 1 and gcd(used.get(b, 1), d) == 1:
                    used[b] = used.get(b, 1)*d
                    break
            else:
                raise AssertionError("No representative for a rough label")
        for h in range(low//c+1, high//c+1):
            if len(used) == len(labels):
                break
            if gcd(h, small) == 1:
                used.setdefault(c*h, 1)
        assert len(used) == len(labels)
        for b, d in used.items():
            assert b % (c*d) == 0 and gcd(b//c, small) == 1
            mixed += gcd(b//c, prod(classes[1-j])) > 1
        assert selected.isdisjoint(used)
        selected.update(used)
    assert len(selected) == 2*len(inputs)
    assert all(shift < b <= shift+length for b in selected)
    assert prod(selected) % prod(values) == 0
    return mixed


def short_endpoints():
    # Both lists have a common rough prime and a full-interval overlap length
    # strictly between one and two after division by their least common multiple.
    primes = [17, 19, 23, 29, 31, 37, 41, 43]
    red = 2*5*11
    cases = hits = 0
    for p, q, r in combinations(primes, 3):
        d, f = p*q, p*r
        length = p*r*r
        common = lcm(d, f)
        if length >= 2*common:
            continue
        assert d*d <= length*p and f*f <= length*p
        assert Fraction(1) <= Fraction(length, common) < 2
        for shift in (0, common-1, common*red+27):
            def hosts(label):
                return {h*label for h in range(shift//label+1, (shift+length)//label+1)
                        if gcd(h, red*label) == 1}
            both = hosts(d) & hosts(f)
            exact = {common*h for h in range(shift//common+1, (shift+length)//common+1)
                     if gcd(h, red*common) == 1}
            assert both == exact and len(both) <= 2
            hits += bool(both)
            cases += 1
    assert hits > 0
    return cases, hits


if __name__ == "__main__":
    # The marked primes need not form a prefix; pair within each type.
    marked = [2, 7, 11, 19]
    other = [3, 5, 13, 17]
    pairs = list(zip(marked[::2], marked[1::2])) + list(zip(other[::2], other[1::2]))
    small = sorted(marked+other)
    inputs = [{2: 3, 5: 2, 11: 1, 23: 1, p: 1} for p in (29, 31, 37, 41)]
    inputs += [{3: 2, 7: 1, 13: 1, 23: 1, p: 1} for p in (29, 31, 37)]
    inputs += [{2: 2, 3: 1, 7: 2, 43: 2}, {5: 1, 11: 1, 47: 2}]
    ncover = mixed = prefixes = 0
    for mask in product((0, 1), repeat=len(pairs)):
        classes = colors(pairs, mask)
        for j in (0, 1):
            for kind in (marked, other):
                for w in small:
                    signed = sum((1 if p in classes[j] else -1)*Fraction(1, p)
                                 for p in kind if p <= w)
                    assert abs(signed) <= Fraction(1, kind[0])
                    prefixes += 1
        for shift in (0, 1234567, 2**40+1):
            mixed += cover(inputs, shift, classes)
            ncover += 1
    assert mixed
    cases, hits = short_endpoints()
    print(f"{ncover} covers; {mixed} hosts contain an opposite-color prime; "
          f"{prefixes} exact harmonic prefix checks; {cases} short intersections, {hits} nonempty.")
