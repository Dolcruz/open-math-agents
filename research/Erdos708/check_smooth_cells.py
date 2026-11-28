"""Construct exact interval covers for the two smooth-part arguments."""

from collections import defaultdict
from decimal import Decimal, localcontext
from itertools import combinations
from math import gcd, isqrt, lcm, prod


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p*p
            sieve[start::p] = bytes(len(sieve[start::p]))
    return [p for p in range(2, limit + 1) if sieve[p]]


def mersenne(exponent):
    assert exponent in primes_through(exponent)
    value = 2**exponent - 1
    state = 4
    for _ in range(exponent - 2):
        state = (state*state - 2) % value
    assert state == 0
    return value


def make_grid(length):
    value = Decimal(1)
    log_length = Decimal(length).ln()
    grid = []
    while value < log_length:
        grid.append(value)
        value *= Decimal(101)/100
    grid.append(value)
    return grid


def rows(factors, length, grid):
    a = prod(p**e for p, e in factors.items())
    if grid:
        radical = 1
        last = None
        for p in sorted(factors):
            radical *= p
            if radical**10 >= p**51:
                last = p
        assert last is not None
        idx = next(j for j, log_z in enumerate(grid) if log_z >= Decimal(last).ln())
        z = int(grid[idx].exp())
    else:
        idx = 0
        z = int(Decimal(length).ln().sqrt().exp())
    smooth = sorted((p for p in factors if p <= z), reverse=True)
    rough = [p**factors[p] for p in factors if p > z]
    if grid:
        cores = [prod(p**factors[p] for p in smooth[i::2]) for i in (0, 1)]
        assert len(factors) >= 8*Decimal(length).ln().ln()
    elif a*a <= length:
        return [(idx, z, prod(p**factors[p] for p in smooth), prod(rough))]
    else:
        smooth_part = prod(p**factors[p] for p in smooth)
        assert Decimal(smooth_part).ln() * Decimal(length).ln().ln() >= 2*Decimal(length).ln()
        c = 1
        for p in smooth:
            for _ in range(factors[p]):
                if (c*p)**2 > smooth_part:
                    break
                c *= p
        cores = [c, smooth_part//c]
    labels = [1, 1]
    for atom in sorted(rough, reverse=True):
        lighter = min((0, 1), key=lambda j: cores[j]*labels[j])
        labels[lighter] *= atom
    assert prod(cores)*prod(labels) == a
    for core, d in zip(cores, labels):
        for atom in rough:
            if d % atom == 0:
                assert (core*d)**2 <= length*atom
    return [(idx, z, c, d) for c, d in zip(cores, labels)]


def verify(families, shift, use_grid):
    values = [prod(p**e for p,e in factors.items()) for factors in families]
    assert len(set(values)) == len(values)
    length = max(values)
    grid = make_grid(length) if use_grid else []
    groups = defaultdict(list)
    for factors in families:
        for j, z, c, d in rows(factors, length, grid):
            groups[j, z, c].append(d)
    blocks = max(1, len(grid))
    selected = set()
    shared = padded = 0
    for (j, z, c), labels in groups.items():
        low = shift + length*j//blocks
        high = shift + length*(j+1)//blocks
        small_primes = prod(primes_through(z))
        used = {}
        for d in sorted((v for v in labels if v > 1), reverse=True):
            for b, paid in used.items():
                if b % (c*d) == 0 and gcd(b//(c*d), d) == 1 and gcd(paid, d) == 1:
                    used[b] *= d
                    shared += 1
                    break
            else:
                step = c*d
                for h in range(low//step+1, high//step+1):
                    b = h*step
                    if b not in used and gcd(h, small_primes*d) == 1:
                        used[b] = d
                        break
                else:
                    raise AssertionError("No eligible rough representative")
        for h in range(low//c+1, high//c+1):
            if len(used) == len(labels):
                break
            if gcd(h, small_primes) == 1 and c*h not in used:
                used[c*h] = 1
                padded += 1
        assert len(used) == len(labels)
        assert all(b % (c*paid) == 0 and gcd(b//c, small_primes) == 1 for b, paid in used.items())
        assert not selected.intersection(used)
        selected.update(used)
    assert len(selected) <= 2*len(values)
    assert all(shift < b <= shift+length for b in selected)
    assert prod(selected) % prod(values) == 0
    print("many" if grid else "large smooth", "input count", len(values),
          "M bits", length.bit_length(), "cells", len(groups), "shared", shared,
          "padded", padded, "selected", len(selected))
    return shared


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 85
        rough_primes = (127, 131, 137, 139)
        moderate = [{2: 8, 3: 5, 5: 3, q: 1} for q in rough_primes]
        moderate += [{2: 9, 3: 4, 5: 3, q: 1} for q in rough_primes[:3]]
        moderate += [{2: 1, 3: 1, 11: 1}, {5: 2, 7: 1}, {2: 3, 29: 1}]
        for shift in (0, 10**12 + 177):
            verify(moderate, shift, False)
        length = max(prod(p**e for p,e in f.items()) for f in moderate)
        first = next(c for _,_,c,d in rows(moderate[0], length, []) if d > 1)
        assert verify(moderate, first*prod(rough_primes)-1, False) > 0
        smooth_primes = primes_through(409)
        large = [mersenne(e) for e in (521, 607, 1279)]
        families = []
        for j in (0, 3, 7):
            core = {p: 1+(p % 17 == 0) for p in smooth_primes[j:j+70]}
            for pair in combinations(large, 2):
                families.append({**core, pair[0]: 1, pair[1]: 1})
            families.append({**core, large[0]: 1, large[1]: 1, large[2]: 1})
        shared_center = lcm(*(prod(p**e for p,e in f.items()) for f in families))
        for shift in (0, shared_center*79):
            verify(families, shift, True)
