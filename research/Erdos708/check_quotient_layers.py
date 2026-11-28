"""Construct scaled quotient rows and check the resulting product divisibility."""

from collections import Counter, defaultdict
from math import prod
from random import Random


def cover(assignments, shift):
    length = max(assignments)
    rows = defaultdict(Counter)
    deleted = Counter()
    for a, (c, k, p, e) in assignments.items():
        assert a == c*k*p**e
        rows[c][k] += 1
        if e:
            deleted[p] += 1
    cursor = shift
    selected = set()
    for c, mult in rows.items():
        for j in range(1, max(mult.values())+1):
            kmax = max(k for k in mult if mult[k] >= j)
            end = cursor+c*kmax
            assert end <= shift+length
            selected.update(range(c*(cursor//c+1), end+1, c))
            cursor = end
    initial = len(selected)
    repair_and_check(assignments, selected, deleted, shift)
    return initial, len(selected)


def repair_and_check(assignments, selected, deleted, shift):
    length = max(assignments)
    initial = len(selected)
    for p, allowance in deleted.items():
        powers = []
        q = p
        while q <= length:
            powers.append(q)
            q *= p
        current = {q:sum(b % q == 0 for b in selected) for q in powers}
        before = len(selected)
        for q in reversed(powers):
            demand = sum(a % q == 0 for a in assignments)
            if demand <= current[q]:
                continue
            for b in range(q*(shift//q+1), shift+length+1, q):
                if b in selected:
                    continue
                selected.add(b)
                for h in powers:
                    if b % h:
                        break
                    current[h] += 1
                if current[q] >= demand:
                    break
            assert current[q] >= demand
        assert len(selected)-before <= allowance
    assert all(shift < b <= shift+length for b in selected)
    assert len(selected) <= initial+sum(deleted.values())
    assert prod(selected) % prod(assignments) == 0


if __name__ == "__main__":
    rng = Random(708)
    checks = 0
    for _ in range(50):
        arows = {}
        for c in (6, 15, 35):
            for k in range(1, 9):
                for p in (11, 13, 17):
                    if rng.randrange(3):
                        e = rng.randrange(1, 4)
                        arows[c*k*p**e] = (c, k, p, e)
        for shift in (0, rng.randrange(10**10)):
            cover(arows, shift)
            checks += 1
    nrow = 3000
    arows = {c*k*p:(c,k,p,1) for c,p in ((17*19,11), (23*29,13))
             for k in range(1, nrow+1)}
    size, length = len(arows), max(arows)
    assert length < size**2
    excess = sum(sum(a % p == 0 for a in arows)-size//p for p in (17,19,23,29))
    assert excess > size
    for shift in (0, 12345678901):
        initial, final = cover(arows, shift)
        print(f"n={size}, M={length}, initial={initial}, selected={final}, "
              f"four-prime excess={excess}, shift={shift}")
        checks += 1
    # A unicyclic component with a high-degree vertex, and a separate tree.
    edges = [(37,43),(43,41),(41,37),(37,47),(37,53),(37,59),(37,61),
             (61,71),(71,67),(79,73),(73,83),(73,89)]
    for cap in (18000, 30000, 45000):
        forest = {p*q*k:(p,k,q,1) for p,q in edges for k in range(1,cap//(p*q)+1)}
        count = sum(cap//(p*q) for p,q in edges)
        assert len(forest) == count and min(min(edge) for edge in edges)**3 > cap
        assert sum(p*(cap//(p*q)) for p,q in edges) <= max(forest)
        for shift in (0, 12345678901):
            initial, final = cover(forest, shift)
            assert initial == count and final <= 2*count
            checks += 1
        print(f"prime-pair graph: n={count}, M={max(forest)}, selected={final}")
    print(f"{checks} exact product covers")
