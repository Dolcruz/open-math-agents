"""Check quotient progressions in disjoint residue classes of shifted intervals."""

from collections import Counter, defaultdict
from math import gcd

from check_quotient_layers import repair_and_check
from check_smooth_cells import primes_through


def verify(rows, modulus, shift):
    assignments = {}
    deleted = Counter()
    for c, g, residue, start, count, entries in rows:
        assert gcd(residue, modulus) == gcd(start, modulus) == gcd(c//g, modulus) == 1
        assert c % g == 0 and len({k for k, p, e in entries}) == len(entries)
        for k, p, e in entries:
            assert (k-start) % modulus == 0 and 0 <= (k-start)//modulus < count
            a = c*k*p**e
            assert a not in assignments
            assignments[a] = (c,k,p,e)
            if e:
                deleted[p] += 1
    length = max(assignments)
    prime_list = primes_through(max(k for _,k,_,_ in assignments.values()))
    selected = set()
    cursor = defaultdict(int)
    for c, g, residue, start, count, entries in rows:
        step = g*modulus
        first = shift+1+(g*residue-shift-1) % step
        key = g, residue
        position = cursor[key]
        stop = position+(c//g)*count
        assert stop <= length//step
        run = (first+j*step for j in range(position, stop))
        chosen = {b for b in run if b % c == 0}
        assert len(chosen) == count and selected.isdisjoint(chosen)
        selected.update(chosen)
        cursor[key] = stop
        for prime in prime_list:
            if any(k % prime == 0 for k, _, _ in entries):
                deleted[prime] += 1
    initial = len(selected)
    repair_and_check(assignments, selected, deleted, shift)
    return len(assignments), initial, len(selected)


if __name__ == "__main__":
    tests = 0
    for t in (100, 1000, 10000):
        rows = []
        c = 1
        while c*c < t:
            entries = [(k,3,1) for k in range(1,t//c+1,2)]
            rows.append((c,c,1,1,len(entries),entries))
            c *= 2
        serial = sum(c*max(k for k,_,_ in entries) for c,_,_,_,_,entries in rows)
        assert serial > max(c*k*p**e for c,_,_,_,_,entries in rows for k,p,e in entries)
        for shift in (0, 987654321):
            result = verify(rows, 2, shift)
            tests += 1
        print(f"T={t}, inputs={result[0]}, initial={result[1]}, selected={result[2]}")
    rows = []
    for seq, (g,h,r,start) in enumerate(((2,5,1,1),(2,7,1,5),(2,1,5,11),
                                         (12,5,5,1),(9,7,1,5))):
        p = (101,103,107,109,113)[seq]
        entries = [(k,p,1+(k % 13 == 0)) for k in range(start,start+6*38,6) if k % 17]
        rows.append((g*h,g,r,start,38,entries))
    for shift in (0, 33, 11335577):
        verify(rows,6,shift)
        tests += 1
    print(f"{tests} exact covers in the assigned residue classes")
