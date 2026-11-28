"""Verify fractional incidence bounds and construct integral shifted product covers."""

from collections import Counter
from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import combinations
from math import gcd, isqrt, prod

from check_smooth_cells import primes_through


def instances(cap, translated):
    vertices = [p for p in primes_through(600) if p**3 > cap]
    vertices = vertices[::3]
    # Cross-type edges include vertices above the square root.
    matrix = ((0, 2, 1), (2, 0, 2), (1, 2, 2))
    pairs = {}
    for (i,p),(j,q) in combinations(enumerate(vertices),2):
        top = (cap*matrix[i % 3][j % 3])//(2*p*q)
        if not top:
            continue
        length = (top+1)//2 if (p+q) % 3 else top
        limit = cap//(p*q)
        if translated:
            step = 2 if 2*length-1 <= limit else 1
            start = limit-step*(length-1)
            if gcd(start,step) != 1:
                start -= 1
        else:
            start, step = 1, 1
        pairs[p,q] = tuple(range(start,start+step*length,step))
    return pairs


def cover(support, need):
    # Select the host meeting the most outstanding layers, breaking ties by
    # the host itself. This gives an independent integral divisibility check.
    remaining = need.copy()
    queue = [(-len(layers),b) for b,layers in support.items()]
    heapify(queue)
    result = []
    while remaining:
        old,b = heappop(queue)
        layers = remaining.keys() & support[b]
        if -old != len(layers):
            if layers:
                heappush(queue,(-len(layers),b))
            continue
        assert layers
        result.append(b)
        for d in layers:
            remaining[d] -= 1
            if remaining[d] == 0:
                del remaining[d]
    return result


def trial(pairs, shift, translated):
    inputs = {p*q*k for (p,q), ks in pairs.items() for k in ks}
    length = max(inputs)
    degree = Counter()
    for (p,q), ks in pairs.items():
        degree[p] += len(ks)
        degree[q] += len(ks)
    assert len(inputs)*2 == degree.total()
    assert any(p*p > length for p in degree)
    alpha = {p:Fraction(p*t,length) for p,t in degree.items()}
    assert all(0 < a <= 1 for a in alpha.values())
    ksmax = max(max(ks) for ks in pairs.values())
    small = []
    for ell in primes_through(ksmax):
        d = ell
        while d <= ksmax:
            small.append(d)
            d *= ell
    need = dict(degree)
    need.update({d:sum(a % d == 0 for a in inputs) for d in small})
    need = {d:m for d,m in need.items() if m}
    support = {}
    weight = {}
    for d in need:
        for b in range(d*(shift//d+1), shift+length+1, d):
            support.setdefault(b,set()).add(d)
            if d in degree:
                old = weight.get(b,0)
                weight[b] = old+(1-old)*alpha[d]
    assert sum(weight.values()) <= 2*len(inputs)+len(degree)
    for d in need:
        actual = sum(weight.get(b,0) for b in range(d*(shift//d+1),shift+length+1,d))
        if d in degree:
            assert actual+1 >= degree[d]
            continue
        active = {p for p in degree if p <= isqrt(length//d)}
        mass = sum(degree[p] for p in active)
        internal = sum(len(ks) for (p,q),ks in pairs.items() if p in active and q in active)
        endpoint = sum(d*p*q <= length for p,q in pairs) if translated else 0
        assert d*need[d]+internal <= mass+d*endpoint
        first = sum(alpha[p]*(length//(p*d)) for p in active)
        second = sum(alpha[p]*alpha[q]*(length//(p*q*d)+1)
                     for p,q in combinations(active,2))
        assert actual >= first-second
        error = len(active)*(len(active)+1)//2
        deficit = max(0,Fraction(mass*mass,2*length)-internal)
        assert actual+error+deficit/d+endpoint >= need[d]
    chosen = cover(support,need)
    assert len(set(chosen)) == len(chosen) and all(shift<b<=shift+length for b in chosen)
    assert prod(chosen) % prod(inputs) == 0
    return len(inputs),len(need),len(chosen)


if __name__ == "__main__":
    checked = covers = 0
    for cap in (3500,11000,29000):
        for translated in (False,True):
            pairs = instances(cap,translated)
            for shift in (0, 6712345, prod(sorted({p for edge in pairs for p in edge}))-19):
                size, layers, hosts = trial(pairs,shift,translated)
                checked += layers
                covers += 1
                assert hosts <= 2*size
            print(f"cap={cap}, translated={translated}, inputs={size}, last cover={hosts}")
    print(f"{covers} direct covers, {checked} exact rational layer checks")
