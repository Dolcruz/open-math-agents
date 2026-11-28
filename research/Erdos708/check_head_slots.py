"""Exact checks of the head-slot matching, collision budget and final product."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, lcm, prod
from random import Random

from check_smooth_cells import primes_through
from check_nested_cells import leaf


def constants():
    # Positive exponential series lower bounds give the stated log upper bounds.
    for x, target in ((Fraction(406,1000),Fraction(3,2)), (Fraction(694,1000),2)):
        assert sum(x**j/factorial(j) for j in range(7)) > target
    assert Fraction(694,1000)*(3*Fraction(406,1000)-1) < Fraction(16,100)
    assert Fraction(1,2)+3*Fraction(694,1000)+1 < Fraction(37,10)
    assert Fraction(42,10)*Fraction(16,100)*Fraction(70,100) < Fraction(49,100)


def check_residue_cells():
    modulus = lcm(1,2,3,4)
    total = 0
    for shift in (0,187246):
        interval = range(shift+1,shift+35001)
        earlier = {}
        for threshold, cutoff in ((72,11),(36,7),(12,5)):
            primes = primes_through(cutoff)
            excluded = {w:prod(p for p in primes if p<=w) for w in [1]+primes}
            cells = defaultdict(list)
            parent = {}
            current = {}
            for b in interval:
                key = *leaf(b,threshold,primes), b%modulus
                cells[key].append(b)
                if earlier:
                    assert parent.setdefault(earlier[b],key) == key
                current[b] = key
            earlier = current
            for (h,w,a),members in cells.items():
                for source in (1,37,41):
                    d = h*source
                    g = gcd(modulus,d)
                    assert a%g == 0
                    period = modulus//g
                    residue = (a//g)*pow(d//g,-1,period)%period
                    lower = shift//d+1
                    first = lower+(residue-lower)%period
                    actual = [d*m for m in range(first,(shift+35000)//d+1,period)
                              if gcd(m,excluded[w]) == 1]
                    assert actual == [b for b in members if b%source == 0]
                    total += 1
                for s in range(2,5):
                    assert all((b%s==0) == (a%s==0) for b in members)
    return total


def trial(cap, shift, seed, common_start=False):
    rng = Random(seed)
    primes = [p for p in primes_through(101) if p**3 > cap]
    edges = [(p,q) for p,q in combinations(primes,2) if p*q<=cap and rng.randrange(4)]
    if common_start:
        edges = [(p,q) for p in (23,29,31,37) for q in (41,43)]
    source, head = Counter(), Counter()
    indices = {}
    maximum = defaultdict(int)
    for p,q in edges:
        n = 4 if common_start else rng.randint(1,cap//(p*q))
        source[p] += n
        head[q] += n
        indices[p,q] = range(1,n+1)
        maximum[q] = max(maximum[q],n)
    inputs = {p*q*k for (p,q),ks in indices.items() for k in ks}
    length = max(inputs)
    size = len(inputs)
    assert size == source.total() == head.total()
    old = set()
    source_run = {}
    for p, count in source.items():
        pool = list(range(p*(shift//p+1),shift+length+1,p))
        start = 0 if common_start else rng.randrange(len(pool))
        source_run[p] = {pool[(start+j)%len(pool)] for j in range(count)}
        assert len(source_run[p]) == count
        old.update(source_run[p])
    # Any padding suffices for this finite accounting test. The separate
    # nested-cell program tests the profile-preserving padding construction.
    b = shift+1
    while len(old) < size:
        if not common_start or b%2:
            old.add(b)
        b += 1
    powers = []
    for p in primes_through(max(maximum.values())):
        s = p
        while s <= max(maximum.values()):
            powers.append(s)
            s *= p
    required = {s:sum(a%s==0 for a in inputs) for s in powers}
    missing = {s:max(0,required[s]-sum(b%s==0 for b in old)) for s in powers}
    pools = {}
    hall_cuts = 0
    for q,count in head.items():
        pool = [b for b in range(q*(shift//q+1),shift+length+1,q)
                if b not in source_run.get(q,set())]
        assert len(pool)>=count
        pool.sort(key=lambda b: (b not in old, b))
        pools[q] = pool
        labels = [s for s in powers if s <= maximum[q]]
        hits = {s:{b for b in pool if b%s==0} for s in labels}
        for k in range(1,len(labels)+1):
            for cut in combinations(labels,k):
                # Small rational auxiliary quotas; check actual list unions.
                mass = sum(Fraction(count,16*s) for s in cut)
                assert mass <= len(set.union(*(hits[s] for s in cut)))
                hall_cuts += 1
    slots = {q:{} for q in head}
    for s in sorted(powers, reverse=True):
        for _ in range(missing[s]):
            for q,row in slots.items():
                if len(row) >= head[q] or maximum[q] < s:
                    continue
                b = next((h for h in pools[q] if h%s==0 and h not in row),None)
                if b is not None:
                    row[b] = s
                    break
            else:
                raise AssertionError("The requested integral label did not fit")
    union = old.copy()
    discarded = Counter()
    old_hits = 0
    for q,row in slots.items():
        for b in pools[q]:
            if len(row) == head[q]:
                break
            row.setdefault(b,None)
        assert len(row)==head[q]
        assert source_run.get(q,set()).isdisjoint(row)
        for b,s in row.items():
            if b in union:
                if s is not None:
                    discarded[s] += 1
                old_hits += 1
            union.add(b)
    assert len(union)+old_hits == 2*size and discarded.total() <= old_hits
    for s in sorted(powers,reverse=True):
        short = max(0,required[s]-sum(b%s==0 for b in union))
        assert short <= discarded[s]
        if short:
            fresh = (b for b in range(s*(shift//s+1),shift+length+1,s) if b not in union)
            for _ in range(short):
                union.add(next(fresh))
    assert len(union) <= 2*size and prod(union) % prod(inputs) == 0
    return size, hall_cuts, old_hits, discarded.total(), sum(missing.values())


if __name__ == '__main__':
    constants()
    print(f"{check_residue_cells()} residue-cell and source counts checked.")
    cuts = overlaps = lost = requests = runs = 0
    for cap in (900,2700,8000):
        for shift in (0,805123,10**25+18):
            for seed in (17,31,43):
                n,h,z,l,m = trial(cap,shift,seed)
                cuts += h
                overlaps += z
                lost += l
                requests += m
                runs += 1
    forced = 32*prod((23,29,31,37,41,43))
    _,h,z,l,m = trial(8000,forced-1,17,True)
    cuts,overlaps,lost,requests,runs = cuts+h,overlaps+z,lost+l,requests+m,runs+1
    assert l and m and z
    print(f"{runs} product covers; {cuts} fractional cuts; {overlaps} coincident slots; "
          f"{requests} auxiliary requests, {lost} discarded labels.")
