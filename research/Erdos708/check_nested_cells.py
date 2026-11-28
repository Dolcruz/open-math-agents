"""Check the stopped small-prime partitions and duplicate replacements."""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, prod
from random import Random

from check_prime_overlaps import model
from check_quotient_layers import repair_and_check
from check_smooth_cells import primes_through


def leaf(b, threshold, primes):
    h = 1
    completed = 1
    for p in primes:
        while h*p <= threshold:
            if (b//h) % p:
                completed = p
                break
            h *= p
        else:
            return h, completed
    return h, completed


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def trial(shift, graph, settings, shared=None):
    inputs, length, starts, _, relevant = model(graph, shift)
    host_range = range(shift+1, shift+length+1)
    tables = {}
    last = None
    for threshold, cutoff in settings.values():
        params = threshold, cutoff
        if params in tables:
            continue
        primes = primes_through(cutoff)
        excludes = {w:prod(p for p in primes if p <= w) for w in [1]+primes}
        keys = [leaf(b,threshold,primes) for b in host_range]
        grouped = defaultdict(list)
        fine_to_coarse = {}
        for j, (b, key) in enumerate(zip(host_range,keys)):
            h, w = key
            assert b % h == 0 and gcd(b//h,excludes[w]) == 1
            if last is not None:
                assert fine_to_coarse.setdefault(last[j],key) == key
            grouped[key].append(b)
        # The divisibility condition describes every member of every leaf.
        for (h,w), members in grouped.items():
            expected = [h*m for m in range(shift//h+1,(shift+length)//h+1)
                        if gcd(m,excludes[w]) == 1]
            assert expected == members
        tables[params] = keys, grouped
        last = keys
    rng = Random(708)
    selected = set()
    repeated = []
    charges = Counter()
    for p, items in sorted(graph.items()):
        if shared is None:
            first = rng.choice(starts[p])
        else:
            first = min(max(starts[p].start,shared//p-len(items)//2),starts[p].stop-1)
        run = {p*i for i in range(first,first+len(items))}
        repeated.extend((p,b) for b in sorted(run & selected))
        selected.update(run)
        charges.update(q for _,q,e in items if e)
    deficits = above_cutoff = 0
    for p, b in repeated:
        threshold, cutoff = settings[p]
        keys, grouped = tables[threshold,cutoff]
        key = keys[b-shift-1]
        fresh = next(t for t in grouped[key] if t not in selected)
        selected.add(fresh)
        for ell in relevant[p]-{p}:
            if valuation(b,ell) > valuation(fresh,ell):
                assert ell > key[1]
                charges[ell] += 1
                deficits += 1
                above_cutoff += ell > cutoff
    assert len(selected) == len(inputs)
    repair_and_check(inputs, selected, charges, shift)
    print(f"{len(inputs)} inputs, {len(repeated)} replacements, {deficits} charges "
          f"({deficits-above_cutoff} at incomplete small primes), {len(selected)} hosts")
    return len(repeated), deficits-above_cutoff


if __name__ == "__main__":
    cap = 35000
    vertices = [p for p in primes_through(83) if p >= 37]
    rows = defaultdict(list)
    for p,q in combinations(vertices,2):
        rows[p].extend((k,q,1) for k in range(1,cap//(p*q)+1))
    # Small finite thresholds exercise the partitions and overflow directly.
    # The asymptotic proof takes a much larger fixed sieve parameter U.
    settings = {p:((72,11) if j<3 else (36,7) if j<6 else (12,5))
                for j,p in enumerate(sorted(rows))}
    trial(123456789, rows, settings)
    center = prod(vertices)*2**10*3**5
    replaced, small = trial(center-17000,rows,settings,center)
    assert replaced and small
