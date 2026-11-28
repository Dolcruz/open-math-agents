"""Direct layer, overlap and expectation checks for prime-progression covers."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_quotient_layers import repair_and_check
from check_smooth_cells import primes_through


def row_charges(rows):
    charges = Counter()
    relevant = {}
    for p, items in rows.items():
        indices = [k for k, _, _ in items]
        relevant[p] = {p}
        for prime in primes_through(max(indices)):
            if all(k % prime for k in indices):
                continue
            relevant[p].add(prime)
            q = prime
            excess = 0
            while q <= max(indices):
                excess = max(excess, sum(k % q == 0 for k in indices)-len(items)//q)
                q *= prime
            charges[prime] += excess
        for _, q, e in items:
            if e:
                charges[q] += 1
    return charges, relevant


def model(rows, shift):
    inputs = {p*k*q**e for p, items in rows.items() for k, q, e in items}
    assert len(inputs) == sum(map(len, rows.values()))
    length = max(inputs)
    starts = {}
    for p, items in rows.items():
        assert p*p*max(k for k, _, _ in items) <= length
        starts[p] = range(shift//p+1, (shift+length)//p-len(items)+2)
        assert len(starts[p])
    charges, relevant = row_charges(rows)
    return inputs, length, starts, charges, relevant


def verify(rows, shift, state, positions):
    inputs, length, _, charges, relevant = state
    losses = Counter()
    selected = set()
    collisions = 0
    for p in sorted(rows):
        run = {p*j for j in range(positions[p], positions[p]+len(rows[p]))}
        lost = run & selected
        collisions += len(lost)
        for b in lost:
            losses.update(q for q in relevant[p] if b % q == 0)
        selected.update(run)
    initial = len(selected)
    repair_and_check(inputs, selected, charges+losses, shift)
    assert len(selected) <= initial+charges.total()+losses.total()
    return len(selected), collisions, losses.total()


if __name__ == "__main__":
    # Includes two non-prefix multisets, a deletion of p^2, and quotient
    # factors which also occur as source primes.
    rows = {2:[(2,5,1),(4,7,1),(6,5,1),(3,5,2)],
            3:[(2,7,1),(4,11,1),(6,7,1)]}
    shift = 4815
    state = model(rows, shift)
    _, length, starts, _, _ = state
    total = samples = 0
    for i, j in product(starts[2], starts[3]):
        _, _, loss = verify(rows, shift, state, {2:i,3:j})
        total += loss
        samples += 1
    prob = Fraction(len(rows[2])*len(rows[3]), len(starts[2])*len(starts[3]))
    bound = prob*(2*(Fraction(length,6)+1)+sum(Fraction(length,6*q)+1 for q in (5,)))
    assert Fraction(total,samples) <= bound
    print(f"{samples} elementary placements; mean charge {Fraction(total,samples)} <= {bound}")
    cap = 80000
    vertices = [p for p in primes_through(97) if p >= 47]
    graph = defaultdict(list)
    for p, q in combinations(vertices,2):
        graph[p].extend((k,q,1) for k in range(1,cap//(p*q)+1))
    rng = Random(708)
    for shift in (0,987654321):
        state = model(graph, shift)
        sizes = []
        collisions = []
        for _ in range(12):
            final, lost, _ = verify(graph,shift,state,{p:rng.choice(s) for p,s in state[2].items()})
            sizes.append(final)
            collisions.append(lost)
        print(f"complete graph: {len(vertices)} primes, {len(state[0])} inputs, "
              f"shift {shift}, selected {min(sizes)}..{max(sizes)}, "
              f"overlaps {min(collisions)}..{max(collisions)}")
