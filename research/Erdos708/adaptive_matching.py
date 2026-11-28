"""Exact maximum matching after deleting any one full prime power."""
from collections import deque
from random import Random


def cofactors(M):
    spf = list(range(M+1))
    for a in range(2, int(M**0.5)+1):
        if spf[a] == a:
            for b in range(a*a, M+1, a):
                if spf[b] == b:
                    spf[b] = a
    powers = [0, 1] + [0]*(M-1)
    labels = [[] for _ in range(M+1)]
    for a in range(2, M+1):
        p = spf[a]
        tail = a//p
        powers[a] = powers[tail]*p if spf[tail] == p else p
        remainder = a
        while remainder > 1:
            atom = powers[remainder]
            labels[a].append(a//atom)
            remainder //= atom
        labels[a].sort(reverse=True)
    return spf, powers, labels


def shifts(M, spf, powers, mode, seed):
    rng = Random(seed)
    residues = [0]*(M+1)
    centers = {}
    for d in range(2, M+1):
        p, pe = spf[d], powers[d]
        if d == p:
            if mode == 'random':
                centers[p] = rng.getrandbits(80)
            elif mode == 'center':
                centers[p] = M//2 + seed
            elif mode == 'clusters':
                centers[p] = [M//2, M//3, 2*M//3][rng.randrange(3)] + seed
            elif mode == 'size':
                centers[p] = (M//(1 + (p.bit_length()+seed)%5))
            else:
                raise ValueError(mode)
        r = (-centers[p]) % pe
        k = d//pe
        residues[d] = r if k == 1 else r + pe*((residues[k]-r)*pow(pe, -1, k) % k)
    return residues


def matching(M, labels, residues, min_support=2, return_pairs=False):
    active = [a for a in range(2, M+1) if len(labels[a]) >= min_support]
    active.sort(key=lambda a: sum(M//d for d in labels[a]))
    right = [0]*(M+1)
    left = [0]*(M+1)

    def augment(root):
        queue = deque([root])
        parent = {root: 0}
        divisors = set()
        visited_hosts = set()
        while queue:
            a = queue.popleft()
            for d in labels[a]:
                if d in divisors:
                    continue
                divisors.add(d)
                first = (-residues[d]-1) % d + 1
                for b in range(first, M+1, d):
                    if b in visited_hosts:
                        continue
                    visited_hosts.add(b)
                    old = right[b]
                    if not old:
                        while a:
                            prev_b = left[a]
                            left[a], right[b] = b, a
                            a, b = parent[a], prev_b
                        return True, None
                    if old not in parent:
                        parent[old] = a
                        queue.append(old)
        return False, (sorted(parent), sorted(visited_hosts))

    for a in active:
        ok, witness = augment(a)
        if not ok:
            X, Y = witness
            neighbors = {b for v in X for d in labels[v]
                         for b in range((-residues[d]-1) % d+1, M+1, d)}
            assert set(Y) == neighbors and len(Y) < len(X)
            return False, witness
    assert len({left[a] for a in active}) == len(active)
    assert all(any((residues[d]+left[a])%d == 0 for d in labels[a]) for a in active)
    return True, [(a,left[a]) for a in sorted(active)] if return_pairs else None


if __name__ == "__main__":
    import json
    for M in [180, 512, 1728, 4096, 12000, 32768]:
        spf, powers, labels = cofactors(M)
        total = 0
        for mode in ['random', 'center', 'clusters', 'size']:
            for seed in range(4):
                ok, witness = matching(M, labels, shifts(M, spf, powers, mode, seed))
                if not ok:
                    print(json.dumps(dict(M=M,mode=mode,seed=seed,witness=witness)), flush=True)
                    raise SystemExit
                total += 1
        print(json.dumps(dict(M=M,matched=total)), flush=True)
