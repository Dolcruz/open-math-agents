"""Generate compositional Lean certificates for the uniform tail proof."""

from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations
from math import prod

from sympy import isprime


@dataclass(slots=True)
class Node:
    children: list
    size: int


def tree():
    base = 1 << 128
    prime = cache(isprime)
    statistics = Counter()

    def visit(X, N, num, den, opens, budget):
        statistics['visited'] += 1
        t = len(opens) + budget
        U, V = (base + 1) * num, base * den
        J = max(N, num // (den - num) + 1)

        def low(n):
            return n >= 5 and U * (n + 1)**(t + 1) < V * (n - 1)**t * (n - 3)

        if low(J):
            statistics['immediate'] += 1
            return Node([], 1)
        B = max(5, J, (2*t + 4) * V // (V - U) + 1)
        assert low(B)
        children = []
        for length in range(len(opens) + 1):
            for subset in combinations(opens, length):
                d = prod(subset)
                for j in range(budget + 1):
                    if 2*d > B:
                        break
                    w = 2 * d
                    w <<= (J // w).bit_length()
                    while w - 1 < B:
                        p = w - 1
                        if p != 5 and p not in X and prime(p) and not low(p):
                            left = tuple(c for c in opens if c not in subset) + (p,)
                            children.append((p, visit((p, *X), p + 1, num * (p + 1),
                                                      den * p, left, budget - j)))
                        w *= 2
                    d *= 5
        statistics['expanded'] += 1
        return Node(sorted(children), 1 + sum(child.size for _, child in children))

    result = visit((79, 157, 313), 3, 64, 125, (), 2)
    return result, statistics


def write_kernel_checks(node, X, N, path, groupsize=64):
    """Records contain explicit integer states so reduction can release each group."""
    width = 42 - (len(X) - 3)
    ids = 0
    output = ['import Unitary625Fast', '', '/-! Compositional checks of least-prime cases. -/',
              'namespace Unitary625Search', '']

    def emit(node, X, N, k):
        nonlocal ids
        heavy = []
        residual = node.size
        for p, sub in sorted(node.children, key=lambda pair: -pair[1].size):
            if residual <= groupsize:
                break
            residual -= sub.size
            heavy.append((p, emit(sub, (p, *X), p + 1, k - 1)))
        num = prod(x + 1 for x in X)
        den = prod(X)
        free = [x for x in X if x != 313 and all((v + 1) % x for v in X)]
        state = f'⟨{num}, {den}, {free}⟩'
        ids += 1
        name = f'case{ids}'
        output.append('set_option maxHeartbeats 0 in')
        output.append(f'theorem {name} : fastAudit {k} {state} {N} = true :=')
        if not heavy:
            output.append('  by decide +kernel')
        else:
            primes = [p for p, _ in heavy]
            refs = ', '.join(ref for _, ref in heavy)
            output.append(f'  combine (heavy := {primes}) (by decide +kernel) ⟨{refs}, trivial⟩')
        output.append('')
        return name

    name = emit(node, X, N, width)
    output.append('end Unitary625Search')
    path.write_text('\n'.join(output) + '\n', encoding='utf8')
    return ids, name


def checkpoint_rows(root, groupsize=64):
    pending = [(root, 0, 0, 0)]
    rows = []
    for i, (node, parent, prime, depth) in enumerate(pending):
        start = len(pending)
        residual = node.size
        for p, sub in sorted(node.children, key=lambda pair: -pair[1].size):
            if residual <= groupsize:
                break
            pending.append((sub, i, p, depth + 1))
            residual -= sub.size
        rows.append((parent, prime, start, len(pending) - start, depth))
    return rows


def encode_rows(rows):
    """A balanced lookup with compact numeric rows and no primality assumptions."""
    page_size = 32
    names = []
    definitions = []
    for start in range(0, len(rows), page_size):
        name = f'page{start // page_size}'
        names.append(name)
        values = ', '.join('⟨' + ','.join(map(str, row)) + '⟩' for row in rows[start:start+page_size])
        definitions.append(f'private def {name} : List Row := [{values}]')

    def select(lo, hi):
        if hi - lo == 1:
            return names[lo]
        mid = (lo + hi) // 2
        return f'(if i < {mid*page_size} then {select(lo, mid)} else {select(mid, hi)})'

    definitions.append(f'def table (i : ℕ) : Row :=\n  {select(0, len(names))}.getD (i % {page_size}) ⟨0,0,0,0,0⟩')
    return '\n\n'.join(definitions)
