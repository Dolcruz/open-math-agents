#!/usr/bin/env python3
"""Independent finite source-fidelity audit, not an infinite-distance proof."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIRECTIONS = ((1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1))
FORBIDDEN = {
    ((0, 0), (1, 0)), ((0, 0), (0, 1)), ((1, 0), (-1, 1)),
    ((4, 1), (0, 1)), ((4, 1), (1, 0)), ((5, 1), (-1, 1)),
}

def cell(p):
    return ((p[0] - p[1] // 2) % 7, p[1] % 2)

def neighbours(p):
    for d in DIRECTIONS:
        q = (p[0] + d[0], p[1] + d[1])
        if (cell(p), d) not in FORBIDDEN and (cell(q), (-d[0], -d[1])) not in FORBIDDEN:
            yield q

def to_lattice(p):
    y, r2 = divmod(p[1], 2)
    x, r7 = divmod(p[0] - y, 7)
    return (x, y, 2 * r7 + r2)

def from_lattice(p):
    x, y, j = p
    return (7 * x + y + j // 2, 2 * y + j % 2)

def audit():
    expected_source_sha256 = '5b5d139093eb61d7ae92f3dee748f1619397f63317687a7cfb1ad95bafe400b3'
    source_path = HERE / 'oeis-a320492-source.gp'
    source_file_verified = False
    if source_path.is_file():
        actual_hash = hashlib.sha256(source_path.read_bytes()).hexdigest()
        if actual_hash != expected_source_sha256:
            raise ValueError('optional source file hash differs from the pinned reference')
        source_file_verified = True
    graph = json.loads((HERE / 'oeis-a320493.graph.json').read_text())
    derived = set()
    for j in range(14):
        for q in neighbours(from_lattice((0, 0, j))):
            x, y, k = to_lattice(q)
            derived.add((j, k, x, y))
    assert len(derived) == 72
    assert derived == set(map(tuple, graph['edges']))
    assert to_lattice((-1, 1)) == tuple(graph['root'])
    for x in range(-4, 5):
        for y in range(-4, 5):
            for j in range(14):
                p = (x, y, j)
                assert to_lattice(from_lattice(p)) == p
                local = set(to_lattice(q) for q in neighbours(from_lattice(p)))
                translated = {(x + dx, y + dy, k) for i, k, dx, dy in derived if i == j}
                assert local == translated
    frontier, seen, counts = {(-1, 1)}, set(), []
    for n in range(61):
        counts.append(len(frontier))
        seen.update(frontier)
        frontier = {q for p in frontier for q in neighbours(p)} - seen
    published_prefix = [1, 6, 10, 17, 23, 26, 35, 39, 43, 52, 55, 61]
    assert counts[:len(published_prefix)] == published_prefix
    numerator = [1, 6, 10, 16, 17, 15, 12, 6, 1]
    coeff = lambda n: counts[n] if n >= 0 else 0
    for n in range(len(counts)):
        assert coeff(n) - coeff(n - 3) - coeff(n - 5) + coeff(n - 8) == (numerator[n] if n < 9 else 0)
    report = {
        'target': 'oeis-a320493',
        'reviewer': 'independent source-model implementation',
        'source': 'https://oeis.org/A320492/a320492.gp.txt',
        'sequence_source': 'https://oeis.org/A320493',
        'statement_pr': 94042,
        'statement_head': '9dd7b60d09c9b7903c1db6cdae302b463a80a9cf',
        'source_sha256': expected_source_sha256,
        'source_file_verified': source_file_verified,
        'directed_edges': len(derived),
        'root': [-1, 1],
        'coordinate_inverse_and_translation_cases': 9 * 9 * 14,
        'verified_shells': [0, 60],
        'counts': counts,
        'generating_function_denominator': '(1-X^3)*(1-X^5)',
        'numerator_coefficients': numerator,
        'scope': 'Graph/root and finite count fidelity only; infinite distance, shell and generating-function claims require Lean proof.',
        'passed': True,
    }
    (HERE / 'a320493' / 'independent-source-audit.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'counts'}, indent=2))

if __name__ == '__main__':
    audit()
