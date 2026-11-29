"""Exact small realization of the harmonic four-layer construction in RP^2."""

from collections import Counter
from itertools import combinations, count, product
from math import gcd, isqrt


def normalized(v):
    divisor = gcd(*v)
    if not divisor:
        raise ValueError("zero homogeneous vector")
    if next(x for x in v if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in v)


def cross(p, q):
    a, b, c = p
    x, y, z = q
    return normalized((b * z - c * y, c * x - a * z, a * y - b * x))


def independent(p, q, r):
    for i, j, k in combinations(range(4), 3):
        if (p[i] * (q[j] * r[k] - q[k] * r[j])
            - p[j] * (q[i] * r[k] - q[k] * r[i])
            + p[k] * (q[i] * r[j] - q[j] * r[i])):
            return True
    return False


def example(square_radius):
    side = isqrt(square_radius)
    shell = [(a, b) for a, b in product(range(-side, side + 1), repeat=2)
             if a*a + b*b == square_radius]
    fibers = {}
    for x, y in product(shell, repeat=2):
        dot = x[0] * y[0] + x[1] * y[1]
        if (x[0] - y[0]) % 2 == 0 and 4 * abs(dot) <= 3 * square_radius:
            fibers.setdefault(dot, []).append((x, y))
    dot, pairs = max(fibers.items(), key=lambda item: len(item[1]))
    points = {(1, 0, *x) for x in shell} | {(0, 1, *y) for y in shell}
    for (a, b), (c, e) in pairs:
        points.update(((1, 1, a+c, b+e), (1, -1, a-c, b-e)))
    points = sorted(points)
    for t in count(1):
        images = [(a+t*h, b+t*t*h, c+t**3*h) for a, b, c, h in points]
        if any(not any(v) for v in images):
            continue
        images = [normalized(v) for v in images]
        if len(set(images)) != len(images):
            continue
        lines = {}
        for i, j in combinations(range(len(points)), 2):
            lines.setdefault(cross(images[i], images[j]), set()).update((i, j))
        if any(independent(points[i], points[j], points[k])
               for group in lines.values() for i, j, k in combinations(group, 3)):
            continue
        break
    image_of = dict(zip(points, images))
    selected = set()
    for (a, b), (c, e) in pairs:
        line = cross(image_of[1, 0, a, b], image_of[0, 1, c, e])
        expected = {image_of[1, 0, a, b], image_of[0, 1, c, e],
                    image_of[1, 1, a+c, b+e], image_of[1, -1, a-c, b-e]}
        assert {images[i] for i in lines[line]} == expected
        selected.add(line)
    multiplicities = Counter(map(len, lines.values()))
    assert len(selected) == len(pairs) and max(multiplicities) == 4
    chart = next(s for s in count(1) if all(a+s*b+s*s*c for a, b, c in images))
    print(f"radius^2={square_radius}, dot={dot}, endpoints={len(shell)}, "
          f"points={len(points)}, selected={len(selected)}, "
          f"line sizes={dict(sorted(multiplicities.items()))}, "
          f"projection t={t}, finite chart s={chart}")


if __name__ == "__main__":
    for radius in (5, 25, 65, 85, 125, 325):
        example(radius)
