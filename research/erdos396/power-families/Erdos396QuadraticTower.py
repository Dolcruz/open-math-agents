"""Finite square-index calculations for rational quadratic towers."""
from itertools import combinations
from math import isqrt

# Each pair is verified independently in Erdos396QuadraticTower.gp.
FORBIDDEN_24 = {
    (1, 3), (1, 5), (1, 8), (2, 8), (2, 12), (4, 7),
    (4, 10), (5, 8), (5, 9), (6, 12), (11, 15), (12, 15),
}


def square_indices(length, initial, step):
    values = [initial + step * j for j in range(length)]
    return tuple(j for j, v in enumerate(values) if v >= 0 and isqrt(v)**2 == v)


def placements(length, patterns):
    return {
        tuple(sorted(start + sign*j for j in pat))
        for pat in patterns for sign in (-1, 1) for start in range(length)
        if all(0 <= start + sign*j < length for j in pat)
    }


def allowed(six):
    return all((j-i, k-i) not in FORBIDDEN_24 for i, j, k in combinations(six, 3))


def main():
    ten_patterns = [square_indices(10, 1, q) for q in (24, 120)]
    ten = placements(10, ten_patterns)
    assert len(ten) == 10
    assert min(len(set(a) & set(b)) for a in ten for b in ten) == 1
    nine = set(square_indices(9, 1, 24)) | set(square_indices(9, -383, 168))
    assert nine == set(range(9))

    seven = square_indices(18, 1, 24)
    extremal = placements(18, [seven])
    assert min(len(set(a) & set(b)) for a in extremal for b in extremal) == 2
    expected = [(3, 6, 11, 13, 16, 17), (0, 5, 7, 10, 11, 12),
                (1, 6, 8, 11, 12, 13)]
    for shift, candidate in enumerate(expected):
        other = sorted(set(range(18)) - {shift+j for j in seven})
        assert [s for s in combinations(other, 6) if allowed(s)] == [candidate]
        left, right = min(candidate), max(candidate)
        length = right-left+1
        backwards = tuple(sorted(right-j for j in candidate))
        # Table 4 after orienting by increasing values and placing the first
        # square at zero. The normalized second slope has square class 24.
        classification = [(24, 1)] if length == 13 else [(24, 1), (24, 25), (120, 1)]
        initials = [a for q, a in classification
                    if q == 24 and square_indices(length, a, q) == backwards]
        assert len(initials) == 1
        blue_constant = initials[0] + 24*right
        assert all(j in square_indices(18, blue_constant, -24) for j in candidate)
        anchor = 1 - 24*shift + blue_constant
        assert anchor == (434, 266, 266)[shift] and isqrt(anchor)**2 != anchor
        print(f"Seven-square shift {shift}, complementary six {candidate}, sum {anchor}")
    assert len(set(seven) | set(square_indices(18, 433, -24))) == 13

    # If a common square sum covers nine, only the positive slope 120 survives.
    for q in (24, 120):
        pat = square_indices(9, 1, q)
        for shift in range(9-max(pat)):
            other = sorted(set(range(9)) - {j+shift for j in pat})
            if q == 24:
                assert not allowed(other)
            else:
                assert shift == 0 and other == [2, 4, 5, 6]
                assert [1+q*j for j in other] == [241, 481, 601, 721]


if __name__ == "__main__":
    main()
