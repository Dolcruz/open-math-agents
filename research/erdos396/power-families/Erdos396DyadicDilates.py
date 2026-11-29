"""Certified Dickman bounds and an exact valuation replay for the dyadic pair."""
from itertools import count
from fractions import Fraction
from math import comb, isqrt, prod


def dickman_enclosures(v, grid, scale):
    # At i/grid the integral t*rho(t) = integral_{t-1}^t rho bounds the
    # decreasing integrand by its values at the two ends of each subinterval.
    lower = [scale] * (grid + 1)
    upper = lower.copy()
    for i in range(grid + 1, v * grid + 1):
        lower.append(sum(lower[i-grid+1:i]) // (i-1))
        upper.append((sum(upper[i-grid:i]) + i-1) // i)
    return ([Fraction(lower[i*grid], scale) for i in range(v+1)],
            [Fraction(upper[i*grid], scale) for i in range(v+1)])


def stirling_row(k):
    row = [1]
    for _ in range(k):
        row = [0] + [row[r-1] + r * (row[r] if r < len(row) else 0)
                     for r in range(1, len(row)+1)]
    return row


def thirteen_exponents():
    v, k, grid = 23, 7, 96
    lower, upper = dickman_enclosures(v, grid, 10**90)
    s = stirling_row(k)
    assert s == [0, 1, 63, 301, 350, 140, 21, 1]
    moment = sum(s[r] * Fraction(2, v)**r * upper[v-r] for r in range(1, k+1))
    moment /= 2**(k*(v-1))
    # For each row, at least seven failed exponents imply at least one
    # specified seven-subset of failures.
    bad = comb(13, k) * moment
    gain = lower[v]**2 - 2*bad
    assert lower[v] > Fraction(132979, 10**40)
    assert bad < Fraction(394272, 10**76)
    assert gain / 13 > Fraction(75370, 10**76)
    print("rho(23) lower bound", float(lower[v]))
    print("one-row upper bound for seven of thirteen failures", float(bad))
    print("guaranteed upper logarithmic density", float(gain / 13))


def legendre(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def verify_example():
    n = 2278585447323950534235359011015
    ps = [2, 3, 5, 13, 17, 19, 23, 29, 41, 43, 59, 67, 73, 89, 257, 829,
          977, 1361, 1471, 3541, 18199, 19087, 65213, 156511, 260857]
    assert len(set(ps)) == len(ps) and prod(ps) == n*(n-1)
    assert all(all(p % f for f in range(2, isqrt(p)+1)) for p in ps)
    assert n.bit_count() == 47
    for e in count():
        m = n << e
        supply = [legendre(2*m, p)-2*legendre(m, p) for p in ps]
        assert supply[0] == 47
        if 2*e+1 > 47:
            assert e == 24
            break
        assert all(x > 0 for x in supply[1:])
    print("simultaneous pair at this base holds exactly for exponents 0 through 23")


if __name__ == "__main__":
    thirteen_exponents()
    verify_example()
