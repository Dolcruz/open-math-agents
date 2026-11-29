"""Exact sample checks for the cyclotomic and valuation estimates."""

from fractions import Fraction
from math import prod

from sympy import divisors, factorint, mobius, reduced_totient, totient


def layers(a):
    s = (a & -a).bit_length() - 1
    B = 2**s
    b = a // B
    values = {}
    for d in divisors(b):
        primes = factorint(d)
        rad = prod(primes)
        m = B * d // rad
        x = Fraction(1, 2**m)
        powers = {e: int(mobius(rad // e)) for e in divisors(rad)}
        C = prod(Fraction(2 ** (m * e) + 1) ** v for e, v in powers.items())
        assert C.denominator == 1
        values[d] = int(C)
        R = C / 2 ** (B * int(totient(d)))
        D = R ** ((-1) ** len(primes))
        if m >= 2:
            assert 1 + 7*x/8 <= D <= 1+x
            assert d == 1 or D < 1+x
        else:
            assert int(C) % 8 == 3
    assert prod(values.values()) == 2**a + 1
    return values


def check_number(n):
    f = factorint(n)
    assert prod(p**e + 1 for p, e in f.items()) == 2*n
    a = f[2]
    s = (a & -a).bit_length() - 1
    h = sum(e for p,e in f.items() if p != 2 and e >= 2)
    b = a >> s
    used = set()
    charges = []
    for d, C in layers(a).items():
        frontier = [C]
        charge = 0
        while frontier:
            for p,e in factorint(frontier.pop()).items():
                if p == 2:
                    continue
                if f[p] > 1:
                    charge += e
                    continue
                assert e == 1 and p not in used
                used.add(p)
                frontier.append(p+1)
        charges.append(charge)
    assert sum(charges) <= h
    if s == 0:
        assert len(divisors(a)) <= h+1
    else:
        assert 2**len(factorint(b)) <= h+2
    return a, h, charges


if __name__ == "__main__":
    for exponent in range(1, 1025):
        layers(exponent)
    for n in (6, 60, 90, 87360, 146361946186458562560000):
        print(n, check_number(n))
    for B in (2, 4, 16, 2**20):
        for q in (3, 5, 7, 11, 31, 1373):
            L = B*q + 1
            period = int(reduced_totient(L))
            for t in (1, 2, 8):
                j = 1 + t*period
                assert (B * pow(q, j, L) + 1) % L == 0
    print("Exact layer and periodicity checks passed.")
