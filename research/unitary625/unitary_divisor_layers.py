"""Exact sample checks for the cyclotomic and valuation estimates."""

from fractions import Fraction
from math import prod

from sympy import divisors, factorint, isprime, mobius, n_order, primerange, reduced_totient, totient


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
    assert (factorint(a).get(3, 0) > h) == (n == 87360)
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


def check_cubic_chain(m):
    if m < 10:
        t = (1, 3, 1, 2, 1, 1, 1)[m - 3]
        assert not isprime(1 + 2**t * (2**m - 1))
        return
    if m % 10:
        factor = 11
        t = next(j for j in range(1, 11) if
                 (1 + pow(2, j, factor) * (pow(2, m, factor) - 1)) % factor == 0)
    else:
        k = m // 5
        factor = 2**k + 1
        t = 2*k - 1
    entry = 1 + 2**t * (2**m - 1)
    assert 1 <= t <= m and 1 < factor < entry and entry % factor == 0


if __name__ == "__main__":
    for exponent in range(1, 1025):
        layers(exponent)
        if exponent >= 3:
            check_cubic_chain(exponent)
    for n in (6, 60, 90, 87360, 146361946186458562560000):
        print(n, check_number(n))
    for B in (2, 4, 16, 2**20):
        for q in (3, 5, 7, 11, 31, 1373):
            L = B*q + 1
            period = int(reduced_totient(L))
            for t in (1, 2, 8):
                j = 1 + t*period
                assert (B * pow(q, j, L) + 1) % L == 0
    for s in range(1, 128):
        r = (s & -s).bit_length() - 1
        F = 2**(2**r) + 1
        ell = 3 if r == 0 else next(p for p in factorint(F) if p % 3 == 2)
        for q in {3, 5, 7, 11, 17, 257, 641, 65537, ell}:
            if q != ell:
                L, period, first = ell, ell-1, ell-1
            elif r:
                L, period, first = 3, 2, 1
            else:
                L, period, first = 5, 4, (3*(2-s)) % 4
            assert 0 < first <= max(4, F-1) and period <= max(4, F-1)
            assert (2**s)*q > L or first > 1
            for t in (0, 1, 7):
                assert (pow(2, s, L)*pow(q, first+t*period, L)+1) % L == 0
    primes = (3, 5, 17, 257, 65537)
    assert [n_order(2, p) for p in primes] == [2, 4, 8, 16, 32]
    modulus = prod(primes)
    assert modulus == 2**32-1
    assert next(t for t in range(1, 23) if isprime(1+t*modulus)) == 22
    for q in primerange(3, 221):
        k = ((q-1) & -(q-1)).bit_length()-1
        Y = 2**(2**k)
        p = next(p for p in factorint(q+Y) if (p-1) % 2**(k+1))
        w = (p-1) // ((p-1) & -(p-1))
        assert pow(Y, w, p) == 1
        for t in (1, 2, 3, 17):
            first = (w+(w-1)*t-1) % (p-1)+1
            assert Y**t*q+1 > p
            assert (pow(Y, t, p)*pow(q, first, p)+1) % p == 0
    print("Exact layer and periodicity checks passed.")
