"""Exact finite checks for the five consecutive Dickson shifts and their exterior factors."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, prod

from sympy import Poly, Symbol, divisors, factorint, primerange, totient


x = Symbol("x")


@cache
def dickson(n):
    if n == 0:
        return Poly(2, x)
    if n == 1:
        return Poly(x, x)
    k = n // 2
    if n % 2:
        return dickson(k) * dickson(k+1) - Poly(x, x)
    return dickson(k)**2 - 2


def torsion_profile(m, q):
    factors = []
    for d in divisors(m*q):
        if d // gcd(d, m) == q:
            degree = max(1, int(totient(d)) // 2)
            multiplicity = 2 if q in (1, 2) and d > 2 else 1
            factors.append((degree, multiplicity))
    return sorted(factors)


def actual_profile(poly):
    content, factors = poly.factor_list()
    assert content == 1
    return sorted((f.degree(), e) for f, e in factors)


def order_exponent(b):
    # D_j(c) strictly increases in both c>=3 and j>=1.
    j, maximum = 2, 1
    while dickson(j).eval(3) <= b:
        c = 3
        while dickson(j).eval(c) <= b:
            if dickson(j).eval(c) == b:
                maximum = j
            c += 1
        j += 1
    return maximum


def valuations(n, p):
    v, power = 0, p
    while power <= 2*n:
        v += (2*n)//power - 2*(n//power)
        power *= p
    return v


def p_order(value, p):
    assert value > 0
    e = 0
    while value % p == 0:
        value //= p
        e += 1
    return e


def trace_value(m, t):
    if m == 0:
        return 2
    if m == 1:
        return t
    k = m // 2
    u = trace_value(k, t)
    return u*u-2 if m%2 == 0 else u*trace_value(k+1, t)-t


levels = {-2: 2, -1: 3, 0: 4, 1: 6, 2: 1}
for m in (*range(1, 21), 30, 42, 60):
    for level, q in levels.items():
        assert actual_profile(dickson(m)-level) == torsion_profile(m, q)
    for b in range(3, 16):
        unit_power = order_exponent(b)
        step = m // gcd(m, unit_power)
        rows = actual_profile(dickson(m)-b)
        assert all(deg % step == 0 for deg, _ in rows)
        assert (step, 1) in rows
assert [(b, order_exponent(b)) for b in range(3, 16) if order_exponent(b) > 1] == [(7, 2), (14, 2)]

for t in range(3, 18):
    for m in range(1, 13):
        s = trace_value(m, t)
        for r in (5, 7, 11, 25, 35):
            lifted = trace_value(r, s)
            for b in levels:
                for p in primerange(5, 32):
                    if (s-b) % p == 0:
                        change = (2 if abs(b) == 2 else 1)*p_order(r, p)
                        assert p_order(lifted-b, p) == p_order(s-b, p) + change

# At fixed t=3, z^12 is already 1 modulo sufficiently high powers above 2 and 3
# after multiplying the exponent by 6. Recover the scaled permutations directly.
for p, E, a in ((2, 72, 5), (3, 72, 3), (5, 100, 2)):
    initial = 3
    c = p_order(trace_value(1+E, 3)-initial, p)
    modulus = p**a
    values = [trace_value(1+E*k, 3)-initial for k in range(modulus)]
    assert all(value % p**c == 0 for value in values)
    assert {value//p**c % modulus for value in values} == set(range(modulus))

m = 1
for k, p in enumerate(primerange(2, 48), 1):
    m *= p
    if k < 2:
        continue
    mu = 17 * 2**(k-2) - 2
    bound = Fraction(3*totient(m), m)
    if m <= 30030:
        factors = [f for q in levels.values() for f in torsion_profile(m, q)]
        assert sum(e for _, e in factors) == mu
        assert max(deg*e for deg, e in factors) == m*bound
    print(f"primorial through {p}: m={m}, maximum weighted degree/m={bound}, "
          f"lower density >= {1-Fraction(2*mu, m)}")

n = int(dickson(3).eval(53971) + 2)
needed = Counter()
for i in range(6):
    needed.update(factorint(n-i))
assert n == 157210444055700
assert prod(p**e for p, e in needed.items()) == prod(n-i for i in range(6))
assert all(valuations(n, p) >= e for p, e in needed.items())
print(f"D_3(53971)+2 = {n}: six consecutive factors, {len(needed)} primes.")
