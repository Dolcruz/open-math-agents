"""An admissible six-linear-form example for three consecutive divisors."""

from math import gcd, prod


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def carry_positions(n, p):
    j, power = 1, p
    while power <= 2 * n:
        if 2 * (n % power) >= power:
            yield j
        j, power = j + 1, power * p


M, T0 = 840, 61391
shifts = (-41, -29, -1, 1, 29, 41)
hs = (56, 740, 48, 70, 126, 150)
primes = tuple((T0 - s) // h for s, h in zip(shifts, hs))
assert all(T0 - s == h * p for s, h, p in zip(shifts, hs, primes))
assert primes == (1097, 83, 1279, 877, 487, 409)
assert all(factors(p) == {p: 1} for p in primes)
assert len(set(primes)) == len(primes)
n0, rem = divmod(T0**2 - 1, M)
assert (n0, rem) == (4486732, 0)
assert [s * s for s in (1, 29, 41)] == [1 + M * i for i in range(3)]
fixed, rem = divmod(prod(hs), M**3)
assert rem == 0 and fixed == 4440
assert fixed * prod(primes) == prod(n0 - i for i in range(3))
assert all(len(list(carry_positions(n0, p))) >= e for p, e in factors(fixed * prod(primes)).items())

# K freezes the units of every normalized linear form at its fixed primes.
# It also fixes the seed's first needed carry positions for the fixed factor.
fixed_cuts = {}
precision = {}
for p in factors(M * prod(hs)):
    precision[p] = max(factors(h).get(p, 0) for h in hs) + 1
    e = factors(fixed).get(p, 0)
    if e:
        cuts = list(carry_positions(n0, p))[:e]
        assert len(cuts) == e
        fixed_cuts[p] = cuts
        precision[p] = max(precision[p], factors(M).get(p, 0) + max(cuts))
K = prod(p**a for p, a in precision.items())
assert K % M == 0 and all(K % h == 0 for h in hs)
assert all(gcd(K, p) == 1 for p in primes)
assert all(K % p == 0 for p in (2, 3, 5))

# Outside K, at most six residue classes are forbidden modulo a prime > 6.
# For T = T0 + Kz, set p = (T-s)/h. Then
# M*n = h^2*p^2 + 2*s*T - s^2 - 1.
# If T >= threshold, 2*41*T + 41^2+1 <= 83*T < ((T-41)/740)^2 <= p^2.
threshold = 200_000_000
assert threshold >= 41**2 + 1 and threshold >= 410
assert 81 * threshold > 100 * 83 * max(hs)**2
assert all(M // 2 < h**2 % M < M for h in hs)
assert max(shifts) - min(shifts) < min(primes)
print("n =", n0, "fixed =", fixed, "moving primes =", primes)
print("phase numerators over 840 =", [h*h % M for h in hs])
print("fixed carry positions =", fixed_cuts)
print("T =", T0, "+", K, "*z")
