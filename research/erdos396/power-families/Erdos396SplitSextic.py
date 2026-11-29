"""Exact finite density bound for the split sextic, using the Python standard library."""

from fractions import Fraction
from math import comb, gcd, prod


MODULUS = 100800
RESIDUE = 76966
COEFFICIENTS = (-8100, 0, 8281, 0, -182, 0, 1)
ROOTS = (-11, -10, -9, -6, -5, -1, 1, 5, 6, 9, 10, 11)


def numerator(t):
    return (t*t - 1) * (t*t - 81) * (t*t - 100)


def modular_counts():
    """Rows d=1,...,6 count zero and one deterministic carries over all roots and units."""
    totals = [[0, 0] for _ in range(7)]
    units = [p for p in range(1, MODULUS) if gcd(p, MODULUS) == 1]
    inverse_powers = [[pow(p, -j, MODULUS) for j in range(2, 7)] for p in units]
    for root in ROOTS:
        taylor = [sum(comb(k, i) * COEFFICIENTS[k] * root**(k-i)
                      for k in range(i, 7)) for i in range(7)]
        assert taylor[0] in (0, MODULUS) and all(taylor[1:])
        delta = RESIDUE - root
        high = [sum(taylor[k] * delta**k for k in range(j, 7)) % MODULUS
                for j in range(2, 7)]
        totals[1][0] += len(units)
        for p_class, inverses in zip(units, inverse_powers):
            count = 0
            # Independent exact check in the range where all five phases have stabilized.
            # t grows proportionally to p, with fixed positive (t-root)/p.
            p = MODULUS * 10**38 + p_class
            cofactor = delta * pow(p_class, -1, MODULUS) % MODULUS + MODULUS
            t = root + p*cofactor
            assert t % MODULUS == RESIDUE
            endpoint = numerator(t) // MODULUS
            power = p
            for j, inverse in enumerate(inverses, start=2):
                power *= p
                z = inverse * high[j-2] % MODULUS
                above = 2*z > MODULUS or (2*z == MODULUS and taylor[j-1] > 0)
                carry = above or (z == 0 and taylor[j-1] < 0)
                assert carry == (2*(endpoint % power) >= power)
                count += int(carry)
                if count < 2:
                    totals[j][count] += 1
    return len(units), totals


def upper_log(x):
    """Rational upper bound from the positive series for 2 atanh((x-1)/(x+1))."""
    z = (x-1)/(x+1)
    return 2*(sum(z**j/j for j in (1, 3, 5, 7, 9)) +
              z**11/(11*(1-z*z)))


def density():
    units, totals = modular_counts()
    cuts = {Fraction(6,k) for k in range(6,25)}
    cuts.update(Fraction(j-1,j) for j in range(2,7))
    bounds = sorted(cuts)
    loss = Fraction(12, 2**22)  # k >= 24, log(1+1/k) < 1/k
    for a,b in zip(bounds,bounds[1:]):
        u = (a+b)/2
        d = min(6, int(1/(1-u)))
        free = int(6/u)-d
        zero, one = totals[d]
        loss += Fraction((1+free)*zero+one, units*2**free) * upper_log(b/a)
    assert loss < Fraction(49012,100000)
    print('units', units, 'zero/one counts by d', totals[1:])
    print('upper failure bound', float(loss), 'certified < 0.49012')


def finite_witness():
    n, remainder = divmod(numerator(RESIDUE), MODULUS)
    assert remainder == 0 and n == 2062210306839181696440595
    assert numerator(RESIDUE)-MODULUS == prod(RESIDUE**2-r*r for r in (5,6,11))
    factors = [(2,1),(3,2),(5,1),(11,3),(13,1),(17,1),(37,1),(41,1),(53,1),
               (283,1),(733,1),(1877,1),(2749,1),(2851,1),(3079,1),(6997,1),
               (15391,1),(25657,1),(76961,1)]
    assert prod(p**e for p,e in factors) == n*(n-1)
    for p,e in factors:
        for endpoint,exponent in ((n,2),(n-2,3)):
            quotient = endpoint
            doubled = 2*endpoint
            valuation = 0
            while doubled:
                quotient //= p
                doubled //= p
                valuation += doubled-2*quotient
            assert valuation >= e*exponent
    print('square and cube witness', n)


if __name__ == '__main__':
    finite_witness()
    density()

