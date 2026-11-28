"""A finite sieve for paths ending at 2^i z^j-1, with a summed geometric remainder."""

from fractions import Fraction
from unitary_single_paths import possible_prime


def leaf_budget(z):
    allowed = 1-Fraction(2097,2101)*(1+Fraction(1,z*z))
    ceiling = 2*z
    while True:
        d = z
        retained = Fraction(0)
        rest = Fraction(0)
        while 2*d <= ceiling:
            v = 2*d
            while v <= ceiling:
                if possible_prime(v-1):
                    retained += Fraction(2,v)
                v *= 2
            rest += Fraction(4,v)
            d *= z
        rest += Fraction(2*z,d*(z-1))
        if retained+rest <= allowed:
            return True, ceiling
        if retained > allowed:
            return False, ceiling
        ceiling *= 2
