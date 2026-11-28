"""Replay the admissible four-offset construction with standard Python."""
from fractions import Fraction
from math import factorial, gcd, isqrt

delta = 3419201986200
roots = (809729, 2018629, 2737529)
discriminant = 10913267012041
modulus = 2431 * factorial(18)
step = modulus * delta
base = 2603097435958036965610577208396
divisors = ((2314494,1477300), (2951914,2316600),
            (2956338,3469700), (3928925,3481056))


def evaluate(k):
    z = base + step*k
    y = z*z+z-discriminant
    num = y*y-roots[0]**2
    assert num % delta == 0
    endpoint_plus_one = 1+num//delta
    assert endpoint_plus_one % modulus == 0
    numerators = [(y-s,y+s) for s in roots]
    numerators.append((z*z-discriminant,(z+1)**2-discriminant))
    result = []
    for c, ((a,b),(d,e)) in enumerate(zip(numerators,divisors),1):
        assert d*e == c*delta and a%d == b%e == 0
        result.extend((a//d,b//e))
        assert endpoint_plus_one == c*(result[-2]*result[-1]+1)
    return endpoint_plus_one,result


def verify():
    assert [s*s-roots[0]**2 for s in roots] == [0,delta,2*delta]
    assert discriminant == roots[0]**2+3*delta
    samples = [evaluate(k) for k in range(5)]
    polynomials = []
    for j in range(8):
        values = [v[j] for _,v in samples]
        a, rem = divmod(values[2]-2*values[1]+values[0],2)
        b,c = values[1]-values[0]-a, values[0]
        assert rem == 0 and a>0 and gcd(a,gcd(b,c))==1
        assert all(a*k*k+b*k+c == value for k,value in enumerate(values))
        disc = b*b-4*a*c
        assert disc<0 or isqrt(disc)**2!=disc
        polynomials.append((a,b,c))
    for c in range(1,5):
        small,large = sorted((polynomials[2*c-2][0],polynomials[2*c-1][0]))
        ratio = Fraction(large,small)
        assert 1+Fraction(1,2*c) < ratio < 1+Fraction(1,2*c-1)
    # Each primitive quadratic has at most two roots modulo any prime.
    # Primes bigger than 16 cannot be covered by eight such root sets.
    for p in (2,3,5,7,11,13):
        assert any(all((a*k*k+b*k+c)%p for a,b,c in polynomials) for k in range(p))
    # The product identities have degree at most four. Five distinct evaluations
    # certify them as polynomial identities. The endpoint has leading degree four.
    # Its congruence modulo M holds identically since y(k)-y(0) is divisible by M*delta.
    return polynomials


if __name__ == "__main__":
    forms = verify()
    print("Eight primitive irreducible quadratics, four balanced ratios, no fixed prime divisor.")
    for c in range(1,5):
        print(c, forms[2*c-2], forms[2*c-1])
