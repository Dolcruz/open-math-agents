"""Verify the six-row sieve data using integer and rational arithmetic."""

from fractions import Fraction
from math import gcd, isqrt


# Primitive factors, in constant-first order, from CurioSAI/parton69
# 05cdea168b2c137b7906e7980103daf930444787, six-unconditional/factors.json.
FACTORS = [
    (1279479, 7046561, 9702000), (11822385851, 65110223640, 89646480000),
    (153583243, 845713320, 1164240000), (393962105, 2170017388, 2988216000),
    (11514739, 63417474, 87318000), (2627327363, 14469297920, 19921440000),
    (76768739, 422793660, 582120000), (788159067, 4340681576, 5976432000),
    (71650823, 394607416, 543312000), (211114036, 1162682565, 1600830000),
    (179127061, 986518540, 1358280000), (337782451, 1860292104, 2561328000),
]
CONDUCTORS = [
    894721, 1352521, 21121, 21121, 30361, 30361,
    1541521, 705721, 1587721, 659521, 617521, 1629721,
]


def value(f, t):
    return f[0] + t * (f[1] + t * f[2])


def source_endpoint(t):
    k = 19404000 * t + 7046561
    x, rem = divmod(k * k - 1123621, -2100)
    assert rem == 0
    n, rem = divmod(x * x - 11881, 9240)
    assert rem == 0
    return n


def log_upper(x):
    assert 0 <= x <= 1
    return sum((-1)**(i-1) * x**i / i for i in range(1, 14))


def main():
    lead = Fraction(19404000**4, 2100**2 * 9240)
    total = Fraction(0)
    for ix, f in enumerate(FACTORS):
        i = ix // 2
        g = FACTORS[ix ^ 1]
        c, b, a = f
        multiple = lead / (a * g[2])
        assert multiple.denominator == 1
        # Five values determine both sides, which have degree at most four.
        assert all(source_endpoint(t)-i == multiple*value(f,t)*value(g,t) for t in range(5))
        assert gcd(value(f,0), gcd(value(f,1), value(f,2))) == 1
        ratio = lead / a**2
        A, B = ratio.numerator, ratio.denominator
        remainder = [B*multiple*y - A*x for x,y in zip(f,g)]
        assert remainder[2] == 0
        last = next(z for z in reversed(remainder) if z)
        sign = 1 if last > 0 else -1
        D = CONDUCTORS[ix]
        disc = b*b - 4*a*c
        assert D > 1 and D % 4 == 1 and all(D%(j*j) for j in range(2,isqrt(D)+1))
        assert disc == D * isqrt(disc//D)**2 and gcd(D,B) == 1
        assert all(gcd(value(f,t), B) == 1 for t in range(B))
        good = 0
        units = 0
        for h in range(B):
            if gcd(h,B) != 1:
                continue
            units += 1
            r = A*h*h % B
            if 2*r > B or (r == 0 and sign < 0) or (2*r == B and sign > 0):
                good += 1
        loss = Fraction(units-good,units)
        total += loss
        print(ix+1, i, D, ratio, sign, units-good, units, loss)
    assert total == Fraction(221,45)

    # Source's six-shift parameter-scale margin, using rational upper bounds on logs.
    tail = sum(Fraction(1,2**j) * log_upper(Fraction(1,j+1)) for j in range(7,28))
    tail += Fraction(1,2**27 * 29)
    eta = 1 - 12*tail - sum(Fraction(weight) * log_upper(step) for weight,step in [
        ('3/16',Fraction(1,7)), ('3/8',Fraction(1,6)),
        ('5/4',Fraction(1,5)), ('5/2',Fraction(1,4)),
    ])
    assert eta > Fraction(11128,100000)
    for inv_delta, threshold, density in [
        (245, Fraction(499,1000), Fraction(71,1000)),
        (99, Fraction(4975,10000), Fraction(11,1000)),
    ]:
        assert 2-Fraction(1,inv_delta) < 4*threshold
        assert eta - 2*total/(inv_delta-1) > density
        print("upper endpoint exponent", threshold, "lower density exceeds", density)


if __name__ == "__main__":
    main()
