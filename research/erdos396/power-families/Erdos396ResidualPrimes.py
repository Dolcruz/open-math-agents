"""Exact carry counts and CRT optimization for four consecutive sextic values."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod


M, W = 120*240**3, 18269
MODULI = (2**15, 3**4, 5**4)
FACTORS = [(0,-v) for v in (5161,4921,1801,4201,6121,3001,2761)]
FACTORS += [(120,3359),(-120,3359),(30,-3631),(-30,-3631)]
EXPECTED = [0,0,Q(1,4),0,Q(1,4),Q(1,4),0,0,Q(1,4),0,Q(1,4)]


def polynomial(t):
    v = t*t-3961
    return v**3-61*240**2*v+180*240**3


def quotient(a, b, t):
    return t*t-2*a*t-3*3961+3*a*a-2*b


def correction_signs(a, b):
    lead2 = -4*a**3+6*a*b+6*3961*a if a else 3*(b+3961)**2-61*240**2
    lead3 = -3*a if a else -3*(3961+b)
    assert lead2 and lead3
    return lead2 > 0, lead3 > 0


def passes(h, m, positive):
    return 2*h > m or (2*h == m and positive) or (h == 0 and not positive)


@lru_cache(None)
def unit_powers(m):
    # e is the inverse of the prime class. Inversion permutes the units.
    return [(e*e % m, e**3 % m) for e in range(m) if gcd(e,m) == 1]


@lru_cache(None)
def weight(h2, h3, signs):
    common = gcd(M,gcd(h2,h3))
    m, u, v = M//common, h2//common, h3//common
    units = unit_powers(m)
    return Q(sum(not(passes(i*u%m,m,signs[0]) or passes(j*v%m,m,signs[1]))
                 for i,j in units), len(units))


def chosen_progression():
    ans = []
    for a,b in FACTORS:
        f = W*W+a*W+b
        h2, h3 = f*f*quotient(a,b,W)%M, f**3%M
        ans.append(weight(h2,h3,correction_signs(a,b)))
        # The normalized quadratic is integral, is a unit at 2,3,5, and
        # has constant residue modulo the character modulus used in the sieve.
        oddpart = f
        for p in (2,3,5):
            while oddpart%p == 0:
                oddpart //= p
        d = f//oddpart
        q = M//gcd(M,gcd(h2,h3))
        assert M*M%(30*d) == 0 and M*(2*W+a)%(30*d) == 0
        assert M*M%(q*d) == 0 and M*(2*W+a)%(q*d) == 0
        assert gcd(oddpart,30*q) == 1
    assert ans == EXPECTED
    return sum(ans)


def local_types(m):
    types, admissible = set(), 0
    for w in range(m):
        if (w*w-3961)%gcd(240,m) or polynomial(w)%m:
            continue
        admissible += 1
        row = []
        for a,b in FACTORS:
            d = gcd(w*w+a*w+b, m)
            row.append((d*d*quotient(a,b,w)%m, d**3%m))
        types.add(tuple(row))
    return types,admissible


def optimizer():
    data = [local_types(m) for m in MODULI]
    assert [n for _,n in data] == [5120,54,150]
    assert [len(t) for t,_ in data] == [160,6,6]
    coeff = [M//m*pow(M//m,-1,m) for m in MODULI]

    @lru_cache(None)
    def combine(local,i):
        h2,h3 = (sum(k*v for k,v in zip(coeff,coords))%M for coords in zip(*local))
        return weight(h2,h3,correction_signs(*FACTORS[i]))

    totals, row_masks, counts = [], set(), []
    rows = (0,0,0,1,3,3,3,1,1,2,2)
    for states in product(*(t for t,_ in data)):
        weights = [combine(coords,i) for i,coords in enumerate(zip(*states))]
        totals.append(sum(weights))
        counts.append(sum(value>0 for value in weights))
        row_masks.add(tuple(sorted({r for r,v in zip(rows,weights) if v})))
    assert min(totals) == Q(5,4) and totals.count(Q(5,4)) == 16
    assert min(counts)==4 and row_masks=={(0,2,3),(0,1,2,3)}
    return min(totals)


def log_upper(x):
    z = (x-1)/(x+1)
    return 2*(sum(z**i/i for i in (1,3,5,7,9)) + z**11/(11*(1-z*z)))


def linear_survival(root):
    """Fraction of units with no carry in the first d stabilized positions."""
    s = 1 if root == 61 else -1
    c = [2*M,-s*407577600,-14057280,s*1640168,43932,s*366,1]
    assert all(polynomial(root+v)==sum(a*v**i for i,a in enumerate(c)) for v in range(7))
    phases = [Q(sum(c[k]*(W-root)**k for k in range(j,7)),M)%1 for j in range(2,7)]
    m = lcm(*(x.denominator for x in phases))
    counts = [0]*6
    for e in range(m):
        if gcd(e,m)!=1:
            continue
        counts[0] += 1
        for j,z in enumerate(phases,2):
            h = z.numerator*pow(e,j,z.denominator)%z.denominator
            if passes(h,z.denominator,c[j-1]>0):
                break
            counts[j-1] += 1
    return [Q(c,counts[0]) for c in counts]


def small_prime_loss():
    c, d = linear_survival(61), linear_survival(-61)
    cuts = sorted({Q(6,k) for k in range(6,41)} | {Q(m,m+1) for m in range(1,6)})
    out = Q(13,2**38)
    for a,b in zip(cuts,cuts[1:]):
        u = (a+b)/2
        high = int(6/u)-6
        general = {m for m in range(1,6) if u<Q(m,m+1)}
        fixed = 5-len(general)
        cost = Q(7,2**(high+len(general|{1,3,5})))+Q(4,2**(high+5))
        cost += (c[fixed]+d[fixed])/2**(high+len(general))
        out += cost*log_upper(b/a)
    assert out < Q(24977,100000)
    return out


def check_isolated_inputs():
    # Match each Lean endpoint to its quadratic and the two stabilized cuts.
    examples = [(2,95,410643990064736947), (4,124,123983117338145383),
                (5,1926,1149554450444516887747), (8,771799,145321297162199437135084373),
                (10,12,2201510321014587137)]
    for i,k,p in examples:
        a,b = FACTORS[i]
        t = W+M*k
        P = polynomial(t)
        n,rem = divmod(P,M)
        assert rem==0
        f = t*t+a*t+b
        assert f%p==0 and f%(p*p)!=0 and 2*n<p**4
        r2,r3 = P-f*f*quotient(a,b,t), P-f**3
        assert (r2>0,r3>0)==correction_signs(a,b)
        assert 2*abs(r2)<p**2 and 2*abs(r3)<p**3
        assert all(2*(n%(p**j))<p**j for j in (1,2,3))


if __name__ == '__main__':
    assert prod(MODULI)==M and polynomial(W)%M==0
    c, minimum, small = chosen_progression(), optimizer(), small_prime_loss()
    check_isolated_inputs()
    print("Chosen and minimum large-prime weights", c, minimum)
    print("Small-prime upper loss", float(small))
    for beta, lower in ((Q(7,4),Q(3,100)),(Q(9,5),Q(19,100)),(Q(4353,2500),Q(1,1000))):
        margin = 1-small-2*c*log_upper(1/(beta-1))
        assert margin > lower
        print("Prime exponent relative to N",beta/6,"lower density exceeds",lower)
