"""Exact arithmetic for the cubic carry-density bounds and the four-row example."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, gcd, isqrt, prod


M, W = 120, 83
ROWS = ((3, 5, -8), (0, -7, 7), (-3, -5, 8))


def numerator(t):
    return t**3 - 49*t + 120


def carry_types(root):
    """Joint stabilized bits at p^2 and p^3, for every reduced class of p."""
    delta = W-root
    types = Counter()
    for residue in range(1, M):
        if gcd(residue, M) != 1:
            continue
        bits = []
        for j, high, sign in ((2, delta**2*(W+2*root), 3*root**2-49),
                              (3, delta**3, 3*root if root else -49)):
            h = high*pow(residue, -j, M) % M
            bits.append(2*h > M or (2*h == M and sign > 0) or (h == 0 and sign < 0))
        # Independent evaluation at large p with positive, fixed cofactor.
        p = M*10**22 + residue
        t = root+p*(M+(delta*pow(residue, -1, M) % M))
        n, rem = divmod(numerator(t), M)
        assert t % M == W and rem == 0
        assert bits == [2*(n % (p**j)) >= p**j for j in (2, 3)]
        types[tuple(bits)] += 1
    assert sum(types.values()) == 32
    return types


def upper_log(ratio):
    z = (ratio-1)/(ratio+1)
    return 2*(sum(z**i/i for i in (1, 3, 5, 7, 9)) + z**11/(11*(1-z*z)))


def density_loss(weight_middle):
    cuts = sorted({Q(3, k) for k in range(3, 41)} | {Q(1, 3), Q(1, 2), Q(2, 3)})
    loss = Q(9, 2**38)  # k >= 40, at most two carries requested
    for row, roots in enumerate(ROWS):
        demand = 1 + int(row == 1 and weight_middle)
        for root in roots:
            types = carry_types(root)
            for a, b in zip(cuts, cuts[1:]):
                u = (a+b)/2
                fixed2 = u > Q(1, 2)
                fixed3 = u > (Q(1, 3) if root == 0 else Q(2, 3))
                free = int(3/u)-1-int(fixed2)-int(fixed3)
                bad = 0
                for (c2, c3), count in types.items():
                    needed = demand-int(fixed2 and c2)-int(fixed3 and c3)
                    bad += count*sum(comb(free, i) for i in range(min(free+1, needed)))
                loss += Q(bad, 32*2**free)*upper_log(b/a)
    return loss


def sextic_loss(double_outer):
    scale = 120*240**3
    # Coefficients of the numerator, in increasing order.
    h = 3961
    coeff = [-h**3+61*240**2*h+180*240**3, 0, 3*h*h-61*240**2, 0, -3*h, 0, 1]
    # Row, linear coefficient, constant coefficient of a monic quadratic.
    quadratics = [(0, 0, -d) for d in (5161, 4921, 1801)]
    quadratics += [(1, 0, -4201), (1,-120,3359), (1,120,3359),
                   (2,-30,-3631), (2,30,-3631)]
    quadratics += [(3, 0, -d) for d in (6121,3001,2761)]
    groups = Counter()
    for row, lin, con in quadratics:
        disc = lin**2-4*con
        assert disc > 0 and isqrt(disc)**2 != disc
        irr = []
        for m in range(1,6):
            b, a = 0, 0
            for k in reversed(range(m,7)):
                a,b = b-a*lin, coeff[k]*comb(k,m)-a*con
            assert (a,b) != (0,0)
            if a:
                irr.append(m)
        assert irr == ([1,3,5] if lin == 0 else [1,2,3,4,5])
        groups[tuple(irr), 1+int(double_outer and row in (0,3))] += 1
    # At t=61 mod scale the root +61 always gives cut two above u=1/2.
    # At -61 the second and third cuts use a common modulus 144000.
    fixed = Counter()
    for root in (61,-61):
        taylor = [sum(coeff[k]*comb(k,m)*root**(k-m) for k in range(m,7)) for m in range(7)]
        assert all(taylor[1:])
        phases = [Q(sum(taylor[k]*(61-root)**k for k in range(j,7)),scale)%1 for j in (2,3)]
        modulus = max(z.denominator for z in phases)
        assert all(modulus % z.denominator == 0 for z in phases)
        classes = Counter()
        for p in range(modulus):
            if gcd(p,modulus) != 1:
                continue
            bits = []
            for j,z in zip((2,3),phases):
                q = z.denominator
                h = z.numerator*pow(p,-j,q) % q
                bits.append(2*h>q or (2*h==q and taylor[j-1]>0) or (h==0 and taylor[j-1]<0))
            classes[tuple(bits)] += 1
        for bits,count in classes.items():
            fixed[bits] += Q(count,sum(classes.values()))
    cuts = sorted({Q(6,k) for k in range(6,41)} | {Q(m,m+1) for m in range(1,6)})
    loss = Q(13,2**38)
    for a,b in zip(cuts,cuts[1:]):
        u = (a+b)/2
        high = int(6/u)-6
        general = {m for m in range(1,6) if u < Q(m,m+1)}
        cost = Q(0)
        for (irr,power),count in groups.items():
            free = high+len(general.union(irr))
            cost += Q(count*sum(comb(free,j) for j in range(min(free+1,power))),2**free)
        for (c2,c3),weight in fixed.items():
            if (1 not in general and c2) or (2 not in general and c3):
                continue
            cost += weight/2**(high+len(general))
        loss += cost*upper_log(b/a)
    return loss


def finite_witness():
    t = 159869
    x, rem = divmod(t*t-3961, 240)
    assert rem == 0
    n, rem = divmod(x**3-61*x+180, 120)
    assert rem == 0 and n == 10063994188654570658760
    factors = {2:4, 3:3, 5:1, 7:2, 11:1, 17:1, 29:1, 47:1, 59:1, 89:1, 167:1,
               191:1, 199:1, 227:1, 229:1, 277:1, 283:1, 1301:1, 1777:1, 2063:1,
               2389:1, 4861:1, 7297:1, 9613:1, 23269:1, 40927:1, 70853:1,
               376297:1, 3132119:1, 9061453:1}
    assert prod(p**e for p,e in factors.items()) == prod(n-i for i in range(4))
    for p,e in factors.items():
        assert all(p % q for q in range(2, isqrt(p)+1))
        for endpoint, power in ((n, 2), (n-4, 3)):
            a, b, value = 2*endpoint, endpoint, 0
            while a:
                a //= p
                b //= p
                value += a-2*b
            assert value >= e*power
    return n


if __name__ == '__main__':
    simple, weighted = density_loss(False), density_loss(True)
    assert simple < Q(299634, 10**6) and weighted < Q(942791, 10**6)
    print("Upper failure bounds", float(simple), float(weighted))
    ordinary, outer = sextic_loss(False), sextic_loss(True)
    assert ordinary < Q(280052, 10**6) and outer < Q(897248, 10**6)
    print("Four-row small-prime failure bounds", float(ordinary), float(outer))
    print("Verified four-row square and cube at", finite_witness())
