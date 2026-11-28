"""Least-prime bounds with one specified repeated odd prime of unrestricted exponent."""

from fractions import Fraction
from functools import cache
from math import prod
from sympy import isprime


@cache
def possible_prime(p):
    if isprime(p):
        return True
    d = p-1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in range(2,p):
        v = pow(a,d,p)
        if v == 1 or v == p-1:
            continue
        for _ in range(s-1):
            v = v*v % p
            if v == p-1:
                break
        else:
            return False
    return True


def check(z, exponent=4, fixed=False, bits=128, binary_fixed=False, refined=False,
          initial=(), consumed=(), start=3, extra_upper=1, prime_tail=False):
    upper = Fraction(2*z**exponent, z**exponent+1) if fixed else Fraction(2)
    lower = Fraction(2*z**exponent, z**exponent+1) * Fraction(2**bits,2**bits+1)
    lower /= extra_upper
    if binary_fixed:
        upper *= Fraction(2**bits, 2**bits+1)
    stats = dict(visited=0, longest=0, largest_cutoff=0)

    @cache
    def smooth_loss(n):
        d = z
        total = Fraction(0)
        while 2*d < n+1:
            v = d << max(1, (n//d).bit_length())
            total += Fraction(4,v)
            d *= z
        return total+Fraction(2*z,d*(z-1))

    def visit(X, R, free, floor0):
        stats['visited'] += 1
        stats['longest'] = max(stats['longest'],len(X))
        if binary_fixed and sum(((p+1) & -(p+1)).bit_length()-1 for p in X) > bits:
            return
        if R == upper and fixed and binary_fixed:
            raise ArithmeticError(('exact candidate', z, exponent, bits, X))
        if R >= upper:
            return
        gap_ratio = R/(upper-R)
        floor = int(gap_ratio)+1
        if fixed and binary_fixed and gap_ratio.denominator==1:
            floor = int(gap_ratio)
        J = max(floor0, floor)
        if R >= lower:
            raise ArithmeticError(('prefix meets tolerance', z, exponent, X, stats))
        t = len(free)

        def closes(n):
            if n < 5:
                return False
            W = smooth_loss(n)
            if W < 1 and R*Fraction(n+1,n-1)**t*Fraction(n+1,n-3) < lower*(1-W):
                return True
            if not prime_tail:
                return False
            # On [n,n^2), discard only compositeness witnesses and known vertices.
            # Retain the complete geometric tail for every larger smooth end.
            H = n*n
            loss = smooth_loss(H) + Fraction(4, 1 << H.bit_length())
            d = 1
            while 2*d <= H:
                v = d << max(1,(n//d).bit_length())
                while v <= H:
                    if v-1 != z and v-1 not in X and possible_prime(v-1):
                        loss += Fraction(2,v)
                    v *= 2
                d *= z
            if loss >= 1:
                return False
            closed = tuple(c for c in X if c not in free)
            weight = R
            for c in free:
                stride = 2*c
                q = stride*((n+stride)//stride)-1
                while q < 2*n and (q==z or q in X or not possible_prime(q)
                                    or any((q+1)%a==0 for a in closed)
                                    or any((q+1)%(a*a)==0 for a in free)):
                    q += stride
                weight *= Fraction(q+1,q-1)
            return weight < lower*(1-loss)

        if closes(J):
            return
        B = max(5,2*J)
        while not closes(B):
            B *= 2
        stats['largest_cutoff'] = max(stats['largest_cutoff'],B)
        if refined:
            # A distinct end using an available c must lie on the progression
            # 2c*k-1. Bound its weight by the first admissible member below B.
            # The square and consumed-factor tests follow from simplicity.
            weight = R
            closed = tuple(c for c in X if c not in free)
            for c in free:
                stride = 2*c
                p = stride*((J+stride)//stride)-1
                while p<B and (p==z or any((p+1)%a==0 for a in closed)
                               or any((p+1)%(a*a)==0 for a in free)
                               or not possible_prime(p)):
                    p += stride
                weight *= Fraction(p+1,p-1)
            # For q>=B retain the analytic tails, including every exponent.
            weight *= Fraction(B+1,B-3)/(1-smooth_loss(B))
            d = 1
            while 2*d<=B:
                v = d << max(1,(J//d).bit_length())
                while v<=B:
                    if v-1!=z and possible_prime(v-1):
                        weight *= Fraction(v,v-2)
                    v *= 2
                d *= z
            if weight < lower:
                return
        def groups(index, d, used):
            yield d, used
            for i in range(index,len(free)):
                product = d*free[i]
                if 2*product <= B:
                    yield from groups(i+1, product, used+(free[i],))
        for d, group in groups(0,1,()):
            while 2*d <= B:
                v = d << max(1,(J//d).bit_length())
                while v <= B:
                    p = v-1
                    if p >= J and p != z and p not in initial and possible_prime(p):
                        if closes(p):
                            break
                        rest = tuple(c for c in free if c not in group)+(p,)
                        visit(X+(p,), R*Fraction(p+1,p), rest, p+1)
                    v *= 2
                d *= z
    free = tuple(c for c in initial if c not in consumed and all((p+1)%c for p in initial))
    visit(initial, prod((Fraction(p+1,p) for p in initial),start=Fraction(1)), free, start)
    return stats
