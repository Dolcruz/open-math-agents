"""Least-prime bounds with one specified repeated odd prime of unrestricted exponent."""

from fractions import Fraction
from functools import cache
from itertools import combinations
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


def check(z, exponent=4, fixed=False, bits=128, binary_fixed=False):
    upper = Fraction(2*z**exponent, z**exponent+1) if fixed else Fraction(2)
    lower = Fraction(2*z**exponent, z**exponent+1) * Fraction(2**bits,2**bits+1)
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

    def visit(X, R, free):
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
        J = max(3, X[-1]+1 if X else 3, floor)
        if R >= lower:
            raise ArithmeticError(('prefix meets tolerance', z, exponent, X, stats))
        t = len(free)

        def closes(n):
            if n < 5:
                return False
            W = smooth_loss(n)
            return (W < 1 and R*Fraction(n+1,n-1)**t*Fraction(n+1,n-3) < lower*(1-W))

        if closes(J):
            return
        B = max(5,2*J)
        while not closes(B):
            B *= 2
        stats['largest_cutoff'] = max(stats['largest_cutoff'],B)
        for k in range(t+1):
            for group in combinations(free,k):
                d = prod(group)
                while 2*d <= B:
                    v = d << max(1,(J//d).bit_length())
                    while v <= B:
                        p = v-1
                        if p >= J and p != z and possible_prime(p):
                            if closes(p):
                                break
                            rest = tuple(c for c in free if c not in group)+(p,)
                            visit(X+(p,), R*Fraction(p+1,p), rest)
                        v *= 2
                    d *= z
    visit((), Fraction(1), ())
    return stats
