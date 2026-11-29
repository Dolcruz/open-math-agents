"""Exact arithmetic for the four divisor layers 1, p, q, pq, for q >= 53."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from flint import fmpq
from unitary_eleven_mixed_layer import check as forest
from unitary_eleven_odd_seeds import small_exponent


upper = F(6561,4096)
error = F(1,2**50)
small = (3,5,7,11,13)
# Abundance of the descendants of Phi_(2p)(2) and their total cost in threes.
fixed = {3:(F(1),1),5:(F(12,11),1),7:(F(48,43),1),
         11:(F(864,683),3),13:(F(3456,2731),3)}


def center(scale,h):
    c = scale*3**h
    while c < 1/(1+error):
        c *= 2
    while c/2 >= 1/(1+error):
        c /= 2
    if c < upper/(1-error):
        return c


def allocations(p):
    initial,cost = fixed[p]
    remaining = 7-cost
    rows = []
    for h,i in product(range(1,remaining),repeat=2):
        if h+i>remaining:
            continue
        cs = [center(F(3,2),h),center(F(2,3)*(1+F(1,2**p)),i)]
        if None in cs or initial*prod(cs)*(1-error)**2>=upper:
            continue
        if h==1 or i==1:
            c = cs[0] if h==1 else cs[1]
            assert c in (F(9,8),1+F(1,2**p))
            why = "one-three component"
        else:
            assert p in (3,5,7) and h==i==3 and h+i==remaining
            assert all(c==F(81,64) or c*(1+error)<F(6,5) for c in cs)
            why = "component containing five"
        rows.append((h,i,why))
    return rows


def two_large_primes():
    rows = []
    for h,i,j in product(range(1,8),repeat=3):
        if h+i+j>7:
            continue
        # For both indices at least 53, the pair scale differs from 2/3
        # by less than error, since (1+2^-53)^2 < 1+2^-50.
        cs=[center(F(3,2),h),center(F(3,2),i),center(F(2,3),j)]
        if None in cs or prod(cs)*(1-error)**3 >= upper:
            continue
        if min(h,i)==1:
            continue
        assert (h,i,j)==(3,3,1)
        assert cs==[F(81,64),F(81,64),F(1)]
        rows.append((h,i,j))
    return rows


def check():
    assert (1+F(1,2**53))**2 < 1+error
    print("two primes at least 53",two_large_primes())
    for p in small:
        print("allocations",p,allocations(p))
        r=forest(1,48,target=fmpq(2**p+1,2**p),available=())
        print("one-three component",p,r)
    print("component after removing five",forest(2,48,target=fmpq(135,128),available=(5,)))
    bad = [17,19,23,29,31,37,41,43,47,25,27,49,121,169]
    bad.extend(p*q for p,q in combinations(small,2))
    for d in bad:
        result=small_exponent(d)
        assert result[0]=="collision"
        print("excluded odd multiples",d,result)
    for a in (1,3,5,7,9,11,13):
        print("remaining exponent",a,small_exponent(a))


if __name__ == "__main__":
    check()
