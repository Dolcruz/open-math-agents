"""Exact numerical checks for the 607 branch of the unitary-perfect problem."""

from fractions import Fraction as F
from itertools import combinations
from math import prod

from unitary625_small import checked_factors
from unitary_607_certificates import FACTORS


def verify():
    core = (65537,) + FACTORS
    small = (3, 5, 7, 19, 31, 223, 607)
    assert 2*prod(FACTORS) == 65537**16 + 1
    assert all(checked_factors(p) == {p: 1} for p in core)
    assert [(p+1) % q for p,q in zip(core[3:], (23,131,3))] == [0,0,0]
    assert (58689313+1) % 4339 == 0 and (4339+1) % 5 == 0
    assert F(4340,4339-2-6) > F(2101,2097)

    y = prod(1+F(5,p) for p in core)
    core_mass = sum(F(1,p) for p in core)
    lo = (1-y/F(5001,5000))/5
    hi = F(4,2097*10)-core_mass
    assert lo > F(1,41000) and 5706*hi < 1
    assert all(checked_factors(p) == {p:1} for p in small)
    used = {p for p in small if any((q+1)%p == 0 for q in small)}
    assert set(small)-used == {31,223,607}
    new = set()
    for n in range(4):
        for g in combinations(sorted(set(small)-used),n):
            v = 2*prod(g)
            while v <= 5707:
                q = v-1
                if q >= 2100 and checked_factors(q) == {q:1}:
                    new.add(q)
                v *= 2
    assert new == {3967} and 2*3967-1 > 5706
    blocked = {3,5,17,23,97,113,131,593,4339}
    assert blocked.isdisjoint({31,223,607,3967})
    exponents = []
    for p, witnesses in zip(core, ((), (3,), (4339,5,17), (23,5,113,17),
                                  (131,5), (3,5,97,593))):
        for t,q in enumerate(witnesses):
            assert q in blocked and checked_factors(q) == {q:1}
            assert pow(p,2**t,q) == q-1
        exponents.append(2**len(witnesses))
    exponents[0] = 16
    divisor = 2**48 * prod(small) * prod(p**e for p,e in zip(core,exponents))
    assert divisor > 10**960
    return core, exponents, lo, hi, divisor


if __name__ == "__main__":
    c,e,lo,hi,d = verify()
    print("Required prime powers:", list(zip(c,e)))
    print("Residual reciprocal sum interval:", float(lo), float(hi))
    print("Forced divisor has", len(str(d)), "decimal digits.")
