"""Exact Kummer checks for balanced semiprime parameters and a powered window."""

from collections import Counter
from fractions import Fraction
from math import isqrt, prod, sqrt


def primes_upto(n):
    sieve = bytearray(b"\1") * (n + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p)//p + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def positions(n, p):
    j, power = 1, p
    while power <= 2*n:
        if 2*(n % power) >= power:
            yield j
        j, power = j + 1, power*p


def test_pairs(x):
    primes = [p for p in primes_upto(2*x) if p >= x]
    counts, examples = Counter(), {}
    either, total = 0, 0
    for k, p in enumerate(primes):
        for q in primes[k+1:]:
            if (p*q) % 6 != 1:
                continue
            n = p*q*(35*p*q + 1)//6
            assert 840*n == (70*p*q+1)**2 - 1
            pc, qc = set(positions(n,p)), set(positions(n,q))
            assert 2 not in pc and 2 in qc
            assert (pc | qc) <= {2,3,4}
            total += 1
            either += bool(pc and qc)
            if 35*q*q < 36*p*p:
                # Exclude a finite endpoint effect by checking the exact cuts.
                assert 4 in pc and 4 in qc
                key = (len(pc),len(qc))
                counts[key] += 1
                examples.setdefault(key,(p,q,n))
    return counts, examples, (either,total)


def limiting_pair_fraction():
    # The antiderivative of the ratio density is -4/u-u.
    alpha = Fraction(35,6)
    mass = 0.0
    for m in range(24):
        a2 = max(Fraction(1), (m+Fraction(1,2))/alpha)
        b2 = min(Fraction(4), (m+1)/alpha)
        if a2 < b2:
            a, b = sqrt(a2), sqrt(b2)
            mass += (4/a+a) - (4/b+b)
    return (1+mass)/2


def powered_witness():
    pset = (37,53,67,71)
    n = (51435*prod(pset))**2
    fac = {2:6,3:8,5:2,7:1,13:1,19:1,37:2,41:1,47:1,53:2,67:2,
           71:2,127:2,241:1,457:1,2389:1,8543:1,16903:1,27919:1,
           42463:1,328639:1,16790671:1}
    trial = primes_upto(isqrt(max(fac)))
    assert all(all(p % q for q in trial if q*q <= p) for p in fac)
    assert prod(p**e for p,e in fac.items()) == n*(n-1)*(n-2)
    assert all(len(list(positions(n,p))) >= 2*e for p,e in fac.items())
    assert all(len(set(positions(n,p)) & set(range(3,8))) >= 4 for p in pset)
    return n


if __name__ == "__main__":
    print("Three consecutive rows squared at n =", powered_witness())
    print("Asymptotic fraction paying both primes once:", limiting_pair_fraction())
    for x in (1024,4096,16384):
        counts, examples, sample = test_pairs(x)
        print("X =",x,"narrow-sector valuations =",sorted(counts.items()),
              "both paid on the full sector =",sample)
        if x == 1024:
            print("Witnesses (p,q,n):",sorted(examples.items()))
