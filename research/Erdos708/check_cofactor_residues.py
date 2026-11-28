"""Exact finite checks for cofactor progression bias and residue splitting."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod

from check_smooth_cells import primes_through


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def progression_checks():
    intersections = layers = 0
    examples = {(False, False), (False, True), (True, False), (True, True)}
    for a in range(1,19):
        for step in range(1,22):
            h = gcd(a,step)
            terms = list(range(a,a+12*step,step))
            for modulus in (4,6,12,35):
                for r in {b%modulus for b in terms}:
                    selected = [b for b in terms if b%modulus==r]
                    base = gcd(r,modulus)
                    normalized = [b//base for b in selected]
                    delta = lcm(modulus,step)//base
                    assert normalized == list(range(normalized[0],normalized[0]+len(normalized)*delta,delta))
                    common = h//gcd(h,modulus)
                    assert gcd(normalized[0],delta) == common
                    examples.discard((base>1,common>1))
                    intersections += 1
                    K = len(selected)
                    for p in primes_through(min(max(normalized),19)):
                        e = valuation(common,p)
                        bias = Fraction(0)
                        s = p
                        j = 1
                        while s <= max(normalized):
                            main = Fraction(K,p**max(0,j-e))
                            bias += main-Fraction(K,s)
                            hits = sum(b%s==0 for b in normalized)
                            assert hits <= main+1
                            original_s = s*p**valuation(base,p)
                            assert hits == sum(b%original_s==0 for b in selected)
                            s *= p
                            j += 1
                            layers += 1
                        assert bias <= K*e
    assert not examples
    return intersections,layers


def forbidden_checks():
    cap = 80000
    vertices = [p for p in primes_through(113) if p**3>cap]
    divisors = [4,9,12,25,49,121]
    tail = sum(Fraction(1,d) for d in divisors if d>10)
    original = set()
    relaxed = set()
    class_product = Counter()
    total_span = 0
    for r,q in combinations(vertices,2):
        height = cap//(r*q)
        total_span += height
        forbidden = [d for d in divisors if (q+r+d)%7<5]
        retained = [k for k in range(1,height+1) if all(k%d for d in forbidden)]
        extended = [k for k in range(1,height+1) if all(k%d for d in forbidden if d<=10)]
        assert set(retained)<=set(extended) and len(extended)-len(retained)<=height*tail
        for k in retained:
            b = r*q*k
            assert b not in original
            original.add(b)
            g = gcd(b,36)
            assert gcd(k,36)==g
            class_product[g] += 1
        relaxed.update(r*q*k for k in extended)
    assert original < relaxed and total_span<=cap
    assert len(relaxed)-len(original)<=total_span*tail
    assert prod(original)==prod(b//gcd(b,36) for b in original)*prod(g**n for g,n in class_product.items())
    return len(original),len(relaxed)


if __name__ == "__main__":
    counts,layers = progression_checks()
    n,expanded = forbidden_checks()
    print(f"{counts} normalized progressions; {layers} exact layer comparisons; "
          f"{n} original and {expanded} truncated inputs.")
