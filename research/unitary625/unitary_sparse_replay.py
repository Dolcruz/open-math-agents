"""Independent fixed-precision-free replay of the sparse-prime classification."""

from fractions import Fraction
from math import isqrt, prod


def sieve(limit):
    flags = bytearray([1])*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(2, limit+1) if flags[p]]


def replay():
    D = 2**39
    primes = sieve(isqrt(2*D))
    target = Fraction(2*(D-3), D)
    todo = [()]
    visited = largest_cutoff = largest_prefix = 0
    while todo:
        X = todo.pop()
        visited += 1
        largest_prefix = max(largest_prefix, len(X))
        R = prod((Fraction(p+1, p) for p in X), start=Fraction(1))
        if R >= 2:
            continue
        floor = max(3, X[-1]+1 if X else 3, int(R/(2-R))+1)
        free = [c for c in X if all((p+1) % c for p in X)]

        def closes(n):
            return n >= 5 and R * Fraction(n+1,n-1)**len(free)*Fraction(n+1,n-3) < target

        if closes(floor):
            continue
        a, b = max(4, floor-1), 2*D-1
        assert a < b and closes(b)
        while b-a > 1:
            mid = (a+b)//2
            if closes(mid):
                b = mid
            else:
                a = mid
        largest_cutoff = max(largest_cutoff,b)
        products = [1]
        for c in free:
            products += [c*d for d in products if 2*c*d <= b]
        candidates = set()
        for d in products:
            even = 2*d
            while even <= b:
                if even-1 >= floor:
                    candidates.add(even-1)
                even *= 2
        for p in sorted(candidates, reverse=True):
            for divisor in primes:
                if divisor*divisor > p:
                    break
                if p % divisor == 0:
                    break
            else:
                divisor = isqrt(p)+1
            if divisor*divisor > p:
                todo.append(X+(p,))
    return visited, largest_cutoff, largest_prefix


if __name__ == '__main__':
    print(replay())
