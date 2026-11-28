"""Reconstruct all candidates in the finite exponent window by certified factorization."""

from collections import deque
from functools import cache
from itertools import count
from math import gcd, prod
from sympy import factorint


@cache
def certified_prime(p):
    if p == 2:
        return True
    if p < 2 or p % 2 == 0:
        return False
    factors = checked_factors(p - 1)
    # Lucas's primality criterion. All orders divide p-1, and for each
    # prime q dividing p-1, a witness forces its full q-part into the order
    # modulo every prime divisor of p.
    for q in factors:
        for a in count(2):
            if a == p:
                return False
            if pow(a, p - 1, p) == 1 and gcd(pow(a, (p - 1) // q, p) - 1, p) == 1:
                break
    return True


@cache
def checked_factors(n):
    factors = {int(q): int(e) for q, e in factorint(n).items()}
    assert all(e > 0 and certified_prime(q) for q, e in factors.items())
    assert prod(q**e for q, e in factors.items()) == n
    return factors


def reconstruct(m):
    pending = deque([2**m + 1, 626])
    seen = set()
    fives = 0
    while pending:
        for p, e in checked_factors(pending.popleft()).items():
            if p == 2:
                continue
            if p == 5:
                fives += e
                if fives > 4:
                    return None
            elif e > 1 or p in seen:
                return None
            else:
                seen.add(p)
                pending.append(p + 1)
    n = 2**m * 625 * prod(seen)
    if fives == 4 and (2**m + 1) * 626 * prod(p + 1 for p in seen) == 2*n:
        return n, sorted(seen)
    return None


if __name__ == "__main__":
    for m in range(2, 128, 4):
        candidate = reconstruct(m)
        if candidate:
            print(m, *candidate)
