"""Recheck the seven-term witness with Python integers and the adjacent Lean certificates."""

from pathlib import Path
from math import prod
import ast
import re


def fibonacci_pair(n):
    if n == 0:
        return 0, 1
    a, b = fibonacci_pair(n // 2)
    c, d = a * (2*b-a), a*a + b*b
    return (d, c+d) if n % 2 else (c, d)


def carry_count(n, p):
    k, carries = p, 0
    while k <= 2*n:
        carries += 2 * (n % k) >= k
        k *= p
    return carries


def verify():
    source = Path(__file__).with_name("Erdos396FibonacciWitness.lean").read_text(encoding="utf8")
    proven = {2, 3, 5, 7, 11, 13}
    for line in source.splitlines():
        m = re.match(r"  certified (\d+) (\d+) (\d+) (\[[\d, ]+\])", line)
        if m is None:
            continue
        p, a = map(int, m.group(1, 2))
        qs = ast.literal_eval(m[4])
        assert set(qs) <= proven
        assert prod(qs) == p-1 and pow(a, p-1, p) == 1
        assert all(pow(a, (p-1)//q, p) != 1 for q in set(qs))
        proven.add(p)
    block = re.search(r"private def factors : List .*? := (\[.*?\])", source, flags=re.S)
    factors = ast.literal_eval(block[1])
    a, b = fibonacci_pair(1330)
    n = 2*b-a+3
    assert n == int(re.search(r"def n : ℕ := (\d+)", source)[1])
    assert len(set(p for p, e in factors)) == len(factors)
    assert all(p in proven and e > 0 for p, e in factors)
    w = prod(n-i for i in range(7))
    assert w == prod(p**e for p, e in factors)
    assert w == 25 * prod(fibonacci_pair(k)[0] for k in (2660,3990,1328,1332))
    assert all(carry_count(n, p) >= e for p, e in factors)
    print(f"index 665, {len(str(n))} endpoint digits, {len(factors)} distinct primes, "
          f"{len(str(factors[-1][0]))} digits in the largest prime")
    print(f"{sum(carry_count(n,p)==e for p,e in factors)} primes use their full Kummer supply")


if __name__ == "__main__":
    verify()
