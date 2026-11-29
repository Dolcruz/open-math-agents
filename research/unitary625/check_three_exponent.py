"""Replay the 93 prime-divisor exclusions with no network access."""

import json
from functools import cache
from math import isqrt
from pathlib import Path

from flint import fmpz


@cache
def prime(n):
    return bool(fmpz(n).is_prime())


def check_link(d, source, divisor):
    if source == 0:
        assert pow(3, 2*d, divisor) == divisor-1
    else:
        assert (source+1) % divisor == 0


def verify():
    rows = json.loads(Path(__file__).with_name('UnitaryThreeExponentCertificates.json').read_text())
    odd_primes = {n for n in range(3, 500, 2) if all(n % i for i in range(2, isqrt(n)+1))}
    assert set(map(int, rows)) == odd_primes - {457}
    witness_primes = set()
    for label, (p, first, second) in rows.items():
        d = int(label)
        for path in (first, second):
            assert path[0] == 0
            for source, target in zip(path, path[1:]+[p]):
                assert target >= 5 and prime(target)
                witness_primes.add(target)
                check_link(d, source, target)
        if first[-1] == second[-1]:
            check_link(d, first[-1], p*p)
    return len(rows), len(witness_primes), len(str(max(witness_primes)))


if __name__ == '__main__':
    rows, primes, digits = verify()
    print(f'{rows} exclusions verified with {primes} distinct primes, largest {digits} digits.')
