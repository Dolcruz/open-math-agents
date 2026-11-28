"""Verify the adaptive matching obstructions using Sutherland's MIT tuple database."""
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
from urllib.request import urlopen
import json
import sys
from adaptive_matching import cofactors, matching


def primes_upto(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if flags[p]]


def verify(k, diameter, expected_hash, local=None):
    name = f"admissible_{k}_{diameter}.txt"
    path = Path(local)/name if local else None
    data = path.read_bytes() if path and path.exists() else urlopen(
        "https://math.mit.edu/~primegaps/tuples/"+name).read()
    assert sha256(data).hexdigest() == expected_hash
    entries = [int(v) for v in data.splitlines()]
    assert entries == sorted(set(entries)) and (len(entries),entries[0],entries[-1]) == (k,0,diameter)
    M = diameter+1
    primes = primes_upto(M)
    prime_powers = set()
    for p in primes:
        h = p
        while h <= M:
            prime_powers.add(h)
            h *= p
    assert M not in prime_powers
    start, period = 0, 1
    eligible = bytearray(M)
    conditions = []
    for p in primes:
        if 2*p > M:
            break
        occupied = {t % p for t in entries}
        miss = next(r for r in range(p) if r not in occupied)
        start += period*(((-miss-start)*pow(period,-1,p)) % p)
        period *= p
        conditions.append((p,miss))
        eligible[miss::p] = bytes([1])*((M-1-miss)//p+1)
    start = start or period
    assert all((start+r)%p == 0 for p,r in conditions)
    assert all(not eligible[t] for t in entries)
    inputs = M-1-len(prime_powers)
    available = sum(eligible)
    assert inputs > available
    _, _, labels = cofactors(M)
    residues = [0] + [(start-1) % d for d in range(1,M+1)]
    ok, pairs = matching(M, labels, residues, min_support=3, return_pairs=True)
    assert ok
    required = {a for a in range(1,M+1) if len(labels[a]) >= 3}
    assert {a for a,_ in pairs} == required and len({b for _,b in pairs}) == len(required)
    for a, position in pairs:
        remainder = a // gcd(a,start+position-1)
        assert 1 <= position <= M and (remainder == 1 or remainder in prime_powers)
    encoded = b"".join(a.to_bytes(4,"big")+b.to_bytes(4,"big") for a,b in pairs)
    return dict(M=M,tuple_size=k,input_count=inputs,eligible=available,deficit=inputs-available,
                triple_matching=len(required),matching_sha256=sha256(encoded).hexdigest(),
                crt_start_bits=start.bit_length(),crt_start_sha256=sha256(start.to_bytes(
                    (start.bit_length()+7)//8,"big")).hexdigest())


if __name__ == "__main__":
    local = sys.argv[1] if len(sys.argv)>1 else None
    for k,d,h in [(2684,23520,"31cba59ac1f9f1fd6266b8cc3f63b17c326cf79ba7e5ef1164d069659f7e3226"),
                  (4966,46432,"0630c24e8daa87cdcf8f98a8426c800b12ac2f1b7b3fd64e2f6d6439674b2393")]:
        print(json.dumps(verify(k,d,h,local)))
