from math import isqrt

M = 1_000_000
shift = 1_000_000_029_681
prime = bytearray([1]) * (M + 1)
prime[:2] = bytes(2)
for p in range(2, isqrt(M) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((M-p*p)//p + 1)

powers = 0
eligible = bytearray(M)
for p in range(2, M+1):
    if not prime[p]:
        continue
    h = p
    while h <= M:
        powers += 1
        h *= p
    if p*p <= M:
        first = (-shift-1) % p
        eligible[first::p] = bytes([1]) * ((M-1-first)//p+1)

n = M - 1 - powers
available = sum(eligible)
assert (powers, n, available, n-available) == (78734, 921265, 918980, 2285)
print(f"{n} inputs, {available} eligible interval elements, deficit {n-available}")
