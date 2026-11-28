"""Enumerate the possible single exceptional Fermat divisor under the reciprocal bound."""

from math import isqrt
from unitary625_small import certified_prime
from unitary_sparse_replay import sieve


def enumerate_factors(minimum=620):
    D = 2**39
    # One certified prime divisor that is 2 modulo 3 suffices at each of these indices.
    low = {2: 17, 3: 257, 4: 65537, 5: 641, 6: 67280421310721,
           7: 59649589127497217, 8: 1238926361552897, 9: 2424833,
           10: 45592577, 11: 974849, 12: 114689}
    answers = []
    for t, p in low.items():
        assert p % 3 == 2 and pow(2, 2**t, p) == p-1 and certified_prime(p)
        if minimum <= p < D:
            answers.append((t,p))

    primes = sieve(isqrt(D-1))
    for t in range(13, 38):
        # ord_p(2)=2^(t+1), p=1 mod 2^(t+1), p=2 mod 3.
        modulus = 2**(t+1)
        first = 1 + modulus * pow(modulus, -1, 3)
        step = 3*modulus
        size = max(0, (D-1-first)//step+1)
        flags = bytearray([1])*size
        for q in primes:
            if q <= 3:
                continue
            pos = (-first * pow(step, -1, q)) % q
            minimum = max(0, (q*q-first+step-1)//step)
            if pos < minimum:
                pos += q*((minimum-pos+q-1)//q)
            if pos < size:
                flags[pos::q] = bytes((size-pos-1)//q+1)
        for j, flag in enumerate(flags):
            if flag:
                p = first+j*step
                if pow(2, 2**t, p) == p-1:
                    answers.append((t,p))
    return answers


if __name__ == '__main__':
    print(enumerate_factors())
