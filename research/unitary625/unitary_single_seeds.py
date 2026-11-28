"""Seed closures and exact certificates for the small singleton primes."""

from fractions import Fraction
from math import prod

from unitary625_small import checked_factors
from unitary_single_paths import check
from unitary_sparse_replay import sieve


def forced(z, seeds):
    """Return forced simple primes and seed consumers, or None upon a collision."""
    todo = list(seeds)
    seen = set()
    on_seed = set()
    while todo:
        value, external = todo.pop()
        for p, e in checked_factors(value).items():
            if p in (2,z):
                continue
            if e>1 or p in seen:
                return None
            seen.add(p)
            if external:
                on_seed.add(p)
            todo.append((p+1,False))
    return tuple(sorted(seen)), tuple(sorted(on_seed))


def binary_impossible(z,m):
    result = forced(z,[(2**m+1,True)])
    if result is None:
        return True
    # z^e still multiplies the left hand side by strictly more than one.
    return (2**m+1)*prod(p+1 for p in result[0]) >= 2**(m+1)*prod(result[0])


def check_binary(z,m):
    if binary_impossible(z,m):
        return
    initial,consumed = forced(z,[(2**m+1,True)])
    check(z,2,False,m,True,initial=initial,consumed=consumed,prime_tail=True)


def two_mod_four(z,e=2,bits=10,**kwargs):
    return check(z,e,False,bits,initial=(3,5),consumed=(5,),start=6,**kwargs)


def check_odd_and_high(z):
    return check(z,2,False,10,initial=(3,),consumed=(3,),start=4,
                 extra_upper=Fraction(2049,2048))


def third_source(z,q,e,bits):
    """q is a known simple prime, with all its descending divisors forced."""
    tree = forced(z,[(q,False)])
    if tree is None:
        return 'collision'
    initial, _ = tree
    return check(z,e,False,bits,initial=initial,start=4,prime_tail=True)


if __name__=='__main__':
    primes = [z for z in sieve(619) if z>=7]
    print('odd exponent or index at least ten:',
          sum(check_odd_and_high(z)['visited'] for z in primes),flush=True)
    for z in (11,43):
        print('Fermat factor 257 distinct from z:',z,
              check(z,2,False,10,initial=(3,),consumed=(3,),start=4,
                    extra_upper=Fraction(258,257))['visited'],flush=True)
    # Exclude all other z without evaluating any unresolved descent.
    deferred={3,5,11,13,17,19,23,41,53,257}
    for z in primes:
        if z in deferred:
            continue
        bits=128 if z in (7,37,71,79,83,97,139,157) else 10
        if z in (83,97):
            for e in range(2,16):
                assert forced(z,[(5,True),(z**e+1,True)]) is None
            two_mod_four(z,16,bits,prime_tail=True)
        else:
            two_mod_four(z,bits=bits,prime_tail=(z==7))
        for m in range(1,10):
            check_binary(z,m)
        for m in range(10,bits):
            if m%4==2:
                check_binary(z,m)
    print('surviving singleton primes:',sorted(deferred),flush=True)
