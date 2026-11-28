"""Reciprocal tails of repeated prime factors in a unitary perfect number coprime to 3."""

from fractions import Fraction as F
from functools import cache
from math import prod

from unitary_odd_repeats import admissible_multiplier, detailed_path, fixed_bases, g, path, prime
from unitary_odd_prefix import prefix_bound


@cache
def path_bound(bases, detailed=False):
    upper = fixed_bases(bases, F(0), detailed=detailed) / g(3)
    path.cache_clear()
    detailed_path.cache_clear()
    admissible_multiplier.cache_clear()
    return F((upper * 2**32).__ceil__(), 2**32)

@cache
def small_prefix(bases):
    return prefix_bound(bases, F(0), 43)[0]/g(3)


def certify(previous, target):
    k = len(previous)
    largest = max(((k-i) / (h-target)).__ceil__() for i,h in enumerate(previous))
    primes = [p for p in range(5, largest) if prime(p)]
    stop = len(primes)
    p = largest
    while len(primes) < stop+k:
        if prime(p):
            primes.append(p)
        p += 1
    sums = [F(0)]
    for p in primes:
        sums.append(sums[-1]+F(1,p))
    visits = [0] * (k+1)
    residual = []

    def walk(bases, start):
        i = len(bases)
        visits[i] += 1
        ordinary = prod((F(b,b-1) for b in bases), start=F(1))
        character = prod((F(b,b-(1 if b%3==1 else -1)) for b in bases), start=F(1))
        coefficient = ordinary + character/3
        required = previous[i] if i < k else F(0)
        mass = F(0)
        for t in range(i-1,-1,-1):
            mass += F(1,bases[t])
            required = max(required, previous[t]-mass)

        def closes(h, refined):
            if h >= 1 or coefficient*h >= 1-h:
                return False
            room = 2*(1-h*h)*(1-coefficient*h/(1-h))
            return path_bound(bases) < room or (refined and path_bound(bases, True) < room)

        if i == k:
            refined = 49*target < 1 or bases[-1] >= 49
            if not closes(target, refined):
                room = 2*(1-target*target)*(1-coefficient*target/(1-target))
                if not refined or small_prefix(bases) >= room:
                    residual.append(bases)
            return
        for j in range(start, stop):
            p = primes[j]
            h = target + sums[j+k-i]-sums[j]
            if h <= required:
                break
            if closes(h,p>49):
                break
            walk(bases+(p,),j+1)

    walk((),0)
    return visits, residual


def main():
    weights = (7,13,19,25,31,37,43,61,67)
    for m in (2,4,6,8):
        assert g(2**m)*prod(g(p) for p in weights[:m+1]) < 2
    K = F(8598323200,4806612657) / g(3)
    h = F(1,6)
    assert K < 2*(1+h)*(1-F(7,3)*h)
    previous = [h]
    for denominator in range(13,84,7):
        target = F(1,denominator)
        visits, residual = certify(previous,target)
        print('after',len(previous),'tail',target,'prefixes',visits,'remaining',len(residual),residual[:5],flush=True)
        assert not residual
        previous.append(target)


if __name__ == '__main__':
    main()
