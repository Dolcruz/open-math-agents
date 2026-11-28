"""Certificate for the number of odd components of a 3-free unitary perfect number."""

from fractions import Fraction as F
from functools import cache
from math import prod

from unitary_odd_repeats import prime


SCALE = 2**48


@cache
def log_bounds(x):
    """Outward-rounded bounds for SCALE * log(1 + 1/x), for x >= 2."""
    value = sum((F((-1)**(j+1),j*x**j) for j in range(1,9)), F(0))
    return (value*SCALE).__floor__(), ((value+F(1,9*x**9))*SCALE).__ceil__()


def certificate(H,Y,J,m_min,binary_cost=False):
    primes = [p for p in range(5,Y) if prime(p)]
    small = [p for p in primes if p <= H and p%3 == 1]
    t,T = log_bounds(Y)
    score = lambda x: max(0,log_bounds(x)[1]-t) if x < Y else 0
    base = J*T+log_bounds(2**m_min)[1]+sum(score(p*p) for p in primes if p*p < Y)
    terms = []
    for p in primes:
        if p%3 != 1:
            continue
        touched = sum(1<<i for i,v in enumerate(small) if (p+1)%v == 0)
        twice = sum(1<<i for i,v in enumerate(small) if (p+1)%(v*v) == 0)
        cost = ((p+1)&(-p-1)).bit_length()-1 if binary_cost else 1
        simple_score = max(0,log_bounds(p)[1]-cost*t)
        terms.append((p,simple_score-score(p*p),touched,twice))
    high = [t for t in terms if t[0] > H]
    low = [t for t in terms if t[0] <= H]
    maximum = 0
    maximizing = ()
    possible = 0
    for S in range(1<<len(small)):
        used = 0
        total = base
        for i,(_,gain,touched,twice) in enumerate(low):
            if S & (1<<i):
                mask = touched&S
                if twice&S or used&mask:
                    break
                used |= mask
                total += gain
        else:
            possible += 1
            hits = {}
            for _,gain,touched,twice in high:
                if gain <= 0:
                    continue
                mask = touched&S
                if used&mask or twice&S:
                    continue
                if not mask:
                    total += gain
                else:
                    hits[mask] = max(hits.get(mask,0),gain)

            @cache
            def matching(free):
                if not free:
                    return 0
                bit = free & -free
                return max([matching(free^bit)] +
                           [gain+matching(free^mask) for mask,gain in hits.items()
                            if mask&bit and mask&free == mask])

            total += matching(S^used)
            matching.cache_clear()
            if total > maximum:
                maximum = total
                maximizing = tuple(p for i,p in enumerate(small) if S&(1<<i))
    # log 2 = 2 atanh(1/3). Eight positive terms suffice for the comparison.
    lower = sum(F(2,(2*i+1)*3**(2*i+1)) for i in range(8))
    print(H,Y,J,m_min,possible,maximum,(SCALE*lower).__floor__(),maximizing,flush=True)
    assert maximum < SCALE*lower


def size_bound(r):
    ceiling = 10000
    weights = sorted(p if p%3 == 1 else p*p
                     for p in range(5,ceiling) if prime(p))
    assert weights[r-1] < ceiling
    n_lower = 2**1002 * prod(weights[:r])
    assert n_lower > 10**2394
    print('odd components',r,'last weight',weights[r-1],'digits',len(str(n_lower)),flush=True)


if __name__ == '__main__':
    permitted = (7,13,19,25,31,37,43,61,67)
    for m in (2,4,6,8):
        assert F(2**m+1,2**m)*prod(F(p+1,p) for p in permitted[:m+1]) < 2
    certificate(61,12000,500,10)
    certificate(97,16000,600,500)
    certificate(97,28000,1001,600,binary_cost=True)
    size_bound(601)
