"""Enumerate all one- and two-component expansions of the five known unitary perfect numbers."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import isqrt, prod

from flint import fmpz


KNOWN = (6, 60, 90, 87360, 146361946186458562560000)


@cache
def factor(n):
    fs = tuple((int(p), int(e)) for p,e in fmpz(n).factor())
    assert prod(p**e for p,e in fs) == n
    assert all(e > 0 and fmpz(p).is_prime() for p,e in fs)
    return fs


def prime_powers(limit):
    sieve = bytearray([1])*(limit+1)
    sieve[:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    for p in range(2,limit+1):
        if sieve[p]:
            q = p
            while q <= limit:
                yield q,p
                q *= p


def unitary_perfect(n):
    powers = [p**e for p,e in factor(n)]
    return prod(q+1 for q in powers) == 2*n


def expansions(n):
    assert unitary_perfect(n)
    fs = dict(factor(n))
    moves = []
    stats = Counter()
    for b,a in fs.items():
        x = b**a
        for t in ((1,2) if b == 2 else (1,) if b == 3 else ()):
            k = b**t
            w,r = divmod(k*x+1,k-1)
            if r or w == 1:
                continue
            ws = factor(w)
            if len(ws) == 1 and ws[0][0] not in fs:
                m = n*k*w
                assert unitary_perfect(m)
                moves.append((n,m,b,t,(w,)))
        for y,base in prime_powers(4*x+2):
            if y <= x or base in fs:
                continue
            stats["first components"] += 1
            delta = y-x
            fixed = y*(y+1)*(x+1)
            k,t = b,1
            while (denominator := k*delta-(y+1)) <= fixed:
                if denominator > 0:
                    stats["positive denominator"] += 1
                    z,r = divmod((k*x+1)*(y+1),denominator)
                    if not r and z >= y:
                        assert denominator*(delta*z-x*(y+1)) == fixed
                        stats["integral ordered pairs"] += 1
                        zs = factor(z)
                        if len(zs) == 1 and zs[0][0] != base and zs[0][0] not in fs:
                            m = n*k*y*z
                            assert unitary_perfect(m)
                            moves.append((n,m,b,t,(y,z)))
                k *= b
                t += 1
    return sorted(moves),stats


def divisors(n):
    ds = [1]
    for p,e in factor(n):
        ds = [d*p**i for i in range(e+1) for d in ds]
    return ds


def expansions_by_divisors(n):
    """Fix the exponent jump and enumerate factor pairs of a different integer."""
    fs = dict(factor(n))
    moves = []
    for b,a in fs.items():
        x = b**a
        bound = 4*x+2
        max_k = bound*(bound+1)*(x+1)+bound+1
        t,k = 1,b
        while k <= max_k:
            v = k*x+1
            w,r = divmod(v,k-1)
            if not r and len(factor(w)) == 1 and factor(w)[0][0] not in fs:
                moves.append((n,n*k*w,b,t,(w,)))
            target = v*k*(x+1)
            for d in divisors(target):
                if d*d > target:
                    continue
                y,r = divmod(d+v,k-1)
                z,s = divmod(target//d+v,k-1)
                if r or s:
                    continue
                fy,fz = factor(y),factor(z)
                if len(fy) == len(fz) == 1 and fy[0][0] != fz[0][0] and not ({fy[0][0],fz[0][0]} & fs.keys()):
                    moves.append((n,n*k*y*z,b,t,(y,z)))
            t,k = t+1,k*b
    return sorted(moves)


def contractions(n, counts=(1,2)):
    fs = dict(factor(n))
    moves = []
    for b,m in fs.items():
        others = [p**e for p,e in fs.items() if p != b]
        v = b**m+1
        for count in counts:
            for components in combinations(sorted(others),count):
                weight = prod(components)
                extra = prod(q+1 for q in components)-weight
                jump,r = divmod(v*extra,weight)
                if r:
                    continue
                k = jump+1
                if not 1 < k < b**m:
                    continue
                fk = factor(k)
                if len(fk) == 1 and fk[0][0] == b:
                    parent = n//(k*weight)
                    assert unitary_perfect(parent)
                    moves.append((parent,n,b,fk[0][1],components))
    return sorted(moves)


def odd_expansions(n):
    """Any number of new components, with an odd prime as the raised base."""
    fs = dict(factor(n))
    moves = []
    stats = Counter()
    for b,a in fs.items():
        if b == 2 or a % 2 == 0:
            continue
        x = b**a
        max_count = ((b+1) & -(b+1)).bit_length()-2

        def visit(prefix, bases, P, Q, remaining):
            # The required abundance of the remaining components increases in k.
            C = (x+1)*P-x*Q
            if C <= 0:
                return
            k,t = b,1
            while k*C <= Q:
                k,t = k*b*b,t+2
            stats["prefixes"] += 1
            if remaining == 1:
                # (k*C-Q)*(C*z-x*Q) = Q*(x+1)*P.
                fixed = Q*(x+1)*P
                while k*C-Q <= fixed:
                    z,r = divmod((k*x+1)*Q,k*C-Q)
                    if not r and z > (prefix[-1] if prefix else 1):
                        fz = factor(z)
                        if len(fz) == 1 and fz[0][0] not in bases:
                            m = n*k*P*z
                            assert unitary_perfect(m)
                            moves.append((n,m,b,t,prefix+(z,)))
                    k,t = k*b*b,t+2
                return
            lower = prefix[-1]+1 if prefix else 2
            # (1+1/y)^r - 1 <= (2^r-1)/y.
            upper = ((2**remaining-1)*(k*x+1)*Q)//(k*C-Q)
            for y,p in prime_powers(upper):
                if y < lower or p in bases:
                    continue
                if (y+1)**remaining*(k*x+1)*Q < y**remaining*k*(x+1)*P:
                    continue
                visit(prefix+(y,),bases|{p},P*y,Q*(y+1),remaining-1)

        for count in range(1,max_count+1):
            visit((),set(fs),1,1,count)
    return sorted(moves),stats


if __name__ == "__main__":
    outward = []
    inward = []
    for n in KNOWN:
        moves,stats = expansions(n)
        assert moves == expansions_by_divisors(n)
        parents = contractions(n)
        odd,odd_stats = odd_expansions(n)
        all_parents = contractions(n,range(1,len(factor(n))))
        outward.extend(moves)
        inward.extend(parents)
        print(n, "out", moves, "in", parents, dict(stats),flush=True)
        print("all odd-base expansions",odd,dict(odd_stats),"all contractions",all_parents,flush=True)
    assert sorted(outward) == sorted(inward)
