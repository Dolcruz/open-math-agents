"""Check signed cofactor layer identities in ordinary and unit progressions."""

from math import gcd

from check_smooth_cells import primes_through


def functions(limit, marked):
    f = [1]*(limit+1)
    h = [0]*(limit+1)
    h[1] = 1
    for p in marked:
        s = p
        while s <= limit:
            for k in range(s,limit+1,s):
                f[k] *= -1
            s *= p
    # Recover h in f = 1*h by adding one exact prime power at a time.
    for p in marked:
        previous = h.copy()
        s, value = p, -2
        while s <= limit:
            for k in range(1,limit//s+1):
                if k%p:
                    h[k*s] += previous[k]*value
            s, value = s*p, -value
    total = [0]*(limit+1)
    for d in range(1,limit+1):
        if h[d]:
            for k in range(d,limit+1,d):
                total[k] += h[d]
    assert total[1:]==f[1:]
    return f


def main():
    limit = 2400
    primes = primes_through(limit)
    powers = []
    for p in primes:
        s = p
        while s <= limit:
            powers.append(s)
            s *= p
    checks = residue_counts = 0
    for marked in ([2,3,11],primes,[p for p in primes if p%4==3]):
        f = functions(limit,marked)
        for H in (12,57,509,limit):
            for modulus in (1,6,12,35):
                for a in range(modulus):
                    g = gcd(a,modulus)
                    x, R = H//g, modulus//g
                    u = (a//g)%R
                    terms = [k//g for k in range(1,H+1) if k%modulus==a]
                    assert terms == [m for m in range(1,x+1) if m%R==u]
                    for p in marked:
                        if modulus%p==0:
                            assert (R%p!=0) == (g%p**power_in(modulus,p)==0)
                    for s in powers:
                        if s>x or gcd(R,s)!=1:
                            continue
                        quotient = [m for m in range(1,x//s+1)
                                    if m%R==(u*pow(s,-1,R))%R]
                        actual = [m for m in terms if m%s==0]
                        assert actual==[s*m for m in quotient]
                        assert sum(f[g*m] for m in actual)==f[g]*f[s]*sum(f[m] for m in quotient)
                        for sign in (1,-1):
                            assert 2*sum(f[g*m]==sign for m in actual)==len(actual)+sign*f[g]*f[s]*sum(f[m] for m in quotient)
                        checks += 1
                    residue_counts += 1
    print(f"{checks} signed layer identities in {residue_counts} edge residue classes.")


def power_in(n,p):
    e = 0
    while n%p==0:
        n //= p
        e += 1
    return e


if __name__ == "__main__":
    main()
