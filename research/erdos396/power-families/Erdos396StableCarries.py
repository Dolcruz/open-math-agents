"""Exact upper bounds on the three logarithmic constants and the Land residue table."""

from fractions import Fraction as Q
from math import gcd


def log_upper(x):
    """Upper bound for log(x) from the positive series for 2 atanh((x-1)/(x+1))."""
    z = (x-1)/(x+1)
    assert 0 <= z < 1
    return 2*(sum(z**(2*j+1)/(2*j+1) for j in range(9))
              + z**19/(19*(1-z*z)))


def main():
    # At j=40 and 41 the R weights are 2^-20 and 2^-21.
    # Each subsequent pair of weights is half the preceding pair.
    s = Q(1,40*2**38)
    r = Q(3,40*2**20)
    for j in range(4,40):
        log = log_upper(Q(j+1,j))
        s += Q(1,2**(j-1))*log
        r += Q(1,2**(j-j//2))*log
    assert s < Q(4787,100000) and r < Q(12444,100000)
    assert log_upper(Q(3)) < Q(109862,100000)

    units = [u for u in range(840) if gcd(u,840)==1]
    counts = []
    for signed in [1,-1,29,-29,41,-41]:
        residues = [((391-signed)*u)**2 % 840 for u in units]
        # x-signed = ph, so the small correction in N/p^2 has sign signed.
        good = sum(2*v>840 or (v==0 and signed<0) or (2*v==840 and signed>0)
                   for v in residues)
        counts.append(len(units)-good)
        if abs(signed)==41:
            assert not {0,420}.intersection(residues)
    assert len(units)==192 and counts==[64,0,64,0,0,32]
    assert sum(Q(c,192) for c in counts)==Q(5,6)
    bound = 1-4*s-2*r-Q(5,12)*log_upper(Q(3))
    assert bound > Q(10189,100000)
    print("Exact rational certificate gives a block proportion above 0.10189.")


if __name__ == "__main__":
    main()
