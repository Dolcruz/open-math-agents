"""Certify the half-price integral by enclosing its integrand on rational cells."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def scaled_cell(j, h):
    # a in [j/100,(j+1)/100], large-predecessor mass at most h/100.
    k = j + 1
    g = (600000-4000*k if k <= 100 else
         300000-1000*k if k <= 200 else 180000-400*k)
    d = (g - min(5*k*k,500*k,100000) - min(20*k*h,2000*h,2000*k)
         - min(30*h*h,96000))
    return min(j*j*d,k*k*d)


def rational_cell(j, h):
    left, right, large = Q(j,100), Q(j+1,100), Q(h,100)
    level = int(right)
    weight = right-level
    g = (1-weight)/comb(level+2,2)+weight/comb(level+3,2)
    d = (g - min(right**2/12,right/12,Q(1,6))
         - min(right*large/3,large/3,right/3)
         - min(large**2/2,Q(4,25)))
    return min(left**2*d,right**2*d)


def certify():
    stop = 220
    cell_scale = 6_000_000_000
    before = [0]
    for j in range(stop):
        before.append(before[-1]+scaled_cell(j,0))
    bounds = before.copy()
    for i in range(stop):
        worst = 0
        for j in range(i+1):
            h = min(110,i+1-j)
            value = scaled_cell(j,h)
            assert value == cell_scale*rational_cell(j,h)
            worst = min(worst,value)
            bounds[j] += worst
    low, index = min((bounds[j],j) for j in range(50,stop+1))
    assert low > 0
    return index, Q(low,100*cell_scale)


def pointwise():
    for i in range(61):
        for j in (0,1,2):
            src = int(i+j>=4)
            assert src <= int(i>=4)+int(i>=3 and j>=1)+int(i>=2 and j>=2)
        for z in range(3):
            intercept = Q(1,comb(z+2,2))
            slope = Q(1,comb(z+3,2))-intercept
            assert int(i>=2) >= ((intercept-slope*z)*comb(i,2)
                                    + 3*slope*comb(i,3))
        assert 10*max(0,i-4)<=comb(i,3)
        assert 5*max(0,i-3)<=comb(i,2)
    count = 0
    for M in (331,9240,44044):
        primes = (2,3,5,7,11,13,17,19,23,29,31,37)
        for q in primes:
            for four in combinations((p for p in primes if p<q),4):
                if q*prod(four)<=M:
                    assert sum(p**3*q<=M for p in four)>=2
                    count += 1
    return count


if __name__ == "__main__":
    i, value = certify()
    print(f"171 crossover bounds positive; minimum {value} in cell {i}/100.")
    print(f"Verified witness split on {pointwise()} realizable source quadruples.")
