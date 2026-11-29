"""Exact checks for complementary divisors in the four-term quartic family."""
from fractions import Fraction as Q
from math import isqrt


def upper_log(ratio):
    z = (ratio-1)/(ratio+1)
    return 2*(sum(z**k/k for k in (1, 3, 5, 7, 9)) + z**11/(11*(1-z*z)))


def margins():
    # Bound each term in the published low-prime failure series from above.
    tail = Q(1, 2**30 * 32)
    series = sum(upper_log(Q(j+2,j+1))/2**j for j in range(7,31)) + tail
    terms = [(Q(7,32),Q(8,7)),(Q(7,16),Q(7,6)),(Q(5,4),Q(9,8)),
             (Q(11,8),Q(16,15)),(Q(11,4),Q(5,4))]
    low = 1-12*series-sum(w*upper_log(x) for w,x in terms)
    assert low > Q(3362,100000)
    for exponent, desired in ((Q(373,1000),Q(13,10000)),(Q(374,1000),Q(17,1000))):
        beta = 4*exponent
        assert Q(4,3)<beta<Q(3,2)
        loss = 2*upper_log(Q(1,2)/(beta-1))
        assert low-loss > desired
        print('upper exponent', exponent, 'remaining density before lower strip >',
              float(low-loss), 'target after lower strip', desired)


def witness_table():
    cases = {'minus': [(15,29027,9,0,0),(122,94823,181,0,1),
                       (1,1291,1,1,0),(254,210643,353,1,1)],
             'plus': [(3,4153,1,0,0),(127,88339,79,0,1),
                      (11,53233,1,1,0),(97,60793,67,1,1)]}
    for branch, rows in cases.items():
        for v,p,h,b2,b3 in rows:
            t = 288*v+23
            x = (t*t-109)//12
            n = (x*x-1)//24
            f = 1152*v*v+136*v+3
            g = 432*v*v+87*v+4
            assert 24*n == x*x-1 and n-3 == 4*f*g
            assert all(p%q for q in range(2,isqrt(p)+1))
            if branch == 'minus':
                assert f == p*h
                assert Q(n,p*p) == Q(3,2)*h*h + h*h*(Q(t,2*f) + Q(3,f*f))
            else:
                assert g == p*h
                assert Q(n,p*p) == Q(32,3)*h*h + h*h*(-Q(4*t,3*g) + Q(3,g*g))
            assert 2*(n%p)<p and p**4 > 2*n
            assert tuple(int(2*(n%p**j)>=p**j) for j in (2,3)) == (b2,b3)
            vbin = sum(2*n//p**j-2*(n//p**j) for j in (1,2,3))
            assert vbin == b2+b3
    print('all eight cofactor and carry patterns verified')


if __name__ == '__main__':
    margins()
    witness_table()
