"""Batch gcd over the permitted prime divisors of a cyclotomic cofactor."""

from math import gcd, isqrt

from flint import fmpz_mod_poly_ctx


def scan(cofactor, stride, bound):
    count=(bound-1)//stride
    width=max(1,isqrt(count))
    blocks,rest=divmod(count,width)
    ring=fmpz_mod_poly_ctx(cofactor)
    polys=[ring([stride*j+1,1]) for j in range(1,width+1)]
    while len(polys)>1:
        paired=[polys[j]*polys[j+1] for j in range(0,len(polys)-1,2)]
        if len(polys)%2:paired.append(polys[-1])
        polys=paired
    points=[stride*width*b for b in range(blocks)]
    values=polys[0].multipoint_evaluate(points)
    hits=[]

    def individual(start,end):
        for j in range(start,end+1):
            g=gcd(cofactor,stride*j+1)
            if g>1:hits.append((stride*j+1,g))

    for b,v in enumerate(values):
        if gcd(int(v),cofactor)>1:individual(b*width+1,(b+1)*width)
    individual(blocks*width+1,blocks*width+rest)
    return hits


if __name__=='__main__':
    assert scan(11*19,2,24)==[(11,11),(19,19)]
    for e,stride,base in ((914,1828,10),(764,1528,82)):
        n,r=divmod(3**e+1,base)
        assert r==0 and gcd(n,base*stride)==1
        assert pow(2,n-1,n)!=1
        assert not scan(n,stride,10**12)
        print(e,'cofactor composite; no prime factor through 10^12',flush=True)
