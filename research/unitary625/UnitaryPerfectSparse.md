# A uniform lower bound on the reciprocals of repeated odd prime divisors

**Theorem.** Let \(n\) be a unitary perfect number, and let \(S=\{z:z\text{ is an odd prime and }z^2\mid n\}\). Then

\[
  n\in\{6,60,87360\}
  \quad\text{or}\quad
  \sum_{z\in S}\frac1z>2^{-39}.
\]

In particular, if \(S\ne\varnothing\) and \(k=|S|\), the least repeated odd prime is strictly less than \(2^{39}k\). The bound applies to arbitrarily many repeated primes and arbitrarily large exponents. Graham's theorem classifies the case \(S=\varnothing\). [Graham, *Unitary Perfect Numbers with Squarefree Odd Part*](https://www.fq.math.ca/Scanned/27-4/graham.pdf)

## Bounds at a prime prefix

Write \(m=v_2(n)\), let \(P\) be the set of simple odd primes dividing \(n\), and put \(g(p)=(p+1)/p\) and \(T(p)=(p+1)/(p-1)\). A unitary perfect number is even. Indeed, for odd \(n\) its unitary divisor sum has at least two factors of 2 if it has at least two prime divisors, whereas \(2n\) has just one. An odd prime power and the integer 1 are excluded directly. The unitary-divisor identity is

\[
    2=(1+2^{-m})\prod_{z\in S}(1+z^{-v_z(n)})\prod_{p\in P}g(p).
\tag{1}
\]

Put \(D=2^{39}\). Assume \(h=\sum_{z\in S}1/z\le 1/D\). In particular every repeated odd prime is at least \(D\). First consider \(m\ge39\).

At a prefix \(X\) of the simple primes in increasing order, put \(R=\prod_{p\in X}g(p)\). An *available prime* is a prime \(c\in X\) which divides none of the successors \(p+1\) for \(p\in X\). Let \(t\) be the number of available primes. Suppose every missing simple prime is at least \(b\ge5\). Then

\[
  2\le (1+2^{-m}) R\,T(b)^t\frac{b+1}{b-3}\,
                     \frac1{(1+h)(1-3h)}.
\tag{2}
\]

To see this, for each missing simple prime \(p\), choose a missing simple prime divisor \(c\) of \(p+1\) whenever one exists. Such a divisor occurs only once in the numerator of the integer balance underlying (1). It follows that the chosen edges are disjoint paths and that along an edge \(p\ge2c-1\). Since \(g(c)T(2c-1)=T(c)\), each path contributes at most \(T(q)\) at its smallest prime \(q\).

If \(q+1\) has a prime divisor in \(X\), this divisor is available and can be used only once. There are at most \(t\) such path ends. If \(q+1\) is a power of two, all such ends together contribute at most \((b+1)/(b-3)\). Indeed, if \(u\) is the least power of two with \(u-1\ge b\), their weights are bounded by the product of \(x/(x-2)\) over \(x=u,2u,4u,\ldots\). The inequality \(x/(x-2)\le(x-2)/(x-4)\) bounds its finite partial products by \(u/(u-4)\le(b+1)/(b-3)\).

At each remaining end write \(q+1=2^i d\), where \(i\ge1\), \(d>1\), and every prime dividing \(d\) belongs to \(S\). Each pair occurs at most once. Consequently the sum of \(2/(q+1)\) over these ends is at most

\[
 2\left(\prod_{z\in S}(1-1/z)^{-1}-1\right)\le \frac{2h}{1-h}.
\]

This follows by summing the geometric series in \(2^{-i}\) and in the powers of each \(1/z\). For \(x_i\in[0,1]\), \(\prod(1-x_i)\ge1-\sum x_i\). Apply this inequality to the end weights \(T(q)=1/(1-2/(q+1))\) and to the factors \((1-z^{-2})^{-1}\ge1+z^{-v_z(n)}\). The ends contribute at most \((1-h)/(1-3h)\), and the repeated powers at most \(1/(1-h^2)\), since \(\sum z^{-2}\le h^2\). This proves (2).

## Exhaustion for large binary exponent

If \(R\ge2\), (1) excludes the prefix. Otherwise every missing simple prime satisfies \(p>R/(2-R)\). Let \(J\) be the maximum of 3, the successor of the last listed prime when present, and \(\lfloor R/(2-R)\rfloor+1\). For \(b\ge5\) the prefix is impossible with all remaining simple primes at least \(b\) whenever

\[
                R\,T(b)^t\frac{b+1}{b-3}<2(D-3)/D.
\tag{3}
\]

Indeed the lower bound from (2) is at least \(2(1+1/D)(1-3/D)/(1+1/D)=2(D-3)/D\). For each surviving prefix the certificate finds \(B<2D\) satisfying (3). There must then be a least missing simple prime \(p\) in \([J,B)\), even when the number of prime factors of \(n\) has no a priori bound.

Since \(p+1\) is even and \(p+1\le B<2D\), its odd part has no prime divisor in \(S\). Each of its odd prime divisors must therefore be simple, smaller than \(p\), available in \(X\), and occur just once. Thus the possibilities for \(p+1\) are exactly among \(2^i\prod_{c\in A}c\), where \(i\ge1\) and \(A\) is a subset of the available primes. Append each candidate prime to the prefix. The two exact replays each finish after 443 prefixes, including the empty prefix. The deepest prefix has 24 primes. Their largest certified cutoffs are 691,640,347,876 and 691,640,347,868, respectively, both below \(2D=1,099,511,627,776\). The first replay checks a proper divisor for every composite that it discards. The second independently recomputes the states using rational arithmetic, finds the first qualifying cutoff by bisection, and uses trial division. [Integer replay](unitary_sparse.py) · [Independent rational replay](unitary_sparse_replay.py)

## The remaining 38 exponents

For \(1\le m\le38\), every prime in \(2^m+1\) is smaller than \(D\) and therefore simple. Its successor forces its odd prime divisors into \(P\) by (1), each smaller than its parent. A repeated source for an odd prime is impossible. This finite descent gives a collision for every exponent other than 1, 2, and 6. Their forced sets are respectively \(\{3\}\), \(\{3,5\}\), and \(\{3,5,7,13\}\). Each forced set already gives equality in (1), so any additional prime power would make the product too large. This proves the theorem. [Certified factorization and finite descent](unitary_sparse.py)
