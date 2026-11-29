# Contributions of the two prime-power components

Let \(n\) be a unitary perfect number whose only repeated odd prime is 3. Set \(a=v_2(n)\) and \(e=v_3(n)\). Suppose \(e\equiv2\pmod4\) and \(e>2\). Every other odd prime dividing \(n\) occurs to exponent one. The balance is

\[
(2^a+1)(3^e+1)\prod_{p\in P}(p+1)=2^{a+1}3^e\prod_{p\in P}p,
\]

where \(P\) consists of these simple odd primes.

For a positive integer \(z\), expand its prime factors as follows. Keep every occurrence of 2 or 3. Replace each prime \(p\ge5\) by the prime factors of \(p+1\), with their multiplicities. Repeat on each resulting factor. The expansion is finite because every prime factor of \(p+1\) is at most \((p+1)/2<p\). Denote the final counts of 2 and 3 by \(b_2(z)\) and \(b_3(z)\).

**Theorem.** Under the stated hypotheses,

\[
  b_2(3^e+1)\ge29,\qquad b_3(2^a+1)\ge18.
\]

The second inequality tests the binary component independently of the value of \(e\). In any sequence of such unitary perfect numbers, \(e\) is bounded if and only if \(b_3(2^a+1)\) is bounded.

## Separating the two expansions

Each \(p\in P\) divides exactly one factor on the left of the balance, and divides that factor exactly once. If the source is a simple successor \(q+1\), then \(q>p\). Following sources upwards must terminate at either \(2^a+1\) or \(3^e+1\). Therefore the two expansions encounter disjoint subsets \(B,T\) of \(P\), partition \(P\), and encounter each simple prime exactly once.

Put \(u=b_2(3^e+1)\), \(h=b_3(2^a+1)\). Multiplying the factors introduced during each expansion gives

\[
 (1+3^{-e})\prod_{p\in T}(1+1/p)=2^u/3^h,
 \qquad
 (1+2^{-a})\prod_{p\in B}(1+1/p)=2\,3^h/2^u.
\]

Since \(5\mid3^e+1\), the first product includes \(6/5\). The second displayed left side is strictly greater than one. Hence \(6/5<2^u/3^h<2\). There is at most one possible integer \(h\) for each \(u\), namely the greatest integer for which \(3^h<2^u\). Furthermore

\[
 u=1+\sum_{p\in T} v_2(p+1).
\]

The initial one comes from \(v_2(3^e+1)=1\). Every simple prime uses at least one additional factor 2. The prime 5 uses one and its successor is 6. It cannot divide any other successor.

## The finite calculation

Fix \(2\le u\le28\). Write \(D=2^u/3^h\) and \(L=D\,3^{42}/(3^{42}+1)\). The [exponent theorem](UnitaryThreeExponent.md) gives \(e\ge914\); even \(e\ge42\) suffices for this calculation. The desired product of \(1+1/p\) over \(T\) must lie in \([L,D)\).

Start with the prime 5, product \(R=6/5\), and remaining budget \(k=u-2\). If \(R<L\) and another prime \(q\) is needed, take the least remaining one. Then

\[
 \frac{R}{D-R}<q\le\frac{kL}{L-R}.
\]

The lower bound follows from \(R(1+1/q)<D\). For the upper bound there are at most \(k\) remaining factors, each at most \(1+1/q\). For \(q>k\), use \((1+1/q)^k\le(1-k/q)^{-1}\), by the binomial expansion; the bound also holds for \(q\le k\).

Every odd prime factor of \(q+1\), except 3, is a smaller simple prime already selected. Such a factor can occur at most once in the whole expansion. Thus enumerate \(q+1=2^i3^j\prod_{p\in U}p\), where \(1\le i\le k\), \(j\ge0\), and \(U\) is a subset of the still available selected primes. Subtract \(i\) from the budget, remove \(U\), and add \(q\) to the available primes. The inequalities bound both \(q\) and \(j\); the budget strictly decreases. No tested prefix reaches \([L,D)\). The [integer replay](unitary_three_crossing_replay.py) checks this directly with `python unitary_three_crossing_replay.py 28 42`. A [separate rational replay](unitary_three_crossing.py) uses the exponent bound 914 and the additional necessary condition that every unused source prime other than 5 is at least 1829. Indeed its order for base 3 is \(4d\) with \(d\mid e/2\) and \(d>1\), so \(d\ge457\).

Consequently \(u\ge29\). Then \(3^h>2^{u-1}\ge2^{28}>3^{17}\), giving \(h\ge18\).

## Bounded exponents and bounded contributions

If \(e\) is bounded, finiteness of the expansions of the finitely many numbers \(3^e+1\) bounds \(u\), and \(3^h<2^u\) bounds \(h\). Conversely, bounded \(h\) implies bounded \(u\). Suppose \(e\) nevertheless tends to infinity along a subsequence. Pass to a further subsequence on which \(u,h\), and the number of primes in \(T\) are constant. This is possible because \(|T|\le u-1\). Sort the primes in each \(T\). At each position, pass to a subsequence on which the prime is constant or tends to infinity. The product of the \(1+1/p\) then tends to a rational with reduced denominator coprime to 3. The first transfer identity makes the same limit \(2^u/3^h\). Since \(u\ge2\) and \(2^u/3^h<2\), one has \(h>0\), a contradiction.
