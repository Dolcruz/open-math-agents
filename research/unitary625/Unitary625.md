# An exponent restriction for unitary perfect numbers with repeated odd part 625

Let $n$ be a unitary perfect number in which 5 is the only odd prime occurring more than once and its exponent is four. Write $m=v_2(n)$. If $m>0$, then $8192\nmid m$.

## The unique parent of 3

Write $P$ for the set of odd primes dividing $n$ other than 5. Each occurs to the first power. The identity for the sum of unitary divisors gives

$$
(2^m+1)626\prod_{p\in P}(p+1)=2^{m+1}625\prod_{p\in P}p. \tag{1}
$$

Suppose $8192\mid m$ and $m>0$. The seed $2^m+1$ is 2 modulo 3, so some prime divisor $r$ is 2 modulo 3. Put $a=2^{m/8192}$. Every prime divisor of $a^{8192}+1$ is odd and the multiplicative order of $a$ modulo that prime is exactly 16384. Thus $r\equiv1\pmod{16384}$. In particular $r>8192$, and (1) puts $r$ in $P$. Since $3\mid r+1$ and the right side contains at most one factor of 3, any $p\in P$ with $3\mid p+1$ equals $r$. Every $p\in P$ below 8192 therefore equals 3 or is 1 modulo 3.

Equation (1) also forces $313,157,79\in P$, successively from $626=2\cdot313, 314=2\cdot157, 158=2\cdot79$. No $p+1$ contains 313. Only $313+1$ contains 157, and only $157+1$ contains 79. These uniqueness statements follow because each of these primes occurs just once on the right.

## Bounding products along paths

Let $g(q)=(q+1)/q$ and $T(q)=(q+1)/(q-1)$. For each $p\in P$ with a prime divisor $c\in P$ of $p+1$, choose one such $c$. Then $p\ge 2c-1>c$. Each $c$ is chosen at most once by (1), so the resulting graph is a disjoint union of finite paths. Let $L$ contain the smallest prime of each path. For $q\in L$, every odd prime dividing $q+1$ equals 5.

Use the weight $b(q)=T(q)$ except at the entries below. The middle column gives the only possible parent $p$ below the threshold in the last column. An infinite threshold means there is no other parent.

| $q$ | $b(q)$ | Small parent | Threshold for other parents |
|---:|---:|---:|---:|
| 3 | 10924/8191 | — | 8192 |
| 7 | 512/411 | 13 | 55 |
| 13 | 448/411 | 103 | 181 |
| 103 | 416/411 | — | 823 |
| 31 | 2048/1947 | 61 | 247 |
| 61 | 1984/1947 | 487 | 853 |
| 487 | 1952/1947 | — | 3895 |
| 127 | 112/111 | — | 1777 |
| 19 | 56/51 | 37 | 151 |
| 37 | 266/255 | 73 | 295 |
| 73 | 259/255 | — | 1021 |
| 199 | 1400/1389 | 397 | 1591 |
| 397 | 1393/1389 | — | 5557 |
| 79 | 320/313 | 157 | ∞ |
| 157 | 316/313 | 313 | ∞ |
| 313 | 314/313 | — | ∞ |

For a row with $q>3$ and finite threshold, a parent below the threshold must be 1 modulo 3 and odd. The candidates therefore have $p=(6j+2)q-1$ for $j\ge0$. The composite candidates across these rows are 25, 205, 121, 973, 253, 1015, 145, 583, 793 and 3175. For each listed edge one checks $g(q)b(p)\le b(q)$; for a finite threshold $t$ one checks $g(q)T(t)\le b(q)$. For all primes $g(q)\le b(q)\le T(q)$. The inequality on the remaining edges follows from the decrease of $T$ and $g(q)T(2q-1)=T(q)$. Multiplying along each path yields

$$
\prod_{p\in P}g(p)\le\prod_{q\in L} b(q).
$$

## Bounding the path ends

When $5\nmid q+1$, a path end $q$ has the form $2^k-1$, with $k$ prime. Below 8191 the only such primes are $3,7,31,127$, since $2^{11}-1=2047=23\cdot89$. For $k\ge13$, $T(2^k-1)=2^{k-1}/(2^{k-1}-1)$. Write $x=2^{-(k-1)}$; then $1/(1-x)\le(1-2x)^{-1}(1-x)$ because $(1-x)^2\ge1-2x$. Multiplying over all integer exponents $k\ge13$ telescopes to at most $2048/2047$. Thus all such path ends contribute at most $b(3)b(7)b(31)b(127)\,2048/2047$.

For the remaining path ends write $u=251/250$ and $e(q)=v_5(q+1)$. Below 502 the only possibilities with $q+1=2^i5^j, j>0$, are $19,79,199,499$, by enumerating $i,j$ and testing primality. For $q\ge502$, $T(q)\le u$. For 199 and 499, $e(q)\ge2$ and $b(q)\le u^2$. It follows that $b(q)\le u^{e(q)}$ everywhere in this class apart from 19 and 79. Both exceptions have $e=1$ and $b(q)>u$. Equation (1) bounds the sum of the exponents $e(q)$ over all path ends by four. Inserting both correction factors, each at least one, bounds their entire contribution by

$$
u^4\frac{b(19)}u\frac{b(79)}u=b(19)b(79)u^2.
$$

Combining both estimates gives

$$
\prod_{p\in P}g(p)\le
\frac{10924}{8191}\frac{512}{411}\frac{2048}{1947}\frac{112}{111}
\frac{2048}{2047}\frac{56}{51}\frac{320}{313}
\left(\frac{251}{250}\right)^2
<\frac{625}{313}\frac{8192}{8193}.
$$

Equation (1) says that this product equals $(625/313)2^m/(2^m+1)$. As $m\ge13$, its value is at least the right side, a contradiction.

The same restriction gives the exponent bound in hypotheses H2, H3 and H4 of [the four-case reduction](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2). The case $m\equiv2\pmod4$ includes Wall’s known example with $m=18$. The general [finiteness conjecture](https://www.erdosproblems.com/1052) also allows other repeated odd parts.
