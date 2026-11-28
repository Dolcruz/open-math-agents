# Repeated odd primes at odd binary exponents

**Theorem.** Let \(n\) be unitary perfect, let \(v_2(n)\) be odd, and suppose \(9\nmid n\) and \(25\nmid n\). Either \(n=6\), or at least four odd primes have squares dividing \(n\). In increasing order, write those repeated primes as \(z_1,\ldots,z_k\). Then

\[
     \sum_{i>1}\frac1{z_i}>\frac1{28},\qquad
     \sum_{i>2}\frac1{z_i}>\frac1{150},\qquad
     \sum_{i>3}\frac1{z_i}>\frac1{4096}.
\]

The proof uses the unitary divisor sum \(\sigma^*(n)=\prod_{p^a\parallel n}(p^a+1)=2n\). [Prime paths in Graham's squarefree classification](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf) · [Exact arithmetic for this theorem](unitary_odd_repeats.py)

Write \(m=v_2(n)\). The binary factor \(2^m+1\) supplies the sole copy of 3 on the left of the balance. Hence 3 is simple, and every other simple odd prime is 1 modulo 3. In particular 5 is absent. Every odd prime power contributes at least one factor of 2 to the left, and \(3+1\) contributes two. There are at most \(m-1\) odd prime powers other than 3. Thus \(m=1\) gives 6. For \(m=3,5,7,9\), bound the remaining abundance factors by the first \(m-1\) terms \(1+1/p\) for \(p=7,13,19,31,37,43,61,67\). These are the largest permitted factors: any additional prime that is 2 modulo 3 must occur to at least the second power and is at least 11. After multiplying by \((4/3)(1+2^{-m})\), the four bounds are respectively \(24/13,14080/7657,28160/14911,163722240/84531421\), all below two.

Suppose henceforth that \(m\ge10\). Put \(T(q)=(q+1)/(q-1)\), \(g(q)=(q+1)/q\). In the set of simple primes other than 3, choose for each \(q\) one simple prime divisor of \(q+1\) if present. Each chosen divisor occurs only once in the balance. These edges form disjoint paths, since the divisor is smaller than \(q\). If \(p\) is the next larger vertex above \(q\), then \(p+1\) is an even multiple of \(q\), so \(p\ge 2q-1\). The identity \(g(q)T(2q-1)=T(q)\) bounds a whole path by \(T(q)\) at its smallest vertex. Each such vertex has the form \(2^i d-1\), where all primes dividing the odd integer \(d\) are repeated. Since the vertex is 1 modulo 3, \(2^id\equiv2\pmod3\).

For \(d=1\) the first possible vertices are 7, 31 and 127. The path at 7 has weight at most \(64/51\). Its next vertex can be 13 or is at least 41. Above 13 the first three candidates 25, 51 and 77 are composite. Therefore its weight is at most \(g(7)\max(T(41),g(13)T(103))\). At 31 the same argument gives \(g(31)\max(T(123),g(61)T(487))=256/243\), since 121, 243 and 365 are composite. At 127, the candidate 253 is composite, giving \(g(127)T(507)=256/253\). For the remaining Mersenne vertices \(i\ge11\). Summing \(2/2^i\) gives at most \(1/512\), and \(\prod(1-a_i)\ge1-\sum a_i\) bounds their total weight by \(512/511\). Including 3 and the binary prime power bounds this part of the abundance by

\[
       K=\frac43\frac{1025}{1024}\frac{64}{51}
            \frac{256}{243}\frac{256}{253}\frac{512}{511}
        =\frac{8598323200}{4806612657}.
\]

Let \(S\) be the set of repeated odd primes, \(h=\sum_{p\in S}1/p\). For each \(d>1\) supported on \(S\), exactly one parity of \(i\) gives \(2^i d\equiv2\pmod3\). The sum of \(2/2^i\) over that parity is at most \(4/3\). By the finite Euler product, \(\sum_d 1/d=\prod_{p\in S}(1-1/p)^{-1}\le(1-h)^{-1}\) for \(h<1\). Thus the loss \(\sum 2/(2^i d)\) for these vertices is at most \((4/3)h/(1-h)\). A loss \(W<1\) bounds the path product by \((1-W)^{-1}\). The repeated powers themselves contribute at most \((1-h^2)^{-1}\). If \(S\) is empty this already contradicts \(K<2\). For \(z=\min S\ge29\), suppose the sum beyond \(z\) is at most \(1/28\). Then \(h\le H=1/29+1/28\), and the total abundance is at most

\[
       \frac{K}{(1+H)(1-7H/3)}<2.
\]

For \(z=7,11,13,17,19,23\), separate the smallest repeated prime. Write \(\delta=1/28\). The contribution of the other repeated powers is at most \((1-\delta^2)^{-1}\). For a path end involving at least one of these other primes, sum the powers of \(z\) separately. Its class has total loss at most

\[
            \frac{4z}{3(z-1)}\frac{\delta}{1-\delta}.
\]

The remaining ends are exactly among \(q=2^i z^j-1\). The certificate bounds their product with rational arithmetic. For \(2^i z^j\le2^{14}\), discard composite vertices, 1, 3, \(z\) and vertices outside residue 1 modulo 3. For each remaining vertex, bound the next three edges recursively: test \(2q-1,4q-1,6q-1\) and use \(T(8q-1)\) for every larger possibility. At the end of the three edges use \(T\). Beyond \(2^{14}\) sum every term \(2/(2^i z^j)\) by geometric series, including composite candidates. Including all these factors, 3, the binary factor, and \(1+z^{-2}\), the following integers bound 10,000 times the total abundance from above.

| \(z\) | 7 | 11 | 13 | 17 | 19 | 23 |
|---|---:|---:|---:|---:|---:|---:|
| Upper bound | 17335 | 19737 | 18249 | 19477 | 19963 | 18973 |

Each is below 20,000. This proves the first inequality for any number of repeated primes.

## Removing the two or three smallest primes

For a fixed set \(B\) of initial repeated primes, let \(\delta\) bound the reciprocal sum of the others. For ends involving one of these other primes, the loss is at most

\[
        \frac43\frac{\delta}{1-\delta}\prod_{b\in B}\frac{b}{b-1}.
\]

For the remaining ends, sum over \(2^i\prod_{b\in B}b^{j_b}\). The same finite calculation and geometric tail apply in each variable. The contribution of the specified repeated powers is at most \(\prod_{b\in B}(1+b^{-2})\).

Suppose the sum after the second prime is at most \(1/150\). The first inequality forces \(z_2<37\) because \(1/37+1/150<1/28\). There are 28 pairs among the primes from 7 to 31. The greatest abundance bound is at \((11,19)\) and is at most \(199979/100000<2\). This proves the second inequality.

Suppose next that the sum after the third prime is at most \(1/4096\). The second inequality forces \(z_3<157\). The first requires \(1/z_2+1/z_3+1/4096>1/28\). Of the 1,135 triples satisfying these tests, five require a sharper path bound. For a path continuing from a simple prime \(p\) to \(q=kp-1\), both vertices are 1 modulo 3. Therefore \(k\equiv2\pmod6\). Check these multipliers through 98 and use \(T(104p-1)\) beyond them. No multiplier can contain \(p\). Every odd prime divisor of \(k\) outside \(B\) must be 1 modulo 3 and occur only once, since every additional repeated prime is at least 4096. This improved estimate leaves only \(B=\{11,17,19\}\).

For this triple, 5 is absent. An odd exponent at 17 is impossible because 3 divides \(17+1\), and exponent 2 would force 5 from \(17^2+1\). An odd exponent at 19 would force 5 from \(19+1\). Exponent 2 at 19 forces 181 from \(19^2+1\); then \(181+1=2\cdot7\cdot13\) and \(13+1=2\cdot7\) supply 7 twice. Each of 7, 13 and 181 is simple if present, since all additional repeated primes are at least 4096. Thus the exponents at 17 and 19 are at least four.

The exponent at 11 is even, since 3 already occurs in the binary seed. If it is at least four, the tighter prime-power factors give abundance at most \(198732/100000\). If it is two, \(11^2+1=2\cdot61\) supplies 61 and \(61+1=2\cdot31\) supplies 31. Both primes are simple; no other successor can contain 31 or 61. The path at 31 therefore has exactly the two vertices 31 and 61 and weight \(g(31)g(61)\). The resulting bound is at most \(199924/100000\). This proves the third inequality.
