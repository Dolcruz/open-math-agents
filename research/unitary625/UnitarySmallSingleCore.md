# Unitary perfect numbers with a single odd square, cube or fourth power

Suppose the only odd prime occurring more than once in a unitary perfect integer \(n\) is \(z\), and its exponent is \(e\). For \(2\le e\le4\) the complete list is

| \(e\) | \(z\) | \(n\) |
|---:|---:|---:|
| 2 | 3 | 90 |
| 3 | — | no solutions |
| 4 | 5 | 146361946186458562560000 |

The proof combines an earlier bound \(z\le619\), a finite computation with an upper bound valid for arbitrarily large missing primes, and the prior classification of the \(5^4\) case. The computation below independently covers every odd prime \(z<2100\). The global bound and this computation are computer-assisted arguments. The preceding [ternary multiplicity classification](UnitaryCubicLayers.lean) has a separate Lean proof. [Bound for the sole repeated prime](UnitaryPerfectSinglePrime.md) · [Classification for the core 625](Unitary625Even.md) · [Earlier competition proof for the core 25](https://github.com/lefttosolve2/open-math-agents/pull/35099)

It follows that the unitary perfect integers for which the repeated odd prime powers have at most three prime factors in total, counted with multiplicity, are exactly \(6,60,90,87360\). At total multiplicity four, every example other than Wall’s number would need two distinct repeated odd primes, each with exponent two. Indeed the positive repeated exponents are all at least two. Graham classified the squarefree odd parts, and Wall verified the fifth example. [Graham, *Unitary Perfect Numbers with Squarefree Odd Part*](https://www.fq.math.ca/Scanned/27-4/graham.pdf) · [Wall, *The Fifth Unitary Perfect Number*](https://doi.org/10.4153/CMB-1975-021-9)

## The certificate

Write \(a=v_2(n)\), \(c=z^e\), and let \(P\) be the other odd primes dividing \(n\). The unitary divisor identity reads
\[
 (2^a+1)(c+1)\prod_{p\in P}(p+1)=2^{a+1}c\prod_{p\in P}p.
\]
Every ordinary prime \(p\in P\) occurs just once on the right. Factor \(c+1\), append the successors of its odd prime divisors other than \(z\), and repeat. If an ordinary prime is supplied twice, the case is impossible. The surviving bases among all 316 odd primes below 2100 are listed below. The final column counts the nodes in the large-exponent search, omitting the independently classified \(5^4\) case.

| \(e\) | Bases surviving the forced factors | Nodes |
|---:|---|---:|
| 2 | 3, 5, 11, 31, 139, 179, 181, 199, 271, 349, 499, 1439 | 47,610 |
| 3 | 3, 7, 13 | 764 |
| 4 | 3, 5, 7, 11 | 118 |

For \(1\le a<128\), include \(2^a+1\) as a second initial source. Both sources together determine every ordinary prime. Otherwise the largest missing ordinary prime would have to divide a successor of another missing prime, which is impossible since every odd prime divisor of a successor \(p+1\) is strictly smaller than \(p\). Check the exact number of factors of \(z\) supplied, then multiply the integer factors on both sides. Only the two displayed numbers pass. Each factorization used here is verified by multiplication and recursive Lucas primality certificates.

For \(a\ge128\), let \(X\) be the ordinary primes already known, \(O\subseteq X\) those still available to divide a successor, and \(j\) the remaining allowed multiplicity of \(z\). Define
\[
 R=\frac{c+1}{2c}\prod_{p\in X}\frac{p+1}{p},\qquad t=|O|+j.
\]
A completion has \(R<1\) and must reach at least \(2^{128}/(2^{128}+1)\) after inclusion of the missing ordinary primes. If all missing primes are at least \(B\ge5\), their combined product is at most
\[
 \left(\frac{B+1}{B-1}\right)^t\frac{B+1}{B-3}.
\]
This follows by arranging the missing ordinary primes into disjoint paths. At most \(t\) endpoints can use an available prime or a copy of \(z\). All other endpoints are distinct Mersenne primes. The bound uses the whole geometric tail of possible Mersenne exponents. [Path estimate and its proof](Unitary625Even.md#how-the-search-covers-arbitrarily-large-primes)

At each node the program verifies a finite threshold beyond which this upper bound excludes every possible completion. Below the threshold, the least missing prime must have the form \(2^i z^k\prod_{d\in D}d-1\), where \(i\ge1\), \(0\le k\le j\), and \(D\subseteq O\). The search visits every such candidate that passes a compositeness test and the product bounds. A candidate discarded as composite has a verifiable witness. A possible prime can safely generate an extra branch. All pruning inequalities are integer comparisons. No cutoff on the size of \(n\) or of its ordinary prime divisors enters the result. [Executable certificate](unitary_small_single_core.py)
