# A bound for the sole repeated odd prime of a unitary perfect number

**Theorem.** If exactly one odd prime \(z\) divides a unitary perfect number \(n\) to exponent at least two, then \(z\le619\).

Write \(m=v_2(n)\) and \(e=v_z(n)\). The reciprocal bound gives \(z<2^{39}\). We show that every prime in the range \(619<z<2^{39}\) is impossible. [Reciprocal bound and its two arithmetic certificates](UnitaryPerfectSparse.md)

## The Fermat divisor

Suppose first that \(m\ge10\). When \(z\ge1052\), the reciprocal-sum version of the sparse-prime argument applies. For each prime \(620\le z\le1051\) the same conclusion follows by bounding its path ends individually. The non-Mersenne ends have the form \(q=2^i z^j-1\), \(i,j\ge1\). To bound their product of weights, sum \(2/(q+1)\) over the possible prime ends. The certificate tests the pairs up to a cutoff and bounds the remaining terms by geometric series, including all composite candidates in that tail. If the resulting sum is \(W\), the joint contribution with the prime power \(z^e\) is at most \((1+z^{-2})/(1-W)\). This is at most \(2101/2097\) for every prime in the indicated interval. All these \(z\) exceed 127, as required for the small-prime cases in the sparse-prime proof. [Reciprocal-sum argument](UnitaryPerfectReciprocals.md) · [Individual leaf bounds](unitary_single_leaves.py)

The remaining case has \(4\mid m\), \(z\equiv2\pmod3\), and \(e\) even. Moreover **every** prime \(r\equiv2\pmod3\) dividing \(2^m+1\) must equal \(z\). Here the quantifier follows from the simple-prime branch of the proof of `case_zero_mod_four`: given any such \(r\ne z\), the balance makes it a simple prime of \(n\). Its successor is then the unique source of 3. Since \(r\mid2^m+1\), no simple-prime successor can be divisible by \(r\). The path starting at 3 has weight at most \((4/3)(1+1/r)\). The proof excludes \(r<29\) by fourth-power residues and \(9\mid17+1\), and derives a contradiction for every \(r\ge29\) from this weight and the same bound \(2101/2097\). [Simple-prime branch of the four-case argument](https://github.com/lefttosolve2/open-math-agents/blob/c391ca0f38c7d53d980c818d8c65771578421d0b/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean)

Let \(t=v_2(m)\ge2\). The Fermat number \(F_t=2^{2^t}+1\) divides \(2^m+1\) and is 2 modulo 3. At least one of its prime factors is 2 modulo 3, so this factor must be \(z\). The order of 2 modulo \(z\) is \(2^{t+1}\), hence \(t\le37\). For each \(2\le t\le12\) the certificate checks one prime divisor of \(F_t\) that is 2 modulo 3. For \(13\le t\le37\) it sieves every integer \(z<2^{39}\) in the two congruence classes \(z\equiv1\pmod{2^{t+1}}\), \(z\equiv2\pmod3\), and tests the Fermat divisibility by modular exponentiation. The surviving pairs are

| \(t\) | 4 | 5 | 9 | 10 | 11 | 12 | 18 | 19 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(z\) | 65537 | 641 | 2424833 | 45592577 | 974849 | 114689 | 13631489 | 70525124609 | 167772161 |

The small-index witnesses are taken from the published Fermat factor table and recertified by Lucas's primality criterion. For \(z=641\), the other factor 6700417 of \(F_5\) forces a repeated source of 5 along its successor chains. This eliminates that pair for every \(m\) of the indicated valuation. [Fermat factor table](https://www.fermatsearch.org/factors/faclist.php) · [Complete bounded sieve](unitary_fermat_single.py)

## The eight fixed primes

For fixed \(z\) the least-prime descent of the reciprocal bound works without a restriction on the cutoff. Write \(R=\prod_{p\in X}(1+1/p)\) for the simple primes in a prefix. If \(p\) is the next simple prime, \(p+1\) must be a power of 2 times a power of \(z\) times a product of distinct available prefix primes. Every candidate below a given bound is thus enumerable.

For a proposed lower bound \(b\) on missing primes, replace the earlier bound on ends containing \(z\) by \(1/(1-W_z(b))\), where

\[
        W_z(b)=\sum_{\substack{i,j\ge1\\2^i z^j\ge b+1}}\frac2{2^i z^j}.
\]

This sum tends to zero as \(b\) tends to infinity and is computed exactly. For a fixed \(j\) with least qualifying exponent \(i_0\), the sum over \(i\) is \(4/(2^{i_0}z^j)\). When \(2z^j\ge b+1\) the remaining tail over \(j\) is \(2z/(z^j(z-1))\). Ends using an available prefix prime still contribute at most \(((b+1)/(b-1))^{\#\mathrm{available}}\); the Mersenne ends contribute at most \((b+1)/(b-3)\).

For \(m\ge256\), compare this upper bound times \(R\) to \(2/((1+2^{-256})(1+z^{-e_0}))\) when \(e\ge e_0\). A known exact \(e\) also gives the strict upper bound \(R<2/(1+z^{-e})\). For 65537 the three checks cover \(e=2\), \(e=4\), and \(e\ge6\). For 114689 they cover \(e=2\) and \(e\ge4\). For each of the six other primes a single check covers every \(e\ge2\). These descents terminate in respectively \((6226,8200,8041)\), \((521,526)\), and between 447 and 676 prefixes. The program excludes a composite candidate only after a verifiable compositeness witness. [Least-prime recursion](unitary_single_paths.py) · [Complete case replay](unitary_single_large.py)

For \(10\le m<256\), only \(z=65537\), \(t=4\) remains. The possible exponents are \(16,48,80,112,144,176,208,240\). Starting with the odd factors of \(2^m+1\), the forced successor chains give a collision for all but 16. At \(m=16\) use the exact binary factor \(1+2^{-16}\) in the same three checks on \(e\). The valuation identity bounds \(\sum_{p\in X}v_2(p+1)\le16\), and each check closes after 87 prefixes.

Finally \(1\le m\le9\) implies \(2^m+1\le513<z\). Its descending closure consists entirely of simple primes. There is a collision except for \(m=1,2,6\), where the forced simple primes already give abundancy two; an additional factor \(z^e\) is impossible. This proves the theorem.
