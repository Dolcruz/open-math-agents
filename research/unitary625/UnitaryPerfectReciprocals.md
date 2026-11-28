# A reciprocal-sum criterion for unitary perfect numbers

Let \(n\) be unitary perfect, let \(m=v_2(n)\), and let \(S\) be the set of odd primes whose exponents in \(n\) are at least two. Suppose

\[
                    h=\sum_{z\in S}\frac1z\le\frac1{1052}.
\]

Then either \(m\le9\), or all of the following hold.

* \(4\mid m\) and \(3\mid n\).
* Some \(z\in S\) with \(z\equiv2\pmod3\) divides \(2^m+1\).
* Every \(z\in S\) with \(z\equiv2\pmod3\) has even exponent in \(n\).

The residue conditions are those of the sparse-exception extension of Graham's theorem. The reciprocal-sum hypothesis allows arbitrarily many repeated primes, with a threshold independent of their number. [Graham's squarefree theorem](https://www.fq.math.ca/Scanned/27-4/graham.pdf) · [Sparse-exception argument, theorems `master`, `big`, and `two_adic_le_nine_of_sparse_nonsimple`](https://github.com/lefttosolve2/open-math-agents/blob/c391ca0f38c7d53d980c818d8c65771578421d0b/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean)

## The contribution of the repeated primes

In the prime paths of Graham's argument, let \(L\) be the set of path ends for which the odd part of \(q+1\) exceeds one. Every such end has a unique expression

\[
              q+1=2^i d,\qquad i\ge1,\quad d>1,
\]

where all prime factors of the odd integer \(d\) belong to \(S\). The pairs \((i,d)\) for distinct ends are distinct. The maximal weight of the path ending at \(q\) is \(T(q)=(q+1)/(q-1)\). Put \(E=\prod_{z\in S}(1-1/z)^{-1}\). Summing over all permitted pairs gives

\[
 \sum_{q\in L}\frac2{q+1}
 \le \sum_{i\ge1}\frac{2}{2^i}
       \sum_{\substack{d>1\\p\mid d\Rightarrow p\in S\ (p\text{ prime})}}\frac1d
 =2(E-1)\le\frac{2h}{1-h}.
\]

The equality follows from unique factorization and a finite product of geometric series. The final inequality follows by multiplying \(1-1/z\) and using \(\prod(1-x_i)\ge1-\sum x_i\) for \(0\le x_i\le1\). Applying the same inequality to \(x_q=2/(q+1)\) gives

\[
                \prod_{q\in L}T(q)
                \le\frac{1-h}{1-3h}.
\]

The repeated prime powers themselves contribute

\[
  \prod_{z\in S}(1+z^{-v_z(n)})
  \le \prod_{z\in S}(1-z^{-2})^{-1}
  \le \frac1{1-\sum_{z\in S}z^{-2}}
  \le \frac1{1-h^2}.
\]

Their combined contribution with the paths in \(L\) is therefore at most

\[
 \frac1{(1+h)(1-3h)}\le
 \frac{1052^2}{1053\cdot1049}<\frac{2101}{2097}.
\]

The denominator is \(1-2h-3h^2\), which decreases over this interval. At the endpoint the strict inequality follows from \(2101\cdot1053\cdot1049-2097\cdot1052^2=9\).

## Substitution in the path argument

In the cited proof of `master`, the product over the ends in \(L\) is bounded in `hzleaves`. It is multiplied by the abundancy of the repeated prime powers in the final estimate. The preceding inequality supplies exactly their joint upper bound of \(2101/2097\). The estimate `hmleaves` for the remaining ends uses only primes of the form \(2^i-1\). Every \(z\in S\) is at least 1052, so all primality and exclusion tests for integers below 128 in the case analysis apply. The structural divisibility identities use the actual set of repeated primes. The four residue classes of \(m\) in `big` now give the stated alternative.

In particular, if \(4\nmid m\), then \(m\ge10\) forces \(\sum_{z\in S} 1/z>1/1052\).
