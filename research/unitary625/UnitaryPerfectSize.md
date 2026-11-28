# Unitary perfect numbers through \(10^{100}\)

**Theorem.** The solutions of \(\sigma^*(n)=2n\) in \(1\le n\le10^{100}\) are

\[
6,\quad60,\quad90,\quad87360,\quad146361946186458562560000.
\]

This calculation allows any number of distinct prime divisors. Wall proved that the last displayed number was the fifth in increasing order. [Wall, *The Fifth Unitary Perfect Number*](https://doi.org/10.4153/CMB-1975-021-9)

## Exhaustion by forced divisors

Write \(g(x)=1+1/x\). The exact prime powers \(x=p^{v_p(n)}\) of a solution satisfy \(\prod g(x)=2\). A solution must be even. An odd number with at least two distinct prime factors has unitary divisor sum divisible by four, whereas twice an odd number is 2 modulo four. A single prime power and the integer 1 both fail the equation.

Fix the binary component \(x=2^m\). Its odd successor \(x+1\) divides the odd part of \(n\), so \(x(x+1)\le n\). This leaves finitely many starting values for any chosen upper bound \(L\).

At a node let \(P\) be the product of the selected exact prime powers. Keep the required abundance of the remaining components as the reduced fraction

\[
\frac ND=\frac{2}{\prod_{x\ \mathrm{selected}}g(x)}.
\]

Since the denominator on the right-hand side of \(N/D=\prod_{y\ \mathrm{remaining}}(y+1)/y\) divides the product of the remaining components after reduction, \(D\mid n/P\). Thus \(P D\le L\) and \(\gcd(P,D)=1\) are necessary. If \(N<D\), the branch is impossible. If \(N=D\), exactly the empty remainder works. Otherwise \(1<N/D<2\), because the binary component already contributes more than one. Hence \(D>1\).

Choose any prime \(p\mid D\), writing \(f=v_p(D)\). Its exact power \(p^e\) in the answer satisfies

\[
 p^f\le p^e\le p^f\left\lfloor\frac{L}{PD}\right\rfloor.
\]

For each such exponent replace \(P\) by \(Pp^e\) and reduce \(Np^e/[D(p^e+1)]\). Each branch increases \(P\). Every solution has exactly one possible choice of exponent at each node. The checker chooses the largest prime factor of \(D\).

## Abundance bound for pruning

Every remaining component is odd. Its successor is even, and \(D\) is odd at every viable node. Thus there are at most \(v_2(N)\) remaining components. For a required prime \(p\mid D\), its abundance is at most \(g(p^{v_p(D)})\). The product of all additional bases divides \(n/(PD)\). In increasing order these bases are at least the successive odd primes outside the divisors of \(PD\). Include their abundances until their product would exceed \(L/(PD)\) or the number of remaining slots is exhausted. This overestimates the attainable abundance, since \(g\) decreases. Discard the branch only when the upper bound is strictly below \(N/D\).

## Reproduction

The search at \(L=10^{100}\) visited **1,202,513** nodes. At \(L=10^{80}\) it visited **278,954**. Both returned exactly the displayed five integers. All comparisons use integer arithmetic. Each reported factorization is checked by multiplication and recursive Lucas primality certification. The checker independently recomputes the defining equality for every returned solution. [Search program](unitary_size_search.py) · [Factorization certificates](unitary625_small.py)

```sh
python unitary_size_search.py 100
```
