# Typical inputs in the Erdős–Surányi interval product problem

Fix $n$ and $M\ge n+1$. Choose $A$ uniformly from the $n$-element subsets of $\{2,\ldots,M\}$ that contain $M$. Let $\tau(A,I)$ be the minimum number of elements of a length-$M$ positive integer interval $I$ whose product is divisible by the input product.

**Theorem.** There is an absolute $c>0$ such that, for all sufficiently large $n$ and every admissible $M$,

$$
 \Pr_A\!\left[\exists I:\ \tau(A,I)>2n\right]
 \le \exp\!\left(-c\,n/(\log n)^2\right).
$$

More generally, for any fixed $R>1$ and $\epsilon>0$, uniformly for $n+1\le M\le n^R$, the probability that some interval requires more than $(1+\log R+\epsilon)n$ elements is at most $\exp(-c_{R,\epsilon}n/(\log n)^2)$. All logarithms are natural. The input set is the only source of randomness. One input estimate handles all shifts at once.

## A deterministic inequality

Write $N_A(d)$ for the number of input multiples of $d$. For primes $p\le n$, define

$$
 e_p=\max_{j\ge1}\bigl(N_A(p^j)-\lfloor n/p^j\rfloor\bigr)_+.
$$

Take a block of $n$ consecutive entries in $I$. For each small prime $p$, at most $e_p$ extra entries suffice. Add an unused multiple of the highest deficient power of $p$. Such a multiple exists since $I$ has at least as many multiples of every integer as $[1,M]$. This step reduces each positive layer deficit for that prime by one. For a prime $p>n$, at most $N_A(p)$ additions suffice by the same argument. Taking the union of the extra entries preserves all layer inequalities. Thus, for every shift,

$$
 \tau(A,I)\le n+G(A),\qquad
 G(A)=\sum_{p\le n}e_p+\sum_{n<p\le M}N_A(p).
$$

The finite inequality is DenseIntervalCover.layered_incidence in QuadraticLayers.lean. The exponent-zero layer in its Lean statement is automatic from $|A|=n$. If $M\le n^2$, each input has at most one distinct prime divisor above $n$, so the second sum is at most $n$. DenseIntervalCover.quadratic_layers verifies this consequence.

## Expected excess

Write $A=\{M\}\cup A'$, where $A'$ is a uniform $(n-1)$-subset of $[2,M-1]$. For $d=p^j>1$, $X_d=N_{A'}(d)$ is hypergeometric and

$$
 \mathbb E X_d=\frac{(n-1)\lfloor(M-1)/d\rfloor}{M-2}
 \le n/d,\qquad \operatorname{Var}X_d\le\mathbb E X_d.
$$

The mean bound uses $M\ge n+1$. The variance follows from the nonpositive covariance of distinct inclusion indicators. The fixed element $M$ adds at most one to a layer. Accounting also for the floor, $e_p\le 2+\sum_{j\ge1}(X_{p^j}-\mathbb E X_{p^j})_+$. Cauchy–Schwarz bounds each expected summand by $\sqrt{n/p^j}$. Consequently

$$
 \mathbb E\sum_{p\le n}e_p
 \le 2\pi(n)+\sqrt n\sum_{p\le n}\frac1{\sqrt p-1}
 = O(n/\log n).
$$

The last estimate follows by partial summation from $\pi(x)\ll x/\log x$. Among primes above $n$, the fixed input $M\le n^R$ contributes at most $R$ distinct factors. Mertens' prime reciprocal sum gives, uniformly in this range,

$$
 \mathbb E\sum_{n<p\le M}N_A(p)
 \le R+n\sum_{n<p\le n^R}\frac1p
 \le (\log R+o(1))n.
$$

## Concentration and the remaining lengths

Replacing one member of $A'$ changes $G$ by at most $2\log M/\log 2$. Only prime divisors of the removed or inserted element can contribute. Each affected small prime changes its maximum layer excess by at most one, and each affected large prime changes its count by at most one.

Expose the $n-1$ samples in order, without replacement. Conditional completions after two different possible next samples can be paired by transposing those two values in the rest of the random ordering. The resulting sets differ by at most one replacement. Each increment of the exposure martingale for $G$ is therefore bounded in absolute value by $2\log M/\log 2$. Azuma's inequality for a deviation of $\epsilon n/2$, together with the mean estimate and $\log M\le R\log n$, proves the stated bound for $M\le n^R$.

Take $R=9/4$ and $\epsilon=(1-\log(9/4))/2>0$. The threshold in that range is strictly below $2n$. For $M>n^{9/4}$ and all sufficiently large $n$ we have $M\ge(n+3)^2$, where Hu proves $\tau(A,I)\le2n$ for every input set. This completes the uniform typical-input theorem. The probabilistic and asymptotic deductions here are written arguments. The unconditional prize question still requires a bound for every exceptional input. [Hu, Theorem 2](https://aixiv.science/abs/aixiv.261127.000002) · [Erdős, 1992, p. 35](https://hrj.episciences.org/125/pdf)
