# A counting obstruction to removing the largest prime power

A possible route to an exact $2n$ product cover is to choose one prime-power companion $Q_a$ per input, and match the inputs to distinct interval elements divisible by $a/Q_a$. The companion-cover lemma then finishes the argument. Choosing the companion by size can make this matching impossible.

**Proposition.** For arbitrarily large $M$ there are a set $A\subseteq[1,M]$ and an interval $I$ of $M$ consecutive positive integers for which any assignment of distinct representatives leaves at least
\[
 (2\mathrm e^{-\gamma}-1+o(1))\, M/\log M
\]
inputs unmatched if the representative for $a$ must be divisible by $a/Q_a$ and $Q_a$ must be a prime power dividing $a$ at least as large as every prime dividing $a/Q_a$. The same conclusion holds when the companion must be a power of the largest prime divisor, regardless of its exponent.

Take $A$ to be all integers up to $M$ having at least two distinct prime divisors. Its size is $M-1-\Pi_*(M)$, where $\Pi_*$ counts prime powers. Every permitted $a/Q_a$ is greater than one and has a prime divisor at most $\sqrt M$. Indeed, a larger prime in the cofactor and a companion at least that large would give $a>M$. When a power of the largest prime is removed, at least one other, smaller prime survives and is at most $\sqrt M$. Consequently every admissible representative has a prime divisor at most $\sqrt M$.

Average over the starting residues of $I$ modulo the product of primes up to $\sqrt M$. The mean number of interval elements with no prime divisor up to $\sqrt M$ is exactly $M\prod_{p\le\sqrt M}(1-1/p)$, so a shift attains at least that mean. Mertens' product theorem and the prime number theorem give the displayed deficiency. One may take $M$ through multiples of six so it belongs to $A$.

For an explicit witness take $M=1{,}000{,}000$ and $I=\{1{,}000{,}000{,}029{,}682,\ldots,1{,}000{,}001{,}029{,}681\}$. There are 78,734 prime powers in $[1,M]$, hence 921,265 inputs in $A$. Exactly 918,980 members of $I$ have a prime divisor at most 1,000. At least 2,285 of these inputs cannot receive distinct representatives by either rule. The accompanying Python file recomputes these counts with integer sieves. Here the full interval itself is already a product cover of size less than $2|A|$ because every interval of $M$ integers has product divisible by $M!$.

## Choosing the companion adaptively

For a fixed $M,I$, consider all inputs $1\le a\le M$ at once. Allow the full power of *any* prime divisor to serve as the companion. A matching for this one universal set would restrict to a matching for every input subset. The question of whether such a matching exists has the following exact reformulation.

For an upward-closed set $D$ of positive integers under divisibility, let $D^\circ$ contain every integer $a>1$ for which $a/p^{v_p(a)}\in D$ for every $p\mid a$. Include $1$ precisely when $1\in D$. Then the universal matching exists if and only if
\[
             |D^\circ\cap[1,M]|\ \le\ |D\cap I| \tag{1}
\]
for every such $D$.

For necessity, the eligible hosts of each $a\in D^\circ$ all lie in $D$ by upward closure. For sufficiency, take any set $X$ of inputs and let $D$ be the upward closure of all their eligible cofactors $a/p^{v_p(a)}$, using the cofactor $1$ for the input $1$. Then $X\subseteq D^\circ$ and $D\cap I$ is exactly its neighborhood. Inequality (1) is Hall's condition for $X$. Allowing smaller powers in addition would give no further eligible hosts since deleting the full power always gives a divisor of the smaller deletion's cofactor.

The counting obstruction concerns ordered companions. The validity of (1) for all intervals and all upward-closed sets is a separate open step in this approach. [Companion-cover implication in Lean](PrimeGapCover.lean)
