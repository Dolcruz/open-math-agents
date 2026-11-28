# Interval product covers for inputs with a large smooth part

For $z\ge2$, write $s_z(a)=\prod_{p\le z}p^{v_p(a)}$. Let $I$ be any interval of $M$ consecutive positive integers, and let $A\subseteq[1,M]$. Write $n=|A|$.

**Theorem.** Set $z=\exp(\sqrt{\log M})$. For all sufficiently large $M$, if every $a\in A$ satisfies
\[
                a\le\sqrt M\qquad\text{or}\qquad
                s_z(a)\ge M^{2/\log\log M},                         \tag{1}
\]
then there is a subset of $I$ of size at most $2n$ whose product is divisible by $\prod A$. In fact one slot suffices in the budget for each input at most $\sqrt M$, and two slots for each remaining input. All the prime powers above $z$ are unrestricted, including their number, and no interval of primes is forbidden. This also covers every set of $z$-smooth inputs.

One can instead use $z=M^{1/\log\log M}$ and the sufficient lower bound $s_z(a)\ge M^{4/\log\log\log M}$. The claims are asymptotic; the displayed exponents drop below $1$ only at large $M$.

## A rare-divisor estimate

For $0<t<1/2$ define
\[
 H_z(B;t)= B^{-t}\prod_{p\le z}\frac{1-1/p}{1-p^{t-1}}.
\]
For every $Z\ge1$, the number of integers $m\le Z$ with $s_z(m)\ge B$ is at most $ZH_z(B;t)$. Expand $s_z(m)^t$ as a sum over smooth divisors of $m$ with nonnegative multiplicative coefficients, the coefficient at $p^j$ being $p^{jt}-p^{(j-1)t}$ for $j\ge1$. Each divisor $d$ occurs at most $Z/d$ times in the prefix. The resulting Euler product is the one displayed above.

Write $U=\log M/\log z$ and choose $t=0.9\log U/\log z$. For both cutoffs in the theorem $U\to\infty$ and $t\to0$. The logarithm of the normalized Euler product is $o(U)$. Indeed it is $O(\sum_{p\le z}(p^t-1)/p)$ since $t<1/2$. Now $p^t-1\le t z^t\log p$ and $\sum_{p\le z}(\log p)/p=O(\log z)$ by the Chebyshev bound and partial summation. Thus the logarithm is $O(U^{0.9}\log U)=o(U)$.

Let $S$ denote the stated lower bound on the smooth part for the chosen cutoff, and put $B=\sqrt S/z$ and $\rho=H_z(B;t)$. Then
\[
 \log B/\log z\longrightarrow\infty,\qquad
                   2^{(U+1)/2}\,\rho\log z=o(1).                    \tag{2}
\]
For the first cutoff $U=\sqrt{\log M}$ and $\log\log M=2\log U$. Thus $t\log B=(0.45+o(1))U$, whereas $(\log2)U/2=(0.3466\ldots)U$ and $\log\log z=o(U)$. For the second cutoff $U=\log\log M$, $t\log B=(1.8+o(1))U$ and $\log\log z\le U$. Both cases give (2).

## Splitting inputs

For a large input write $s=s_z(a)$. Split $s=c_1c_2$ by taking small prime factors, with repetitions, until the first partial product would exceed $\sqrt s$. Both $c_1,c_2$ are at least $\sqrt s/z\ge B$. A small prime may occur in both. Start two factors at $c_1,c_2$. Take the full prime powers of $a/s$ in decreasing numerical order and multiply each into the currently smaller factor, breaking ties arbitrarily. Denote a final factor by $D=cd$ with $c$ its smooth part. Call each of the two occurrences a row. For a small input $a\le\sqrt M$ take a single row $D=a=cd$ with $c=s_z(a)$.

When $d>1$ and $v$ is its smallest full prime power, the last rough power put into this row was $v$. Immediately before that placement its factor was at most the other factor, which can only grow afterwards. Consequently $D^2\le av\le Mv$. For small inputs $D^2\le M$. In either case $D^2\le Mg$ for every $g>1$ that is a product of one or more full prime-power components of $d$. If $k=\omega(d)>0$, then $D\ge v^k$ and $v>z$, so $k\le(U+1)/2$.

## Host lists and their intersections

Separate hosts by their exact smooth part $c$. A row with $d>1$ chooses a host $b=cdh$ where $h$ is coprime to all primes through $z$ and to $d$. These hosts have exactly the required exponent at every rough prime of the row. For each large row put $L=M/(cd)$. Its complementary row has smooth part at least $B$, hence $L\ge B$. For small rows $L\ge\sqrt M$. Uniformly the list size is $\gg L/\log z$. Indeed the one-dimensional fundamental lemma gives this lower bound for quotients avoiding primes through $z$ in any interval of length $L$ when $\log L/\log z\to\infty$. The excluded rough primes of $d$ remove at most $k(L/z+1)=o(L/\log z)$ for these cutoffs. The same sieve gives an upper bound $O(T/\log z)$ for rough quotients in any interval of length $T\ge B$. These estimates allow integer rounding. [Friedlander and Iwaniec, *Opera de Cribro*, fundamental lemma and upper-bound sieve](https://doi.org/10.1090/coll/057)

Make independent uniform choices from all nonempty rough-row lists. Only two rows in the same cell $c$ with a common rough prime need to avoid choosing the same host. Write them $cd,cf$, put $X=M/c$, and let $g=\gcd(d,f)>1$. A collision is possible only if the exponents at all common rough primes agree, so $g$ is a product of full components of each label. By the preceding balance inequalities $(cd)^2,(cf)^2\le Mg$. Hence the joint quotient length is
\[
             T=\frac{M}{c\,\operatorname{lcm}(d,f)}
               =\frac{Mg}{cdf}\ge c.
\]
If either row is large then $c\ge B$. The intersection of the lists has at most $O(T/\log z)$ members by the upper sieve. Dividing by the two list sizes bounds the collision probability by $O((g/X)\log z)$. For two small rows one may always use $O((g/X)(\log z)^2)$, since $T\ge c\ge1$.

Fix a row and one of its possible $g>1$. At most $2\rho X/g$ large rows have this $c$ and contain $g$. Indeed their distinct parents are multiples of $cg$ and, after dividing by $cg$, retain a smooth divisor of size at least $B$ from the other row. Apply the rare-divisor estimate with $Z=X/g$ and allow two rows per parent. Small rows containing $cg$ number at most $\sqrt M/(cg)=(X/g)/\sqrt M$. Summing the probabilities over all neighbors of the fixed row gives
\[
 O\!\left(2^{(U+1)/2}\left(\rho\log z+
                                  (\log z)^2/\sqrt M\right)\right)=o(1). \tag{3}
\]
This summation groups potential collisions by their exact gcd, with an upper bound by all parents containing that gcd. Rows from the same input have disjoint rough prime supports.

Now use the asymmetric Lovász local lemma. Two pair events are independent of any collection of events with disjoint row indices. Give each positive-probability event $E$ weight $2\Pr(E)$. By (3), the sum of the weights in its dependency neighborhood is $o(1)$, uniformly in the pair. The product of the complementary weights is at least one minus their sum, hence at least $1/2$ for large $M$. All events are therefore avoided simultaneously. [Moser and Tardos, Theorem 1.1](https://arxiv.org/abs/0903.0544)

## Supplying the smooth factors

Let $N_c$ be the number of rows with smooth part $c$, including those with $d=1$. The same parent count with $g=1$ gives $N_c\le 2\rho X+X/\sqrt M$. The whole cell of hosts with exact smooth part $c$ has $\gg X/\log z$ members: for a nonempty cell of rows $X\ge B$ or $X\ge\sqrt M$. Thus it has at least $N_c$ hosts.

Within each cell collect the rough representatives and pad their union to exactly $N_c$ distinct hosts. These cover all $N_c$ copies of $c$, even when the two smooth parts of one input share a prime. Rows using the same representative have pairwise coprime rough labels, so the representative supplies their product. Different cells are disjoint. Multiplication proves the claimed divisibility with one slot per row. The numerical bounds in (2) serve only to guarantee (3) and the cell counts.
