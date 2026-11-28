# Interval product covers with prescribed prime-factor counts

Write $v=\log\log M$, $u=\log\log v$, $z=M^{1/u}$ and let $M$ tend to infinity. Let $\mathcal P$ be any family of at most $\log v$ sets of primes through $z$. The sets may overlap and may depend on the entire input. For $P\in\mathcal P$ put
\[
 \mu_P=\sum_{p\in P}\frac1p,\qquad m_P(a)=\#\{p\in P:p\mid a\},
 \qquad D_P=256\big(\sqrt{(\mu_P+1)u}+u\big).
\]
Let $E$ consist of the inputs $a\in A\subseteq[1,M]$ satisfying both
\[
 |\omega(a)-v|<20\sqrt{vu}
 \quad\text{and}\quad
 |m_P(a)-\mu_P|<D_P\ \text{for every }P\in\mathcal P .
\]
For every interval $I$ of $M$ consecutive positive integers, its minimum product-cover size satisfies
\[
 \tau(A,I)\le (2+o(1))|A|+\sum_{a\in E}(\omega(a)-2)_+ .
\]
The error is uniform in the family and in the shift. In particular the asymptotic two-per-input bound allows different members of the same input set to have exceptional divisibility patterns on different prime sets, even when their total numbers of prime divisors lie in the central window.

## Pair primes within each type

Use the high-count and near-single-power constructions of the [factor-count theorem](FactorCountWindow.md) once, on their reserved interval blocks. Assign each other eligible input either to its total-count test, or to one family member for which it violates the displayed strict inequality. Inputs satisfying all tests are charged individually at the end. In a group for $P$, form the random paired coloring separately in the increasing lists of $P$ and of its complement among the primes through $z$. Give an unpaired last prime in either list an independent fair color. For either type, at every cutoff, the sum of the signed reciprocal differences has absolute value at most the reciprocal of its first prime. Indeed the sum of the absolute within-pair differences, including any unmatched last reciprocal, is bounded by the first reciprocal by telescoping. In particular the full red reciprocal mass up to $w$ is $\tfrac12\log\log w+O(1)$, and the blue reciprocal mass of $P$ is $\mu_P/2+O(1)$.

Abbreviate $\mu=\mu_P$, $D=D_P$, and $m=m_P(a)$. The red marked count has mean $m/2$ and variance at most $m/4$. The blue count is its complement in $m$. For $|m-\mu|\ge D$, the probability of a discrepancy from the mean exceeding $|m-\mu|/4$ is at most $4m/(m-\mu)^2=o(1)$ uniformly, since $m/(m-\mu)^2\le \mu/D^2+1/D$. Both counts are then at least $\mu/2+D/4$ in the upper case, or at most $\mu/2-D/4$ in the lower case. The size test for the two smooth factors still succeeds with probability at least $1/3-o(1)$: its proof uses only that the pair orientations are independent and opposite. Thus the joint suitability probability is at least $1/4$. As in the total-count proof, use $\lceil16\log v\rceil$ colorings for each group. Summing expectations over the groups leaves at most $|A|(3/4)^{\lceil16\log v\rceil}$ failures for some simultaneous choice. Their prime-by-prime repair uses $o(|A|)$ slots. Including the total-count test, the number of blocks is $H=O((\log v)^2)$.

## The marked tail after division by a row

Let $Z\ge z$. Bound the number of parents after dividing out a red smooth part and a product of its rough components. Their remaining factors avoid the red small primes and retain the blue marked tail. In the nonnegative multiplicative mean estimate of the [factor-count theorem](FactorCountWindow.md), put $F(p^j)=0$ on red small primes, $F(p^j)=t$ on blue primes of $P$, and $F(p^j)=1$ elsewhere. The mean is at most
\[
 C Z(\log z)^{-1/2}\exp((t-1)\mu/2)
\]
uniformly for $1/2\le t\le3/2$. Put $s=\min(1/2,D/(8(\mu+1)))$ and $t=1\pm s$, using the direction of the tail. Markov's inequality for the blue marked count gives the additional exponential factor with combined exponent
\[
 \frac{\mu}{2}(t-1-\log t)-\frac D4|\log t|
 \le \frac{\mu s^2}{2}-\frac{Ds}{6}
 \le -\frac{5Ds}{48}.
\]
Here $t-1-\log t\le s^2$ and $|\log t|\ge 2s/3$ on this range. In either branch of the minimum $Ds\ge128u$. Thus $W_0=C e^{-12u}/\sqrt{\log z}$ bounds the parent proportion, with an absolute $C$.

The red-only sieve, full-power balance, and the short-interval dyadic sum from the total-count proof now apply unchanged. In particular the uniform incident collision probability is $O(2^u H^2 W_0\sqrt{\log z})=o(1)$ because $\log H\le2u+O(1)$. The same bound handles the original total-count blocks at this new block length. All blocks have disjoint placements before the global prime-power repairs. This proves the claimed estimate.

The summation at the short endpoint is formalized in [ColorEndpoint.lean](ColorEndpoint.lean). The [finite checks](check_color_cells.py) verify colored covers by direct integer divisibility, including hosts with prime factors of the other color, and enumerate short intersections with quotient length between one and two.
