# Interval product covers for prime-pair graphs at every density

Let $A$ consist of the integers $pqk$ from any simple graph of primes $p,q>M^{1/3}$, with $1\le k\le K_{pq}\le M/(pq)$ on each edge. Write $n=|A|$. Uniformly over all graphs, heights and intervals $I$ of $M$ consecutive positive integers,
\[
                         \tau(A,I)\le 2n+O\!\left(\min\{n^2/M,M^{2/3}\}\right)\le 2n+O(nM^{-1/6})
                         \qquad (M\to\infty).
\]
There is no density assumption. If the cofactor indices on each edge instead form at most $J$ disjoint finite arithmetic progressions, each with first term coprime to its step, the bound is $2n+o(M)$ whenever $J(1+\log\log M)=o(\log M)$. This gives the relative result at every fixed positive input density in that setting. Here $\tau$ is the least number of interval elements whose product is divisible by the product of $A$.

We use the cyclic source runs and labelled head slots in the [head-prime repair argument](PrimePairHeadRepairs.md). The constants below show that its Hall cuts hold throughout the possible range of densities. All logarithms are natural.

## Maximum density and available head positions

Put $\delta=n/M$. By orienting the smaller endpoint first and summing over every possible larger endpoint,
\[
 \delta\le\sum_{M^{1/3}<p\le\sqrt M}\frac1p\sum_{p<q\le M/p}\frac1q
     \le \int_{1/3}^{1/2}\log((1-x)/x)\,\frac{dx}{x}+o(1)<0.16 .
\]
The sums are over primes. Mertens' prime reciprocal estimate gives uniform convergence of the reciprocal masses on exponent intervals in $[1/3,2/3]$; partial summation gives the integral. The integrand's numerator $\log((1-x)/x)$ is convex on this interval and lies below its secant $(3-6x)\log2$. The integral is thus at most $\log2\,(3\log(3/2)-1)<0.16$.

Write $N_q,T_q$ for the source and head demands of a vertex and $L_0$ for the number of its interval multiples. We have $(N_q+T_q)/L_0\le\log2+o(1)$ uniformly, since the reciprocal mass of the possible partner primes is at most $\log2+o(1)$ and $L_0=M/q+O(1)\to\infty$. The number $L=L_0-N_q$ available for the head slots therefore satisfies
\[
                      T_q/L\le 0.70,\qquad L\gg M/q .
\]
This follows also when $N_q>0$ since $(\lambda-x)/(1-x)\le\lambda$ for $0\le x\le\lambda\le1$.

## Quantitative source losses

At source $r$, use $B=M/r^2$, threshold $D=B^{1/2}$ and cutoff $y=B^{1/8}$ in the stopped small-prime partition. These partitions are nested in source order. In a nonempty leaf with factor $h\le D$ and last excluded prime $w\le y$, all source multiples have quotient interval length at least $M/(h\sqrt M)\ge M^{1/3}$. Moreover $w\le M^{1/24}$. Apply the dimension-one linear sieve at level $w^3$ (or at $(w+o(w))^3$ to include the last prime). The lower and upper main-term factors at parameter $3$ have ratio $f(3)/F(3)=\log2$. The total error from interval multiple remainders is $O(w^3)$, negligible relative to the quotient length divided by $\log(2w)$. For bounded $w$ use periodic counting. Since the reciprocal mass of **source** primes is at most $\log(3/2)+o(1)<\log2$, each leaf has room for all source occurrences. Thus the replacement step again gives $n$ distinct hosts and preserves all source-prime demands. [Linear sieve, Theorem 2 and formulas (10)–(11)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)

Fix a sufficiently large absolute integer $B_0$. Refine **every** stopped partition by the same residue modulo $W=\operatorname{lcm}(1,\ldots,B_0)$. Nesting is preserved. The capacity comparison still holds for all sufficiently large $M$. In a leaf $b=hm$, imposing the extra residue fixes one residue for $m$ modulo $W/\gcd(W,h)$, or gives the empty set. For a nonempty cell omit from the sieve those excluded primes dividing this modulus, since divisibility there is fixed. Every source prime is coprime to $W$ for large $M$; dividing by it gives the same main-term ratio $1/p$ and the same sieve product. The quotient interval length is still at least $M^{1/3}/W$, and the dimension-one linear sieve applies after the omission of a fixed set of primes. Thus the preceding upper/lower comparison remains strict. For $B<B_0$ all cofactor layers divide $W$, so replacements preserve every one of them exactly. Set $\eta_{rs}=0$ in these rows.

For $B\ge B_0$ and $s\le B$, let $\eta_{rs}N_r/s$ be an upper bound for the expected loss due to duplicate replacement at layer $s$. The following bounds hold simultaneously:
\[
                    \eta_{rs}\le2.1\delta,\qquad
              \sum_{s\le B,\ s\ {\rm prime\ power}}\eta_{rs}/s\le3.7\delta .
                                                                    \tag{1}
\]
For source pair $p<r$ the probability of selecting a particular common host is at most $(1+o(1))prN_pN_r/M^2$, uniformly since $p,r\le\sqrt M$. For a prime $s>y$, or a proper prime power $s$, count at most $M/(prs)+1$ troublesome hosts. Since $pr\le r^2=M/B$, this permits
\[
                 \eta_{rs}=(1+o(1))\delta(1+s/B)
\]
as an upper bound, using $\sum_{p<r}N_p\le n$.

For a prime $s\le y$, write the common host as $prs\,m$. If its leaf failed to preserve this prime, the truncated prime-log sum of $m$ through $s$ exceeds $\log D-2\log s$, as in the head-prime argument. Over an interval of real length $L'=M/(prs)\ge B/s$ its sum is at most
\[
 L'\sum_{t\le s\atop t\ {\rm prime}}\frac{\log t}{t-1}+\pi(s)\log D
              \le L'(\log s+O(1)).
\]
Here $\sum_{t\le s}(\log t)/(t-1)=\log s+O(1)$ is Mertens' weighted prime estimate; the endpoint error divided by $L'$ is $o(1)$ uniformly because $s\le B^{1/8}$. Thus use the bound $(1+o(1))\delta(\log s+C)/(\log D-2\log s)$ with a fixed absolute $C$. The denominator is at least $(\log B)/4$, and all the estimates below that improve as $B\to\infty$ hold within any fixed tolerance for $B\ge B_0$ by taking the absolute $B_0$ sufficiently large. The resulting pointwise coefficient is at most $1/2+o(1)$ times $\delta$. Its reciprocal-weighted sum is at most $(1/2+o(1))\delta$ by the weighted prime estimate through $B^{1/8}$.

The large primes contribute at most $(\log8+o(1))\delta$ to the reciprocal-weighted sum, before the $s/B$ corrections. Proper powers contribute at most $\delta(1+o(1))$, since $\sum_{\ell\ {\rm prime}}1/(\ell(\ell-1))\le1$ by telescoping over all integers $\ell\ge2$. The $s/B$ corrections total $o(\delta)$ because the number of prime powers through $B$ is $o(B)$. This proves (1), since $1/2+\log8+1<3.7$. The $o(1)$ factors can be taken uniform and enlarged to positive bounds in the definitions of $\eta_{rs}$.

## Every head-prime cut has room

Use the same auxiliary masses as in the head-prime argument, with the zero losses defined above included:
\[
 v_{qs}=\sum_{r:r\to q,\ H_{rq}\ge s}\eta_{rs}K_{rq}/s .
\]
An individual $\eta_{rs}$ is less than one by (1) and the density bound, as required when localizing the source deficit to eligible edges. We have $\sum_s v_{qs}\le3.7\delta T_q$ and $v_{qs}\le2.1\delta T_q/s$. All eligible prime-power labels satisfy $s\le B'=M^{2/3}/q$ and $(B')^2=O(L)$.

Consider any cut of labels and keep the smallest power $t$ of each prime in the cut. Put $S=\sum 1/t$ and let $m$ be the number of these powers. In the available quotient intervals (at most two) sum the multiplicities $X$ of their hits. Uniformly for nonempty cuts,
\[
 \sum X\ge(1-o(1))LS,\qquad
 \sum X^2\le (1+o(1))LS+LS^2 .
\]
The endpoint errors are $O(m+m^2)=o(LS)$. Indeed $m\le B'S$ and $m\le\pi(B')$, since the prime bases are distinct. Hence $m^2/(LS)\le B'\pi(B')/L=o(1)$ uniformly: for $B'\to\infty$ use $(B')^2=O(L)$ and the prime-counting upper bound, and for bounded $B'$ use $L\to\infty$. Pair intersections have main term $L/(tt')$ by coprimality, yielding the squared-multiplicity estimate. Cauchy–Schwarz gives a union of size at least $(1-o(1))LS/(1+S)\ge0.49L\min(S,1)$.

The cut requests at most $4.2\delta T_q S$ by the geometric sum of powers at each prime. Its total mass is also at most $3.7\delta T_q$. Both bounds together fit the union because
\[
             4.2(0.16)(0.70)<0.49,\qquad 3.7(0.16)(0.70)<0.49 .
\]
The total labelled mass is less than $T_q$ as well. Add unlabelled slots and realize the expected assignments by fractional matching in the available row, as in the head-prime proof. Its head slots are distinct from that vertex's source run.

The [one-label collision accounting and rounding](PrimePairHeadRepairs.md) now give $2n+O(M^{2/3})$ for prefixes: each duplicated head slot saves one unit of cost and loses at most one specified layer. Only the summed source-interval errors, layer ceilings and the number of constraints remain, all $O(M^{2/3})$. For primitive progressions the extra layer errors sum to $O(JM(1+\log\log M)/\log M)=o(M)$ by the [eligible-edge estimate](PrimePairCutoffs.md). For prefixes take the smaller of the absolute bound and the independent [$2n+O(n^2/M)$ bound](PrimePairDensity.md). The minimum of the two error terms is at most their geometric mean $nM^{-1/6}$. Taking $M=\max A$ yields intervals of the length in Erdős problem 708. The full prize problem includes input sets outside these prime-pair families.

[Lean proofs of slot accounting and numerical inequalities](HeadSlotAccounting.lean) · [Explicit constants and finite occupancy checks](check_head_slots.py) · [Cofactors in progressions with arbitrary common divisors](PrimePairProgressions.md)
