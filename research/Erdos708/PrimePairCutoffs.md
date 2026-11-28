# Degree-dependent prime marks for interval product covers

Let $P$ be a set of primes greater than $M^{1/3}$. Give each pair $p<q$ a nonnegative integer $K_{pq}\le M/(pq)$ and take all $pqk$ with $1\le k\le K_{pq}$. Zero lengths are allowed. Discard isolated vertices when computing degrees; all occupied vertices are less than $M^{2/3}$. Let $n=\sum K_{pq}$ be the number of inputs, $T_p=\sum_{q\ne p}K_{pq}$, and $\alpha_p=pT_p/M$. The distinct pairs have disjoint input sets. No cofactor $k$ is divisible by a vertex prime.

For each prime power $s\le M^{1/3}$ let $S_s=\{p\in P:p\le\sqrt{M/s}\}$, let $m_s=|S_s|$, and define
\[
 E_s=\sum_{\{p,q\}\subset S_s}K_{pq},\quad t_s=M^{-1}\sum_{p\in S_s}T_p,
 \quad \Gamma_s=\big(Mt_s^2/2-E_s\big)_+.
\]
Uniformly in all edge lengths and all intervals $I$ of $M$ consecutive positive integers,
\[
 \tau(A,I)\le 2n+\sum_{s}\frac{\Gamma_s}{s}
       +O\!\left(M^{2/3}+ \frac{M(1+\log\log M)}{\log^2 M}\right).       \tag{1}
\]
The sum is only over the indicated prime powers. The unweighted graph can have vertices on either side of $\sqrt M$.

## Fractional covers at a divisor layer

For an interval element $b$ give it rational weight
\[
          w(b)=1-\prod_{p\mid b,\ p\in P}(1-\alpha_p).
\]
Indeed $\alpha_p\le\sum_{M^{1/3}<q<M^{2/3}}1/q=\log 2+o(1)<1$, where the sum is over primes and the estimate is Mertens' theorem. The formula is the probability that at least one independently marked vertex dividing $b$ is present. Its total on $I$ is at most $\sum_p\alpha_p(M/p+1)\le2n+|P|$ for occupied vertices. Each such $p$ has weight at least $\alpha_p\lfloor M/p\rfloor\ge T_p-1$ on its multiples. The vertex layer $p$ is its only positive layer with input demand.

Fix $s$ and abbreviate $S=S_s$, $m=m_s$. Count the independent marks from $S$ only. At multiples of $s$, the first two Bonferroni terms, the interval multiple bounds, and coprimality with $s$ give
\[
 \sum_{s\mid b,\ b\in I}w(b)
  \ge \frac1s\sum_{p\in S}T_p
       -\frac{M}{s}\sum_{p<q\in S}\frac{\alpha_p\alpha_q}{pq}
       -m-\binom m2
  \ge \frac1s\sum_{p\in S}T_p-\frac{M t_s^2}{2s}-m-\binom m2 .
\]
Every edge with $K_{pq}\ge s$ meets $S$. Its contribution to the cofactor demand $L_s$ is $\lfloor K_{pq}/s\rfloor$. Each edge inside $S$ contributes its length twice to $\sum_{p\in S}T_p$. Consequently $sL_s+E_s\le\sum_{p\in S}T_p$, including edges shorter than $s$. The layer deficit is at most $\Gamma_s/s+m+\binom m2$. One can sharpen $\Gamma_s$ by using the explicit off-diagonal sum above or the exact $L_s$.

Only the occupied vertices and the prime powers through $M^{1/3}$ need constraints. Round the fractional vector up at a cost of at most their number plus one, preserving every layer total, by the [finite rational rounding lemma](DenseCover.lean). An additional unused multiple corrects one unit of a remaining integer layer deficiency. Such multiples exist because $[1,M]$ has no more multiples of $s$ than $I$. After all repairs the product is divisible by the input product. The rounding, vertex deficits and ceilings cost $O(M^{2/3})$. The prime-counting upper bound gives $m_s\ll\sqrt{M/s}/\log M$, since $\sqrt{M/s}\ge M^{1/3}$. As the reciprocal sum of prime powers is $O(1+\log\log M)$, the summed interval errors give (1). This proof uses the actual degrees; the [common-rate result](MarkedPairs.md) treats complete groups through $C\sqrt M$.

## Arbitrarily prescribed interactions between interlaced prime sets

Take $P\subset(M^{1/3},M^{2/3})$ in increasing order. Label the primes cyclically with $h$ types, starting anywhere. Allow $h$ to grow provided $h(1+\log\log M)=o(M^{1/3})$. Choose any symmetric matrix $H=(H_{ij})$ with entries in $[0,1]$, possibly depending on $M$. Within each pair of types choose the heights independently subject to
\[
  \left\lfloor\frac{M H_{ij}}{2pq}\right\rfloor
        \le K_{pq}\le
  \left\lfloor\frac{M H_{ij}}{pq}\right\rfloor .                      \tag{2}
\]
Then, with $M\to\infty$, every shift admits a cover of size $(2+o(1))n$ (as an upper bound). In particular $H$ can be the adjacency matrix of any graph on the types. This includes dense bipartite prime graphs with alternating vertex types. Off-diagonal and diagonal entries may both vanish. When $h=1$, the primes may have any spacing, with no upper cutoff at $\sqrt M$ and a separately chosen height at every pair.

Here are the reciprocal estimates. Keep isolated vertices when measuring the prescribed type distribution; their degrees in (1) are zero. Write $r_i,u_i$ for the type-$i$ reciprocal sums in $P,S_s$, and $r,u$ for their totals. For a decreasing sequence of positive reciprocals, two cyclic residue classes have partial sums differing by at most the first term, by interlacing and telescoping. Thus $\sum_i|r_i-r/h|$ and $\sum_i|u_i-u/h|$ are at most $\varepsilon=hM^{-1/3}$. Put $\bar H=h^{-2}\sum_{ij}H_{ij}$. Since entries are bounded by one and $r\le\log2+o(1)$, expansion around the constant vectors gives
\[
 t_s\le\sum_{ij}u_i H_{ij}r_j\le \bar H u r+O(\varepsilon),\qquad
 \frac{E_s}{M}\ge\frac{\bar H u^2}{4}
       -O\big(\varepsilon+M^{-1/3}+m_s^2/M\big).
\]
The second inequality uses the lower bound in (2) for every internal pair. Removing its diagonal costs at most $\sum_{p\in S_s}1/p^2\le rM^{-1/3}$, and the floor costs at most one per pair. Since $\bar H r^2\le(\log2+o(1))^2<1/2$, the main terms give $t_s^2/2\le\bar H u^2/4+O(\varepsilon)$. Inserting these estimates into (1) gives $\tau\le2n+o(M)$ with an additional $O(hM^{2/3}(1+\log\log M))$ term inside the error. This gives the relative assertion at density bounded below. At density tending to zero use the independent [vanishing-density theorem](PrimePairDensity.md). The two statements imply the asserted relative bound along every sequence by passage to subsequences.

## Cofactors in arbitrary primitive progressions

For the positive-density conclusion the positions of the retained cofactors can vary much more freely. In each pair let the indices be any disjoint union of at most $J$ finite arithmetic progressions of positive integers in $[1,M/(pq)]$, each with starting term coprime to its step. In (1) and (2) let $K_{pq}$ now denote the **number** of retained indices. If $J(1+\log\log M)=o(\log M)$, the same bound $2n+o(M)$ holds under (2) and the stated type condition. The progressions can have different starts and steps on every edge. A singleton can be represented with step one.

Indeed a prime power $s=\ell^j$ hits each such progression at most its length divided by $s$, plus one. When $\ell$ divides the step there are no hits, by primitivity. An edge can have a hit only when $pq\le M/s$. For $L=M/s$, the number of possible pairs with $pq\le L$ is at most
\[
 \sum_{M^{1/3}<p\le\sqrt L\atop p\ {\rm prime}} \pi(L/p)
                  \ll L/\log M .
\]
If the sum is nonempty then $L/p\ge\sqrt L\ge M^{1/3}$, and the reciprocal mass of the summation primes is bounded. Thus the extra deficit at $s$ from all progression endpoints is $O(JM/(s\log M))$. This is summed over prime powers as before. The positive-density bound follows; the vanishing-density proof for prefixes does not by itself apply to arbitrary progression indices.

## The original interval length

If the input was generated at cutoff $M$, let $m=\max A$. Trim $P$ to primes less than $m^{2/3}$, which retains all occupied vertices since their partners exceed $M^{1/3}\ge m^{1/3}$. Trimming a terminal segment preserves the cyclic type labels. Use $H'_{ij}=\min(1,MH_{ij}/m)$ at the new cutoff. The old upper bound and $pqK_{pq}\le m$ give the new upper bound in (2); the old lower bound gives the new lower bound. For progression indices, $pqK_{pq}\le m$ follows from distinct positive indices; all actual retained indices are at most $m/(pq)$. The type imbalance remains at most $hM^{-1/3}$ because the smallest retained prime still exceeds $M^{1/3}$. Hence its contribution times $1+\log\log m$ tends to zero. When the progression version is used at fixed positive density $n/M$, $m$ is comparable to $M$, and the condition on $J$ persists as well. This justifies using intervals of exactly the length in the original question. The unrestricted problem allows arbitrary inputs with no prime-pair or cofactor structure.

[Finite degree and edge-count lemmas](DegreeMarks.lean) · [Finite layer and product checks](check_degree_marks.py)

The [head-slot construction](PrimePairAllDensities.md) gives the same asymptotic graph conclusion without the cutoff or type hypotheses. Inequality (1) separately provides a quantitative degree-based estimate.
