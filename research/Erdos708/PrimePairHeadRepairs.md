# Pairing cofactor repairs with incident head primes

There is an absolute constant $\delta_0>0$ with the following property. Take any simple graph on primes greater than $M^{1/3}$ and, for each edge $\{p,q\}$, the inputs $pqk$ for $1\le k\le K_{pq}\le M/(pq)$. If their total number $n$ is at most $\delta_0M$, every interval of $M$ consecutive positive integers has a $(2+o(1))n$ product cover. The density may be a **fixed positive constant**, the two endpoints may have arbitrarily different sizes, and the edges may have different heights.

There is also a bound $2n+o(M)$ if the $K_{pq}$ indices on each edge are an arbitrary disjoint union of at most $J$ primitive arithmetic progressions through $M/(pq)$, where $J(1+\log\log M)=o(\log M)$. Thus at fixed positive density up to $\delta_0$ the relative upper bound also holds for these cofactor sets. The proof assigns a spare cofactor layer to a head-prime slot and accounts for exactly the slots lost upon taking the union.

## Source occurrences and cofactor loss

Orient each edge $r\to q$ from its smaller endpoint $r$ to its larger endpoint $q$. Put $N_r=\sum_{q:r\to q}K_{rq}$, $T_q=\sum_{r:r\to q}K_{rq}$, and $H_{rq}=\max k$ on each occupied edge. Both the total source and total head counts are $n$. Sources satisfy $M^{1/3}<r\le\sqrt M$ and all endpoints are below $M^{2/3}$. Every cofactor is less than $M^{1/3}$, hence contains no vertex prime. The distinct input set in $[1,M]$ ensures that $N_q+T_q$ does not exceed the available number of $q$-multiples in the host interval, including for vertices that serve in both roles.

Independently in each source row, take $N_r$ consecutive multiples of $r$ in the **cyclic order** of its interval multiples, starting uniformly. This gives every multiple selection probability $N_r/\#\{r\mid b:b\in I\}\le 2rN_r/M$. For any cofactor prime power $s$, the expected number selected in this row that are multiples of $s$ is at least $N_r/s-O(1)$, since consecutive-interval multiple counts differ from their real lengths by at most one and $rN_r/M\le1$.

Use the [nested stopped partitions](PrimePairDensity.md). At source $r$ let $B_r=M/r^2$, $D_r=B_r^{1/8}$, $y_r=D_r^{1/U}$ for a sufficiently large absolute constant $U$. The prime-factor tests in increasing order through $y_r$ stop before the next multiplication would exceed $D_r$. Earlier source rows have finer partitions. Keep every original distinct host and replace each repeated occurrence, in increasing source order, by a fresh host in its own leaf. This produces a set $C$ of size $n$. The capacity proof in the cited argument counts all possible source occurrences, so it applies to these cyclic choices as well.

For prime powers $s\le B_r$ let $u_{rs}=\log(2s)/\log D_r$ when $s$ is a prime at most $y_r$, and $u_{rs}=1$ otherwise. For a fixed absolute $C_0$ we have $0\le u_{rs}\le1$ and $\sum_{s\le B_r}u_{rs}/s\le C_0$ uniformly. This follows from the weighted prime reciprocal sum through $y_r$, the bounded reciprocal sum from $B_r^{1/(8U)}$ to $B_r$, and the summability of reciprocals of proper prime powers. The logarithmic definition is used only when $y_r\ge2$.

There is an absolute $C_1$ such that the expected number of occurrences in row $r$ whose replacement loses the layer $s$ is at most
\[
             \frac{N_r}{s}\,\eta_{rs},\qquad
                  \eta_{rs}=C_1(n/M)u_{rs}.                           \tag{1}
\]
Indeed, for each earlier row $p$ the probability of both selecting a particular common host is at most $4prN_pN_r/M^2$. If $u_{rs}=1$, the number of relevant hosts is at most $M/(prs)+1\le2M/(prs)$, by $s\le M/r^2$. For a small prime $s\le y_r$ only a host whose tree stopped before completing $s$ can lose that layer. Write the host as $prs\,m$. Its stop implies that the sum of prime logarithms of $m$ through $s$, with the exponent of $t$ capped by $\lfloor\log D_r/\log t\rfloor$, exceeds $(1-2/U)\log D_r$. Over the quotient interval of length $L=M/(prs)\ge D_r^8/s$ this sum totals $O(L\log(2s)+\pi(s)\log D_r)=O(L\log(2s))$. Thus the number of relevant common hosts is $O(Mu_{rs}/(prs))$. Summing in $p$ proves (1). Assigning the original at any shared host to its first source, and each replacement to the source of its occurrence, gives a disjoint bookkeeping of $C$ for the cofactor layers. The original sources' counts at their vertex primes hold because every original distinct host is still present.

## Sending each deficit to eligible heads

Choose $\delta_0$ small enough that $\eta_{rs}\le1$. Write $N_{r,s}=\sum_{q:H_{rq}\ge s}K_{rq}$. For prefixes the demand at layer $s$ in row $r$ is at most $N_{r,s}/s$. By (1) the row supplies in expectation at least $(1-\eta_{rs})N_r/s-O(1)$ cofactor occurrences. Since $N_{r,s}\le N_r$, the remaining deficit is bounded by $\eta_{rs}N_{r,s}/s+O(1)$. Only rows satisfying $s\le B_r$ can have a demand. The total of these $O(1)$ errors over all rows and layers is $O(\sum_{r>M^{1/3}} M/r^2)=O(M^{2/3})$.

For a head $q$, prescribe the following expected counts of labelled slots:
\[
 v_{qs}=\frac1s\sum_{\substack{r:r\to q\\ H_{rq}\ge s}}\eta_{rs}K_{rq}.
\]
Their total at $s$ pays the deficits above, up to the stated errors. In particular we have charged only edges on which a cofactor of the required size is possible. For each $q$,
\[
 \sum_s v_{qs}\le C_0 C_1(n/M) T_q,\qquad
 v_{qs}\le C_1(n/M)T_q/s,\qquad
 v_{qs}>0\ \Longrightarrow\ s\le B_q'=M^{2/3}/q .                   \tag{2}
\]
The last implication uses $H_{rq}\le M/(rq)$ and $r>M^{1/3}$.

## Realizing the head slots

Conditional on any source choices, reserve $T_q$ distinct $q$-multiples outside the original source run of $q$, if it has one. After division by $q$ the available positions are the union of at most two consecutive intervals. Their total size $L$ is at least $c M/q$ for an absolute $c>0$: $qN_q/M\le\sum_{M^{1/3}<p<M^{2/3},\ p\ {\rm prime}}1/p=\log2+o(1)$. We also have $T_q\le L$ and $(B'_q)^2\le M/q$.

A slot with label $s$ must be a multiple of $s$. In any collection of labels keep its smallest power $t$ at each distinct prime. These $t$ are pairwise coprime and give the same union of eligible positions. Define $S=\sum_t1/t$. Their union has at least $c_*L\min(S,1)$ elements for a uniform $c_*>0$. In fact the sum of hit multiplicities is at least $LS-2\#\{t\}\ge(1-o(1))LS$, since $\#\{t\}\le B'_q S$ and $B'_q/L=O(M^{-1/3})$. Their squared multiplicities sum to $O(L(S+S^2))$ by counting pair intersections: $\#\{t\}^2\le (B'_q)^2S^2=O(LS^2)$. Cauchy–Schwarz proves the claim for $S>0$.

At each represented prime the total requested mass is at most $2C_1(n/M)T_q/t$ by (2) and the geometric sum over powers. The mass in any cut is also at most $C_0 C_1(n/M)T_q$. Take $\delta_0$ small enough that these two estimates bound it by the available union, and that the total requested mass does not exceed $T_q$. Add an unlabelled class adjacent to all positions to bring the mass to $T_q$. All fractional Hall cuts now hold. Max-flow gives a fractional assignment with host capacity one.

Realize it by a random list of exactly $T_q$ different positions. The vector of host inclusion weights sums to $T_q$ and lies in $[0,1]$. It is a convex combination of indicators of $T_q$-subsets, by varying two fractional coordinates in opposite directions until one becomes integral. Conditional on selection, draw a host's label in proportion to the masses assigned there. The expected counts are $v_{qs}$ for every source outcome.

## Cost and rounding

Take the union of the head slots with $C$. If it adds $n-Z$ hosts, the cost is $2n-Z$. All vertex demands hold: each head used distinct slots outside its own original source run. At each newly added host retain one of its slots and its label, if any. At most $Z$ labels are discarded, including slots at hosts already in $C$. Each slot claimed **only one layer**. Writing $Z_s$ for its discarded copies gives $\sum_s Z_s\le Z$ pointwise. Hence the expected cofactor-layer deficits relative to the input are at most $\mathbb E Z_s$ plus errors whose sum is $O(M^{2/3})$.

Use the union probabilities as fractional host weights, of total cost $2n-\mathbb E Z$. The [rounding lemma](DenseCover.lean) preserves all demanded layers at additive cost at most the number of occupied vertices plus $M^{1/3}+1$, which is $O(M^{2/3})$. Real probabilities can first be rounded upward to multiples of $1/M^2$ at cost at most $1/M$. Add unused multiples at remaining deficient layers, which exist since the full interval meets every input count. Ceilings cost at most one per layer. This proves the stronger absolute prefix bound
\[
                           \tau(A,I)\le 2n+O(M^{2/3})
                           \quad(n\le\delta_0M).                       \tag{3}
\]
Combine it with the [vanishing-density bound](PrimePairDensity.md) on subsequences with $n/M\to0$ to obtain the relative theorem.

For the progression version the demand in a row can exceed $N_{r,s}/s$ by at most $J$ times the number of its eligible edges. Summed over all rows this is at most $J$ times the number of prime pairs $rq\le M/s$. The [eligible-pair estimate](PrimePairCutoffs.md) bounds the total of these extra errors by $O(JM(1+\log\log M)/\log M)=o(M)$. All host and slot estimates above still apply.

For the original interval length take $M=\max A$. Strictly positive limiting densities occur, for example, for complete bipartite graphs on two fixed, sufficiently narrow power intervals around exponents $0.36$ and $0.51$, using full edge prefixes. The density tends to the product of the two prime reciprocal masses; the number of edges is $o(M)$, so floor errors disappear. These masses can be made as small as required. The [quantitative Hall estimates](PrimePairAllDensities.md) give the graph theorem across the whole range of possible densities. The unrestricted prize problem also permits input sets outside these graph families.
