# Covers at vanishing density for arbitrary prime-pair graphs

Let a simple graph have prime vertices greater than $M^{1/3}$. For every edge $\{p,q\}$ take the initial segment $pq,2pq,\ldots,K_{pq}pq$, where $K_{pq}pq\le M$, and let $A$ be their union of size $n$. There is an absolute constant $C$ such that, for all sufficiently large $M$ and every interval $I$ of $M$ consecutive positive integers,
\[
                         \tau(A,I)\le 2n+C n^2/M .
\]
In particular the conjectured $(2+o(1))n$ bound holds at every density $n/M\to0$ in this class, even if the graph is complete and different edges use different lengths. The proof replaces an overlapping host by a fresh host with matched small-prime factors.

## Partitions of the hosts

Use the oriented source rows of the [overlap estimate](PrimeRowOverlaps.md), always taking the smaller endpoint as source. In source row $r$ write $B_r=M/r^2$, $D=B_r^{1/8}$ and $y=D^{1/U}$ for a sufficiently large fixed absolute $U$. Here $D$ is a threshold on the size of a divisor. The number of required hosts in row $r$ will be denoted by $N_r$. All its cofactor indices are at most $B_r$, and $N_r r\le(1-\eta)M$ for an absolute $\eta>0$ by the prime reciprocal sum. Each edge contributes a prefix, so the quotient layer excess in every row vanishes.

The partition at row $r$ is the following finite decision tree for a host $b$. Start at $h=1$ and visit primes $s\le y$ in increasing order. Before each test stop if $hs>D$. Otherwise test whether $s\mid b/h$. On success multiply $h$ by $s$ and test the same prime again; on failure move to the next prime. Stop also when all primes through $y$ are exhausted. Each leaf consists exactly of the integers $b=hm$ where $m$ has no prime factor through some cutoff $w\le y$, with an empty exclusion set allowed. The successful tests give $h$, and the failed tests exclude precisely the completed primes from the quotient. In particular $h\le D$. Increasing both $D$ and $y$ refines the partition, since all earlier tests are an initial segment of the new ones.

For every such leaf $C$, its host population exceeds the number of possible source-row occurrences in it, counting repetitions:
\[
          \sum_{M^{1/3}<p\le\sqrt M\atop p\ {\rm prime}}
                            \#\{b\in I\cap C:p\mid b\}\le |I\cap C| .       \tag{1}
\]
To see this let $V(w)=\prod_{s\le w,\ s\ {\rm prime}}(1-1/s)$. Every source prime exceeds $y$ and is coprime to $h$. The full leaf count and its count at $p$ have respective main terms $V(w)M/h$ and $V(w)M/(hp)$. In each case the quotient interval length is at least $M^{3/8}$, and $w\le M^{1/(8U)}$. The dimension-one fundamental lemma with interval-multiple remainders of size at most one estimates these counts within relative error $1/5$ for a sufficiently large fixed $U$ and all sufficiently large $M$, uniformly in the interval. For instance use sieve level equal to the square root of the quotient interval length; its level-to-cutoff logarithm ratio is at least $3U/2$ and the total remainder is negligible. For bounded $w$ the count follows directly from periodicity. Now $\sum_{M^{1/3}<p\le\sqrt M}1/p=\log(3/2)+o(1)$ and $(6/5)\log(3/2)<4/5$, which yields (1). [Fundamental lemma of the sieve](https://doi.org/10.1090/coll/057)

## Replacing repetitions

Make the independent choices of consecutive runs of $N_r$ multiples of $r$ from the overlap estimate. Keep every distinct host in their union. At a common host retain its earliest occurrence (smallest source prime); for the other occurrences, in increasing source order, choose fresh unused hosts in the same leaf of that source's partition. This is always possible. At the current leaf every already replaced occurrence was moved within this leaf or stayed outside it because the earlier partitions refine the current one. Counting all original distinct hosts, every earlier replacement and all pending duplicate occurrences in this leaf therefore gives exactly the original number of selected occurrences in the leaf. This is at most its population by (1). The completed set has $n$ members and contains all original hosts. Hence all oriented source-prime occurrences are still supplied. The cofactors have no prime divisor in the graph, since they are less than $M^{1/3}$.

It remains to bound the loss at cofactor primes from a replaced copy of $b$. If its row's tree completed all the tests at $\ell$, any host in the same leaf has exactly the original $\ell$-valuation. Otherwise charge at most one at $\ell$ if $\ell\mid b$ and $\ell\le B_r$. This accounts simultaneously for all positive layers. Bound these charges by all pairs $p<r$ that originally selected $b$. The pair's selection probability is at most $pN_p rN_r/(\eta M)^2$.

Fix the pair. The total charges from $y<\ell\le B_r$ over multiples $b$ of $pr$ in $I$ are $O_U(M/(pr))$: the reciprocal sum on this prime range is bounded in terms of $U$ since $y=B_r^{1/(8U)}$, and the total endpoint errors are at most $B_r\le M/(pr)$. This also covers bounded $y$ or $B_r$.

For $\ell\le y$, an incomplete $\ell$-valuation requires a stop at some prime $s\le\ell$ with $hs>D$. The successful factors of $h$ give
\[
  \sum_{t\le\ell,\ t\ {\rm prime}}\min\left(v_t(b),
             \left\lfloor\frac{\log D}{\log t}\right\rfloor\right)\log t
                    >\log D-\log\ell .
\]
Write $b=pr\ell m$. The two source primes exceed $\ell$, and removing $\ell$ decreases the sum by at most $\log\ell$. Thus the same truncated sum on $m$ is at least $(1-2/U)\log D$. The possible $m$ form an interval of real length $N=M/(pr\ell)\ge D^8/\ell$. Over this interval the *sum* of the truncated logarithmic weights is
\[
 \le N\sum_{t\le\ell}\frac{\log t}{t-1}+\pi(\ell)\log D
             \ll N\log(2\ell).
\]
Here and in the last sum $t$ ranges over primes. Expand a truncated valuation into prime-power divisibility indicators. Each interval count differs from $N/t^j$ by at most one, and $\pi(\ell)\log D\ll N$ for $\ell\le D^{1/U}$, $\ell\ge2$. Chebyshev's estimate and partial summation give the displayed prime sum bound. Markov's inequality now bounds the charge at $\ell$ by $C M\log(2\ell)/(pr\ell\log D)$. Summing through $y$ costs $O(M/(pr))$, using $\sum_{\ell\le y}\log(2\ell)/\ell\ll\log(2y)$. If $y<2$ there is no small-prime term.

Thus all potential cofactor charges for one pair cost $O_U(M/(pr))$ before multiplying by its selection probability. The expected total is $O(n^2/M)$, and some choice attains this bound. Add the $n$ deleted head-prime charges and apply the positive-layer repair lemma. This proves the theorem. The case of graph families of fixed positive density and the extension to arbitrary cofactor subsets remain open in this argument.

The [finite checks](check_nested_cells.py) verify the leaf characterization, refinement, replacement and integer divisibility on actual shifted intervals.
