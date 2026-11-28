# Exact two-per-input covers for prime-pair forests

Let the vertices of a simple graph be primes greater than $M^{1/3}$. For each edge $\{p,q\}$ choose an integer $K_{pq}\ge1$ with $pq K_{pq}\le M$. Take as inputs all $pqk$ with $1\le k\le K_{pq}$, and write $n$ for the size of this union. If each connected component of the graph has at most one cycle, then for sufficiently large $M$ every interval of $M$ consecutive positive integers has a product cover of size at most $2n$.

In particular this applies to the set of **all multiples up to $M$** of the edge products of any such graph. A vertex may have arbitrarily many neighbors. The cofactor $k$ may contain arbitrary small prime powers.

## The oriented bound

Orient each edge, writing $p\to q$ when $q$ is to be deleted. The sufficient finite condition is
\[
                  \sum_{p\to q}pK_{pq}\le M.                         \tag{1}
\]
Indeed reserve a disjoint interval of length $pK_{pq}$ for this edge and take all its $K_{pq}$ multiples of $p$. The quotients by $p$ are consecutive, so these hosts meet every positive prime-power layer demanded by $pk$, $1\le k\le K_{pq}$, by the [scaled row argument](ScaledQuotientLayers.md). A number at most $M$ cannot have three distinct prime factors greater than $M^{1/3}$, so inputs from different edges are distinct. These initial choices use exactly $n$ hosts. The missing demand costs at most one extra host per deleted occurrence at its head $q$, by positive-layer repair. This gives $2n$.

For a tree, orient the edges away from any root. For a component with one cycle, orient the cycle cyclically and its attached trees away from the cycle. Then each vertex is used as a head at most once. Every endpoint belongs to $(M^{1/3},M^{2/3})$ because the other endpoint exceeds $M^{1/3}$. Consequently
\[
 \sum_{p\to q} pK_{pq}\le M\sum_{p\to q}1/q
 \le M\!\!\sum_{M^{1/3}<q<M^{2/3}\atop q\ {\rm prime}}\!\!\frac1q
 =(\log2+o(1))M < M .
\]
The last equality is Mertens' prime reciprocal estimate. This proves (1) with room for additional disjoint rows. More generally, any orientation with $\sum_{p\to q}1/q\le1$ suffices. For endpoints in $(M^{1/3},M^{1/2}]$, an orientation with at most two incoming edges per vertex suffices for large $M$, since $2\log(3/2)<1$.

The theorem addresses sets containing each full initial segment of edge multiples. If such segments have holes, the same rows still work, with their total number of holes added to the budget. Graphs of unrestricted edge density and arbitrary choices of cofactors remain outside this argument. [Finite row and prime-layer checks](check_quotient_layers.py)
