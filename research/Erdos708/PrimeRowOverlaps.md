# Shifted product covers from overlapping prime progressions

Let $A\subseteq[1,M]$ have $n$ members. Write each input in a chosen form $a=p k Q_a$, where $p$ is prime and $Q_a$ is one or a prime power. Write $D_p$ for the number assigned to $p$, $K_p$ for their largest $k$, and $D$ for the number of nontrivial deletions $Q_a>1$. Fix $\eta>0$. Assume for every occupied row that
\[
               p^2 K_p\le M,\qquad pD_p\le(1-\eta)M .                 \tag{1}
\]
For each prime $\ell$ define the excess of the quotient layers in this row by
\[
 e_{p\ell}=\max_{j\ge1}\left(\#\{a\text{ assigned to }p:\ell^j\mid k\}
                                 -\lfloor D_p/\ell^j\rfloor\right)_+ .
\]
Then every interval of $M$ consecutive positive integers admits a product cover of size
\[
          n+D+\sum_{p,\ell}e_{p\ell}
                      +O_\eta\big(n^2(1+\log\log(3M))/M\big).        \tag{2}
\]
The interval may start arbitrarily far out. The quotients within a row may repeat.

## Counting the damage from overlaps

In each row choose uniformly a run of $D_p$ consecutive multiples of $p$ in the interval. Use independent choices for different rows. There are at least $\lfloor M/p\rfloor-D_p+1\ge\eta M/p$ starts, and any fixed host belongs to at most $D_p$ runs. Its selection probability in row $p$ is therefore at most $\delta_p=pD_p/(\eta M)$.

Before removing overlaps, the run meets the layers demanded by $pk$ in this row with deficit at most $e_{p\ell}$ at every positive power of $\ell$. Indeed, divide the hosts by $p$ to get $D_p$ consecutive quotients. When $\ell=p$ the first layer is supplied everywhere and higher layers use the quotient with exponent decreased by one.

Keep a selected host only in its smallest-index prime row. For a discarded host $b$ in row $r$, charge one at every prime dividing $b$ at which that row has any designated demand. These charges bound the increased deficit simultaneously at all positive layers. Only $r$ and primes through $K_r$ can matter. Bound the charge by summing over all row pairs $p<r$ which selected this same host. For a fixed pair, both $p$ and $r$ can be charged without further divisibility conditions. Any other charge at $\ell$ requires a multiple of $pr\ell$. Independence of the two runs gives the expected bound
\[
 \delta_p\delta_r\left[
    2\left(\frac{M}{pr}+1\right)
    +\sum_{\substack{\ell\le K_r\\ \ell\ {\rm prime},\ \ell\ne p,r}}
                         \left(\frac{M}{pr\ell}+1\right)\right].
\]
Here $p,r\le\sqrt M$ and $K_r\le M/r^2\le M/(pr)$. In particular **all the endpoint errors of size one in the inner sum together** cost at most $M/(pr)$. Mertens' upper estimate bounds the expression by $C_\eta D_pD_r(1+\log\log(3M))/M$. Summing over pairs proves that some placement has total additional charge at most the error term in (2).

The surviving hosts are distinct and their number is at most $n$. At each prime, the maximum positive-layer deficit from the original inputs is at most the summed row excess at that prime, the overlap charges at that prime, and the number of inputs deleting a positive power of that prime. The full interval dominates the inputs in every positive layer. Apply the [positive-layer repair lemma](PartialMatching.lean) to obtain (2).

## Arbitrary graphs above the cube root

Let an arbitrary simple graph have prime vertices greater than $M^{1/3}$. For each edge $\{p,q\}$ take all the inputs $pqk$, $1\le k\le K_{pq}$, with $pq K_{pq}\le M$. Distinct edges have no common inputs. Orient from the smaller prime $p$ to the larger $q$, deleting $q$. In a fixed source row each edge contributes a full prefix of quotient values. Thus for every integer $d\ge1$ their combined count of multiples is
\[
               \sum_{q:p\to q}\lfloor K_{pq}/d\rfloor
                    \le \lfloor D_p/d\rfloor .
\]
All $e_{p\ell}$ vanish. The orientation gives $K_p\le M/p^2$. Moreover
\[
  pD_p\le M\sum_{q:p\to q}\frac1q
       \le M\sum_{M^{1/3}<q<M^{2/3}\atop q\ {\rm prime}}\frac1q
       =(\log2+o(1))M .
\]
Use any fixed $0<\eta<1-\log2$ for sufficiently large $M$. Hence (2) gives the conjectured $(2+o(1))n$ bound whenever $n\log\log M=o(M)$, **with no restriction on the graph**. For example, all vertices in $[X,2X]$, $X>M^{1/3}$, give $n/M\le(\sum_{X\le p\le 2X}1/p)^2/2=O(1/\log^2 M)$, including for complete graphs and arbitrary edge heights. The [forest criterion](PrimePairForests.md) gives an exact bound when its orientation condition holds.

The term $1+\log\log(3M)$ can also be replaced throughout by $1+\sum_{\ell\le\max K_p,\ \ell\ {\rm prime}}1/\ell$. At positive density (2) alone does not control the collisions at small primes within the required budget. A general input set can also have nonzero conditional row excess. [Finite overlap and layer checks](check_prime_overlaps.py)

The [small-prime replacement argument](PrimePairDensity.md) removes the iterated logarithm for the graph family.
