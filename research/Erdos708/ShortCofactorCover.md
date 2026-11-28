# Interval product covers with short cofactors

Let $A$ be a set of $n$ distinct integers at least two, $M=\max A$, and $I$ any interval of $M$ consecutive positive integers. Put $\gamma=1.67513\ldots$, the largest real root of $x^3-4x+2$. Fix $0\le\kappa<1/(\gamma-1)=1.4811\ldots$. For all sufficiently large $n$, the following hypothesis implies that at most $2n$ distinct members of $I$ have product divisible by $\prod_{a\in A}a$:

* For each $a$ having at least three distinct prime factors, there exists a prime power $Q_a\mid a$ such that
  \[
                       d_a=a/Q_a\le (M/n)(\log n)^\kappa. \tag{1}
  \]

The prime, exponent and cofactor may all vary with $a$. Repetitions of $d_a$ are unrestricted. In particular $\kappa=1.48$ is admissible. With just four projections, any $\kappa<4/3$ is admissible.

## Matching when the cofactors repeat

First suppose $M\le n^C$ for fixed $C>1$.

Prescribe any one such $d_a$ for each qualifying input. To match them to distinct interval multiples, suppose a nonempty group $X$ failed Hall's inequality. Write $D$ for the union of the multiples of its prescribed cofactors and $Y=|D\cap I|<|X|\le n$. Put $P_0=n/(\log n)^\kappa$. Every cofactor in this cut satisfies
\[
                    P_0\le M/d_a<Y+1
\]
because the interval contains at least $\lfloor M/d_a\rfloor$ multiples of $d_a$. Thus $Y\gg P_0$. Group its distinct cofactors by $L\le M/d<2L$, with $L=2^jP_0$ and $j\ge0$. Each cofactor lies in $D$ through $M/L$. By the [short-divisor packing theorem](ProgressionCutPacking.md) their number in this bin is $O_{C,r}((Y/L)^r)$, for each fixed $r>\gamma$. The polynomial-scale requirement holds uniformly since $L\ge P_0\ge M^{1/(2C)}$ for large $n$.

For each specific $d$, distinct inputs $a=dQ_a$ have distinct prime powers $Q_a\le M/d<2L$. There are $O(L/\log L)$ such powers, including all exponents: the primes obey this estimate and the proper powers contribute $O(\sqrt L\log L)$. Since $\log L\asymp\log n$ in the nonempty bins, summing a decreasing geometric series gives
\[
 |X|\ll_{C,r} \frac{Y^r}{\log n}\sum_{j\ge0}(2^jP_0)^{1-r}
       \ll_{C,r} Y(\log n)^{\kappa(r-1)-1}.
\]
Choose $r>\gamma$ with $\kappa(r-1)<1$. This gives $|X|=o(Y)$, contradicting the supposed failure. All qualifying inputs therefore have distinct representatives divisible by their prescribed cofactors.

Charge the prime of $Q_a$ to each matched input. Charge every prime divisor to each remaining input, counting at most two per such input under (1). For each prime $p$, the initially selected distinct representatives already meet the demand in a layer $p^j$ from the inputs divisible by $p^j$ that did not charge $p$. The remaining deficit is at most the number of inputs charging $p$. At the highest deficient layer add an unused interval multiple, which exists because this layer contains at least $\lfloor M/p^j\rfloor$ hosts. It reduces every positive deficit at this prime by one. The representatives and these repairs together use at most $2n$ hosts. More generally, for arbitrary $A$ the same proof gives $2n+\sum_{\text{failing (1)}}(\omega(a)-2)_+$, so an $o(n)$ total excess on that subfamily is enough for the asymptotic conclusion. [Formal finite charge lemma](PartialMatching.lean)

## Bounded cofactor repetition and a common divisor

If at most $K$ qualifying inputs use any one cofactor and all their cofactors are at most $M/P$, the failure inequality instead gives
\[
                      |X|\ll_{C,r} K(Y/P)^r .
\]
Thus any $P\ge K^{1/r}n^{1-1/r+\epsilon}$ suffices, for fixed $\epsilon>0$, $r>\gamma$ and $M\le n^C$. This proof works for matching arbitrary prescribed divisors; the prime-power assumption enters only when charging the remaining factors.

In particular, suppose that all inputs have a common divisor $P\ge n^{1-1/\gamma+\epsilon}$. They have an exact $2n$ cover for all sufficiently large $n$ in the same range of maxima. The divisor $P$ can have any prime factorization. Apply the distinct-cofactor case $K=1$ to $d_a=a/P$, choosing $r$ sufficiently close to $\gamma$ and using part of the positive exponent margin. If $I$ contains more than $2n$ multiples of $P$, choose $n$ of them outside the $n$ representatives. Their product supplies $P^n$ and the representatives supply $\prod d_a$. Otherwise take every multiple of $P$ in $I$. There are $m\ge M/P\ge n$ of them, and their quotients form $m$ consecutive integers. Their product is divisible by $m!$, hence by $\prod d_a$ since the $d_a$ are distinct integers in $[1,m]$. The full product of the chosen multiples also supplies $P^n$.

The unrestricted problem permits inputs with many distinct prime factors and no short cofactor after any one deletion. [Erdős problem 708](https://www.erdosproblems.com/708)

## Removing the restriction on the maximum

For completeness, $M\ge(2n)^3$ has an elementary $2n$ cover without condition (1). For an input having a full prime power $Q=p^{v_p(a)}\ge2n$, put $a/Q$ on a list of factors and charge $p$ once. For an input with every full prime power below $2n$, put $a$ on the list if $a<2n$. Otherwise multiply full prime powers until their product $u$ first reaches $2n$. Put $u$ and $a/u$ on the list. They are coprime, and $u<(2n)^2\le M/(2n)$ and $a/u\le M/(2n)$. Every listed factor in all three cases is at most $M/(2n)$. There are at most $2n$ listed entries, repetitions included. Greedily assign them distinct interval multiples since each has at least $2n$ choices. Each input supplies at most two listed entries and charges combined. At every prime layer each uncharged input meeting the layer has a listed factor meeting it, by coprimality of the split. Repair the charged primes as above. This proves the claim, and $C=4$ now suffices in the earlier argument for both the short-cofactor and common-divisor covers. Hu's independent preprint gives the stronger maximum range $M\ge(n+3)^2$. [Hu, Theorem 2](https://aixiv.science/pdf/aixiv.261127.000002v1.0.pdf)
