# Interval product covers outside the normal range of the prime-factor count

Let $v=\log\log M$, $u=\log\log v$, and $\Delta=20\sqrt{vu}$, for $M$ sufficiently large. For a finite set $A\subseteq[1,M]$ and any interval $I$ of $M$ consecutive positive integers let $\tau(A,I)$ be the least number of interval elements whose product is divisible by the product of $A$. Then, uniformly in $A,I$,
\[
 \tau(A,I)\ \le\ (2+o(1))|A|
          +\sum_{\substack{a\in A\\|\omega(a)-v|<\Delta}}(\omega(a)-2)_+ .       \tag{1}
\]
In particular the conjectured upper bound for Erdős problem 708 holds for arbitrary mixtures of inputs outside this window. The width is $o(v)$, though it exceeds the normal standard deviation $\sqrt v$. The statement allows arbitrary correlations among the inputs. All logarithms are natural. The [marked-prime extension](MarkedFactorCounts.md) also treats central inputs with atypical counts on specified sets of primes.

## Separate the nearly single-power inputs

Set $z=M^{1/u}$. Use a fixed portion of $I$ for the [exact high-count construction](ManyPrimeFactors.md) for $\omega(a)\ge8v$; taking a constant fraction of the interval changes its block estimates only by absolute factors. Leave the inputs inside the window for prime-by-prime repair. Below we handle the other inputs, all with $\omega(a)\le8v$. Ignore $a=1$, whose product demand is empty.

If some full prime power $Q=p^{v_p(a)}$ has $d=a/Q\le z^{100}$, reserve one host for $d$ and charge $p$ for later repair. This works in another fixed portion of the interval. In this portion choose hosts whose part supported on primes through $z^{100}$ is exactly $d$. The pool for a fixed $d$ contains $\gg M/(d\log z)$ hosts by the fundamental lemma of the sieve: $\log(M/d)/\log(z^{100})\to\infty$. These pools are disjoint. The number of input occurrences of $d$ is at most the number of prime powers through $M/d$, hence $O(M/(d\log(M/d)))=o(M/(d\log z))$. The claim follows, including the case $d=1$. For every remaining input each of its full powers $Q$ satisfies $Q\le M/z^{100}$.

## Two colors for the small primes

Pair consecutive primes through $z$ and independently give the two primes of each pair opposite random colors. Color a possible final singleton by a fair coin. At every cutoff $3\le w\le z$, for either color $j$,
\[
       \sum_{\substack{p\le w\\p\text{ of color }j}}1/p
                     =\tfrac12\log\log w+O(1).                      \tag{2}
\]
The sum of the differences of the reciprocals in disjoint consecutive pairs is bounded by the first reciprocal; a partial terminal pair costs at most one more term. Thus (2) holds for every outcome.

Let $c_1,c_2$ be the products of the full small prime powers of an input according to color. Its number of prime bases above $z$ is at most $u$. Each small-color count has mean $\omega_{\le z}(a)/2$ and variance at most $2v$: a pair with both bases present contributes a constant, and a pair with one present contributes an independent fair bit. With probability $1-o(1)$ both counts differ from their mean by at most $\Delta/8$. Consequently both are at least $v/2+\Delta/4$ for the upper tail, or both at most $v/2-\Delta/4$ for the lower tail.

There is an absolute positive probability that both $c_j\le M/z^{20}$ as well. This is automatic if $c_1c_2\le M/z^{20}$. Otherwise put weights $\log p^{v_p(a)}$ on the small bases and $W=\log(c_1c_2)$. The maximum weight $w_*$ is at most $\log M-100\log z$, so $W-w_*\ge80\log z$. If $w_*\ge20\log z$, condition on its color. The other color has expected weight at least $(W-w_*)/2$, including any forced partner of the largest weight, and its weight is at most $W-w_*$. With probability at least $1/3$ it receives at least $(W-w_*)/4$. This makes both weights at least $20\log z$ and hence both products at most $M/z^{20}$. If $w_*<20\log z$, the variance of a color's weight is at most $w_*W/4$, by summing the squared differences of the paired weights. As $W\sim\log M$, both weights exceed $W/4$ with probability $1-o(1)$, which suffices.

Call a coloring suitable for an input if both the count and size tests hold. Each input has suitability probability at least $1/4$ for large $M$. Take $J=\lceil16\log v\rceil$ independent colorings. By expectation there is a choice leaving at most $|A|(3/4)^J$ otherwise eligible inputs without a suitable coloring. Charging all their primes costs $O(v|A|(3/4)^J)=o(|A|)$. Assign the rest to their first suitable coloring. Use distinct interval blocks for the coloring, tail sign, and row color, leaving the fixed portions already reserved. Each such block has length between $M/(2H)$ and $2M/H$, for some $H=O(\log v)$ with $H\ge1$. The following estimates apply to all these choices.

## A conditional count of possible parents

Fix a coloring and one row color, called red, with the other called blue. Let $Z\ge z$. For the upper or lower sign respectively count positive $m\le Z$ with no red small prime divisor and with at least $v/2+\Delta/4$ blue bases or at most $v/2-\Delta/4$ blue bases. In both cases the count is at most $W_0 Z$, where
\[
                         W_0\ll e^{-12u}/\sqrt{\log z}.               \tag{3}
\]
Here is a uniform elementary mean bound. Set $t=1\pm\Delta/(2v)$ for the corresponding sign and let $F(m)$ vanish on red multiples and equal $t^{\omega_{\rm blue}(m)}$ elsewhere. Then
\[
 \sum_{m\le Z} F(m) \ll \frac{Z}{\log Z}
              \exp\left(\sum_{p\le Z} F(p)/p\right).
\]
Indeed $\sum_{m\le Z}F(m)/m$ is bounded by a constant times the Euler exponential, since $F(p^j)=F(p)\le2$ for large $M$. For $m>\sqrt Z$ multiply by $\log m$ and expand into exact prime powers. The resulting inner sum through $Y$ is at most $2\sum_{p^j\le Y}j\log p\ll Y$ by Chebyshev's bound. This gives the assertion after division by $\tfrac12\log Z$. For the smaller terms use $\sqrt Z\sum F(m)/m$.

By (2) and Mertens' estimate this mean bound is $O(Z(\log z)^{-1/2}\exp((t-1)\log\log z/2))$. The tail condition costs the factor $t^{-tv/2}$ by Markov's inequality, valid also for $t<1$ with the lower-tail inequality. Use $\log\log z=v-\log u$ and $t\log t-t+1\ge(t-1)^2/3$ for $|t-1|\le1/2$. The extra exponent is at most $-\Delta^2/(24v)+O(1+|t-1|\log u)\le -12u$ for sufficiently large $M$. This proves (3).

## Assigning the rough factors

Start the two rows at $c_1,c_2$. Put the full powers of primes above $z$, in decreasing order, into the lighter current row. For $D=cd$ with $d>1$ this gives $D^2\le Mg$ for every nontrivial product $g$ of full components of $d$. In particular $D\le M/z^{50}$ by the bound on individual full powers. Write $X=M/c$. Each row of a given color uses the exact $c$-part at the small primes **of that color only**. It has $X\ge z^{20}$, and when $d>1$ it has $X/d\ge z^{50}$.

Choose independently for such a red row a host $cdh$ in its assigned block with $h$ free of red primes and coprime to $d$. Its list has size $\gg X/(Hd\sqrt{\log z})$. The lower linear sieve for the subset of red primes through $z$ applies to quotient length $\gg z^{50}/H$; the dimension-one version already suffices since this prime set satisfies the dimension-one upper product condition uniformly. The main sieve product is $\asymp1/\sqrt{\log z}$ by (2). Removing multiples of the at most $u$ primes of $d$ costs $O(u(N/z+1))$ in a quotient interval of length $N$, which is negligible. Similarly, a whole $c$-cell has $\gg X/(H\sqrt{\log z})$ hosts. For any $T\ge1$, even at a short endpoint, the full interval of quotient length $T$ has
\[
                     O\big(T/\sqrt{\log(2\min(z,T))}\big)
\]
integers free of red primes: use the upper sieve through $\min(z,T^{1/4})$, and the trivial count for bounded $T$. [Linear sieve estimates](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)

Fix a row in a given block and cell with rough label $d$. For each possible collision with rough label $f$ put $g=\gcd(d,f)>1$. The exact exponents on their common bases must agree. Thus $g$ is a product of full components of each label and $d^2,f^2\le Xg$. The full-interval joint quotient length $T=Xg/(df)$ is at least one. Using the full interval to upper-bound the list intersection, the probability of this collision is at most
\[
             C H^2(g/X)(\log z)/\sqrt{\log(2\min(z,T))}.             \tag{4}
\]
At fixed $c,g$ there are $O((X/g)W_0)$ possible occurrences of $f$: the parent divided by $cg$ is free of red small primes and retains all its blue small prime bases. It meets exactly the tail condition used in (3). The count applies since $X/g\ge X/f\ge z^{50}$. A parent contributes at most two rows. For $T\ge z$, summing (4) costs $O(H^2 W_0\sqrt{\log z})$ for this $g$.

For $T<z$ put $j=\lfloor\log_2(\sqrt{Xg}/d)\rfloor$ and group the other labels by $\ell=\lfloor\log_2(\sqrt{Xg}/f)\rfloor$. Both indices are nonnegative, $j+\ell\le\log_2 z$, and $\log(2T)\gg 1+j+\ell$. In an $\ell$-bin, the $z$-rough integer $f/g$ lies in $(V/2,V]$ with $V=\sqrt{X/g}/2^\ell\ge z^{24}$. There are $O(V/\log z)$ possible values by the upper sieve on the prefix. Each fixed $f$ has $O((X/f)W_0)$ occurrences, applying (3) to the parent divided by $cf$. Therefore the whole bin has $O((X/g)W_0/\log z)$ occurrences. Since
\[
            \sum_{\ell\le\log_2 z}(1+j+\ell)^{-1/2}\ll\sqrt{\log z},
\]
their contribution to (4) over all endpoint bins is again $O(H^2 W_0\sqrt{\log z})$ for this $g$. Summing over at most $2^u$ possible $g$ gives $O(2^u H^2e^{-12u})=o(1)$ uniformly per row, since $\log H\le u+O(1)$. The asymmetric local lemma gives a conflict-free choice just as in the [finite cell construction](LargeSmoothPart.md).

By (3) with $g=1$ there are $O(X W_0)$ rows in each cell, including empty rough labels. Pad the chosen representatives in that cell to one host per row in total, possible by its lower size bound. All the full red prime powers are now supplied, and the rough factors are supplied by their compatible representatives. Blue rows use their separate blocks. All factors used in either split are full powers, so for each prime separately each assigned occurrence has a distinct host meeting its full valuation. Near-singleton rows also have distinct representatives for their cofactors. Across constructions these placements occupy disjoint blocks. The charged occurrences can therefore be repaired globally by the [positive-layer lemma](PartialMatching.lean), at most one additional host per charged prime per input. The high-count and regular rows use at most two slots each, the discarded exceptional inputs cost $o(|A|)$ in total, and the untreated central inputs cost at most $\omega(a)$ each. This proves (1).
