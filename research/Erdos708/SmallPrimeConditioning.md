# Conditioning interval comparisons on all small prime valuations

Let \(S=[1,M]\), and let \(I\) be any interval of \(M\) positive integers. Choose \(Y=Y(M)\to\infty\) with \(\log Y=o(\log M)\). At primes \(p\le Y\) allow **arbitrary** nonnegative prices. At primes \(Y<p\le M\), either of the following hypotheses suffices:

1. All nonzero prices have one common value \(c\in[1/2,1]\).
2. Prices vanish for \(Y<p\le M^{1/4}\) and are arbitrary for \(p>M^{1/4}\).

For \(W(x)=\sum_{p\le M}\lambda_p v_p(x)\) both hypotheses give
\[
        \sum_{a\in S}(W(a)-2)_+\le\sum_{b\in I}(W(b)-1)_++o(M) .
\]
The error is uniform in the shift and prices for the stated cutoff. These are conditions on the dual prices; they impose no factorization restriction on the input to the dual test. The general conjecture still allows intermediate and large primes to carry unrelated prices simultaneously.

It suffices to prove the clipped inequality \(\sum_I\min(W,1)\le\sum_S\min(W,2)+o(M)\), since \(\sum_I W\ge\sum_S W\) by comparing all prime-power counts separately. Prices may be capped at one in its proof: this preserves the target clip and can only decrease the source clip. For \(p>Y\) it suffices to count first powers, since additional source valuation can only help and the target population with any repeated large prime is at most \(M\sum_{p>Y}p^{-2}+\pi(M)=o(M)\).

## The joint distribution needed from the sieve

Let \(h(x)=\prod_{p\le Y}p^{v_p(x)}\), and put \(H=\exp(\sqrt{\log(2Y)\log M})=M^{o(1)}\). In both intervals the proportion with \(h(x)>H\) is \(o(1)\). To see this, cap each valuation at \(\lceil\log H/\log p\rceil\) and sum with weight \(\log p\). The capped sum is at least \(\log H\) when \(h(x)>H\). Its mean is at most \(\sum_{p\le Y}\log p/(p-1)+O(\pi(Y)(\log H+\log Y)/M)=O(\log(2Y))+o(1)\), which gives the assertion by Markov's inequality. The clipped observables are bounded, so discarding these positions costs \(o(M)\).

Put \(\rho_h=h^{-1}\prod_{p\le Y}(1-1/p)\) for each \(Y\)-smooth \(h\le H\). Their total is at most one by the Euler product. For a set \(P\) of primes above \(Y\) of bounded reciprocal mass, fix an integer \(j\ge0\) and take squarefree products \(d\le M\) of \(j\) distinct members of \(P\) (also \(d=1\) when \(j=0\)). In either interval \(J\) one has
\[
 \sum_d\sum_{h\le H,\ h\ {\rm smooth}}
 \left|\frac{\#\{x\in J:h(x)=h,\ d\mid x\}}M-\frac{\rho_h}{d}\right|=o(1). \tag{1}
\]
For \(d\le M^{1-\epsilon}\), the quotients after division by \(dh\) lie in an interval of length \(L=M/(dh)\ge M^{\epsilon/2}\). The exact-core condition requires the quotient to have no prime factor \(\le Y\). The dimension-one fundamental lemma at level \(\sqrt L\) gives \((1+o_\epsilon(1))L\prod_{p\le Y}(1-1/p)\) uniformly in these intervals: the level-to-cutoff log ratio tends to infinity, and interval remainder terms of size at most one have total \(O(\sqrt L)\). The relative errors can be summed since \(\sum_h\rho_h\le1\) and \(\sum_d1/d\) is bounded. [Fundamental lemma for intervals](https://dms.umontreal.ca/~andrew/PDF/Book.To1.4.pdf)

For \(M^{1-\epsilon}<d\le M\), sum the absolute errors trivially over \(h\), using disjointness to bound each \(d\) by \(2/d+1/M\). For fixed \(j>0,\ 0<\epsilon<1/2\), a largest prime of \(d\) is at least \(M^{1/(2j)}\). Fix the product \(u\) of the other factors. The largest prime must lie in \((M^{1-\epsilon}/u,M/u]\) and above \(M^{1/(2j)}\). Its reciprocal mass is \(O_j(\epsilon)+o_j(1)\) by the prime reciprocal estimate, uniformly in \(u\), because the interval has log-exponent width at most \(\epsilon\). Its count is \(O_j(M/(u\log M))\). Sum over \(u\) using bounded reciprocal mass. The contribution is \(O_j(\epsilon)+o(1)\) and letting \(\epsilon\) tend to zero gives (1). Ordered tuples of fixed length incur only the corresponding fixed factorial. In particular bounded coefficients can depend on **both** the whole small core and the tuple.

## A common price above the cutoff

If \(\sum_{p\in P}1/p\ge11/5\) for the nonzero large-prime prices, the initial thinning argument in the [half-price inequality](UniformPrimePrices.md) already gives a source mean of \(\min(K,4)\) at least \(2-o(1)\). Since \(c\ge1/2\), this gives a clipped source mean at least \(1-o(1)\), independently of all small prices.

Otherwise use (1) for \(j=0,\ldots,5\). In each core \(h\) the small score \(u\) is fixed. At \(u\ge1\) both clipped totals compare by cardinality. At \(u<1\), their comparison reduces to \(\min(K,b)\) on the target versus \(\min(K,(2-u)/c)\) on the source, with \(b=(1-u)/c\le2\) and \((2-u)/c\ge2b\). Apply the endpoint calculations at \(b=0,1,2\) from the [constant-price proof](UniformPrimePrices.md), then interpolate. To make the summation precise, write clipped counts as first moments minus hinges. Every endpoint upper and lower estimate uses a bounded linear combination of counts of realizable prime tuples of length at most five, including the thinning averages. On the target only tuples with product \(\le M\) are used. On the source retain realizable tuples for the counting step, then enlarge the nonnegative reciprocal upper bounds. By (1) all replacements by the corresponding \(\rho_h M/d\) have total absolute error \(o(M)\) **over all cores together**. The remaining numerical inequalities in each core are the same, multiplied by \(\rho_h\). Any first-moment errors are included in (1) with \(j=1\). The mesh of the ordered reciprocal sums is now at most \(1/Y=o(1)\). The interpolation coefficients belong to \([0,1]\), even when they depend on \(h\). This proves the first case.

## Unrelated prices above the fourth root

We first prove, without the small score, the clipped comparison for weights \(v_p\in[0,1]\) on \(p>M^{1/4}\), writing \(T(x)=\sum_{p\mid x}v_p\). At most three such primes can divide a source position. Hence \((T-2)_+\) is zero there unless three are present; on a triple \(p<r<q\) it is \((v_p+v_r+v_q-2)_+\). Charge it to \(q\). Only \(q<\sqrt M\) can contribute on the source.

On the target telescope \((T-1)_+\) in increasing prime order. At a \(q\)-multiple its increment is nondecreasing in the total earlier weight and is at least \((v_p+v_q-1)_+\) if any one predecessor \(p\) divides the position: the previous single weight is at most one. For \(0<s\le1\) retain the predecessors of \(q\) whose pair rebate \((v_p+v_q-1)_+\) is at least \(s\). A charged source triple of value at least \(s\) requires **both** its predecessors in this set, since neither earlier weight exceeds one. At least one predecessor is at most \(\sqrt{M/q}\). Write \(\alpha\) for the retained mass below that cutoff, and \(t\) for its total mass. The reciprocal upper bound for the source triple is \(\alpha^2/2+\alpha(t-\alpha)\). The lower bound for a target increment at least \(s\) is \(\alpha-\alpha^2/2\) by counting single and double small hits. The difference is \(\alpha(1-t)\ge0\), since for \(q<\sqrt M\) all relevant primes are in \((M^{1/4},\sqrt M)\) and \(t\le\log2+o(1)<1\). Integrate in \(s\) and sum in \(q\). Every tuple used in interval counts has product \(\le M\); bounded coefficients and lengths at most three allow (1) to be used in each small core and the errors summed globally. First moments give the corresponding clipped comparison.

Finally fix the small score \(u<1\) and write \(b=1-u>0\). We need the target clip of \(T\) at \(b\) versus its source clip at \(1+b\). Replace every \(v_p\) by \(\min(v_p,b)\); this preserves the target clip and only decreases the source clip. Divide all weights by \(b\), apply the preceding arbitrary-price comparison with target threshold one and source threshold two, then multiply by \(b\). This is sufficient because \(2b\le1+b\). The coefficients of the normalized calculation are uniformly bounded, and multiplication by \(b\le1\) preserves the absolute error control in (1). Cores with \(u\ge1\) again compare by cardinality. This proves the second case.
