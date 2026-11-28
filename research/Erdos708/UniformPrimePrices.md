# A deterministic interval comparison for constant prime prices

Put \(S=\{1,\ldots,M\}\), and let \(I\) be any interval of \(M\) consecutive positive integers. Write \(x_+=\max(x,0)\). For any set \(P\) of primes through \(M\), let \(K(x)=\#\{p\in P:p\mid x\}\). Uniformly in \(P,I\),
\[
                 \sum_S(K-4)_+\ \le\ \sum_I(K-2)_+ + o(M).                 \tag{1}
\]
Consequently the analogous comparison with thresholds \(2b,b\) holds for every real \(0\le b\le2\). For the dual program of Erdős #708 this treats any common nonzero price from \(1/2\) to \(1\), including actual prime valuations and arbitrary prices on a fixed set of additional primes. A price measures the value given to one prime factor in the dual program. The unrestricted problem permits different prices throughout the large primes and also requires a relative error at vanishing input density.

## An initial reduction

Write \(m=\sum_{p\in P}1/p\). If \(m\ge11/5\), retain each prime independently with probability \((11/5)/m\). Write \(k\) for the thinned count. Its source mean, averaging also over the thinning, is \(11/5+o(1)\); its expected third binomial moment is at most \((11/5)^3/6\) by prefix multiple counts. At each integer \(k\ge0\), \(10(k-4)_+\le\binom{k}{3}\) (check \(k=5,6\), then use successive differences). Hence the source mean of \(\min(K,4)\) exceeds \(11/5-(11/5)^3/60-o(1)>2\). The full first moment on \(I\) dominates the source first moment. This proves (1) in this range.

Assume \(m\le11/5\). Fix a large integer \(z\), and condition on each residue modulo the product of the primes up to \(z\). Denote this fixed modulus by \(Q\). The \(h\) hits from \(P\) below or at \(z\) are fixed in the class. Write \(k\) for the remaining count. In either interval, the count in a class divisible by any product \(d\) of remaining distinct primes is \(M/(Qd)+O(1)\). The total endpoint errors for tuples of at most five distinct primes with product at most \(M\) are \(o_Q(M)\): tuples with product at most \(\sqrt M\) number \(O(\sqrt M)\) by unique factorization, and in the other tuples the largest prime is at least \(M^{1/10}\). Fixing the other factors of product \(u\), the prime-counting upper bound leaves \(O(M/(u\log M))\) choices. The sum of their reciprocal products is bounded in terms of the fixed length and \(m\). In source upper bounds only realizable tuples need to be counted before enlarging the reciprocal sums.

For \(h\ge2\), \((h+k-4)_+\le h+k-2=(h+k-2)_+\). The class counts and the first moments of \(k\) agree between intervals up to \(o_Q(M)\). For \(h=1\) one needs source excess above three versus target excess above one. If the remaining mass is at least \(6/5\), thin to that mass. The inequality \(5(k-3)_+\le\binom{k}{2}\) gives a source clipped mean at least \(6/5-(6/5)^2/10-o_Q(1)>1\), conditional on the residue class. For smaller mass, order primes increasingly. At multiples of \(q\), let \(\alpha\) be the mass of earlier remaining primes \(\le\sqrt{M/q}\), with total predecessor mass \(t\). At most one other predecessor can exceed this cutoff on the source. Three hits therefore cost at most \(\alpha^3/6+\alpha^2(t-\alpha)/2\) in reciprocal main terms. On the target, the probability of a preceding hit has lower main term \(\alpha-\alpha^2/2\) by the first two inclusion–exclusion terms restricted to small predecessors. The source coefficient after division by \(\alpha\) is at most \(3t^2/16\), whereas \(1-\alpha/2\ge1-t/2\); at \(t\le6/5\) the latter is larger. Multiply by \(M/(Qq)\) and sum. This leaves the \(h=0\) classes.

## Charging the fifth source hit to its largest prime

On a multiple of a remaining prime \(q\) put \(X=M/q\). Earlier primes \(p<q\) are small if \(p\le X^{1/3}\). Write \(t\) for the total earlier reciprocal mass, \(a\) for its small part, and \(e_i\) for the elementary symmetric sums of the small reciprocals. At most two nonsmall predecessors can occur on the source. Their individually realizable reciprocal mass is at most
\[
                 b=\min(t-a,\,11/10),
\]
for sufficiently large \(X\), since \(\sum_{X^{1/3}<p\le X}1/p=\log 3+o(1)\). The reciprocal sum of their realizable unordered pairs is at most \(\min(b^2/2,4/25)\). Indeed the sum over all prime pairs \(X^{1/3}<p<p'\), \(pp'\le X\), is bounded by
\[
 \int_{1/3}^{1/2}\log((1-u)/u)\,du/u+o(1)
 \le \log 2\,\big(3\log(3/2)-1\big)+o(1)<4/25 .
\]
This follows by Mertens' prime reciprocal estimate and the secant bound on the convex logarithm, as in the [prime-pair density calculation](PrimePairAllDensities.md). For \(X\) below a fixed cutoff the total number of multiples in these \(q\)-rows is \(O_{\rm cutoff}(\pi(M))=o(M)\), so they can be ignored in both estimates with this error.

A fifth or later hit needs at least four predecessors. They include either four small primes, three small and one nonsmall, or two small and two nonsmall. For four smalls bound the frequency by any of \(e_4,e_3/4,e_2/6\), since four hits contain four triples and six pairs. For the middle case use any of \(e_3 b,e_2 b/3,e_3\). For the last case use \(e_2\min(b^2/2,4/25)\). These are main-term bounds, normalized by \(M/(Qq)\). Using \(3e_3\le a e_2\) and \(12e_4\le a^2 e_2\) gives the common upper coefficient \(e_2 U(a,b)\), with
\[
 U(a,b)=\min(a^2/12,a/12,1/6)
       +\min(ab/3,b/3,a/3)+\min(b^2/2,4/25).
\]

On the target a third or later hit only needs two preceding small hits. Let \(g\) be the piecewise linear interpolation on the nonnegative integers of \(g(i)=1/\binom{i+2}{2}\). This function is decreasing and convex. Take any supporting affine function \(A+Bu\) at \(a\); then \(B\le0\). For the number \(j\) of preceding small hits, one has
\[
     1_{j\ge2}\ge A\binom j2+3B\binom j3 ,
\]
by multiplying the supporting-line inequality at \(j-2\) by \(\binom j2\). The right side is zero for \(j<2\). Every pair and triple of small predecessors has product at most \(X\), so their counts have the required main terms in the shifted interval. Since \(3e_3\le ae_2\), their combination is at least \(e_2g(a)\). All chosen coefficients are bounded. The aggregate tuple error estimates above apply also when a different one of the upper bounds is used at each \(q\).

## The one-dimensional comparison

Twice the target-minus-source lower main term, in units of \(M/Q\), is therefore bounded below by
\[
        \sum_q\frac1q F(t_q,a_q)-O(1/z),\qquad
 F(t,a)=a^2\big[g(a)-U(a,\min(t-a,11/10))\big].
\]
Indeed \(2e_2\) differs from \(a^2\) by at most \(a/z\). Let \(c\) be the reciprocal mass of the remaining primes up to \(M^{1/4}\). At these early primes \(a=t\). Subsequently \(a\le\min(c,t)\). The \(t_q\) are the left endpoints of successive intervals of widths \(1/q\le1/z\). Both \(F(t,t)\) and the lower envelope \(\min(0,\min_{0\le a\le\min(c,t)}F(t,a))\) are uniformly Lipschitz in \(t\) on this compact range: the formulas are Lipschitz and an admissible \(a\) can be clipped by the change in the endpoint. The sum is bounded below up to \(O(1/z)\) by
\[
 \int_0^c F(t,t)\,dt
 +\int_c^{11/5}\min\big(0,\min_{0\le a\le\min(c,t)}F(t,a)\big)\,dt.       \tag{2}
\]
Extending the second integral is allowed because its integrand is nonpositive.

For \(c\le1/2\) all the relevant brackets are nonnegative: \(g(a)\ge2/3\) and \(U(a,b)\le (1/2)^2/12+(1/2)(11/10)/3+4/25\). For \(1/2\le c\le11/5\) the following finite rational certificate bounds (2) from below. Use mesh \(1/100\) in both variables. For \(j/100\le a\le(j+1)/100\) and \(b\le h/100\), put \(l=j/100,\ r=(j+1)/100,\ D=g(r)-U(r,h/100)\). A valid lower bound for \(F\) on the cell is \(L(j,h)=\min(l^2D,r^2D)\). With \(k=\lfloor100c\rfloor\), sum \(L(i,0)/100\) over \(0\le i<k\). For each \(k\le i<220\) add
\[
 \frac1{100}\min\left(0,\min_{0\le j\le k}L(j,\min(110,i+1-j))\right).
\]
This includes the entire crossover cell. Where that cell belongs to the early integral, its actual \(a=t\le c\) is still in the allowed range and the same nonpositive bound is valid. The smallest of the 171 bounds is \(46416641/6000000000>0\), at \(k=106\). The [integer and rational replay](check_half_price.py) gives all definitions and compares the integer-scaled entries with their rational formulas. The [Lean certificate](HalfPrice.lean) also checks the mesh minimum and three local inequalities. Summing the conditional estimates over the fixed classes gives an \(O(M/z)+o_Q(M)\) error. Taking \(M\to\infty\), then \(z\to\infty\), proves (1).

## Real prices and valuations

The endpoint \(b=1\) is the established one-versus-two comparison for distinct prime divisors. The argument for that comparison is recalled below to specify the needed uniformity. At \(b=0\) the first-moment comparison is immediate. On each interval \([0,1]\) and \([1,2]\), the integer-valued \(K\) makes \((K-b)_+\) affine in \(b\); \((K-2b)_+\) is convex. Interpolation proves the bound at every intermediate \(b\), uniformly. It also holds on any fixed residue class for primes coprime to the modulus: the tuple estimates used above and at \(b=1\) apply on that class.

For completeness, the endpoint \(b=1\) follows by thinning to mass \(3-\sqrt3\) when the mass is at least that large: \(3(k-2)_+\le\binom k2\) yields a clipped source mean at least one up to \(o(1)\). Below this mass remove the small primes by fixed residue classes as above. If there is a fixed hit, first moments suffice. Otherwise, at \(q\) use small predecessors up to \(\sqrt{M/q}\), of mass \(a\). The two source predecessors require either two small or one small and another; their upper coefficient is \(a^2/2+a(t-a)\), versus a target lower coefficient \(a-a^2/2\) for one hit. The difference is \(a(1-t)\). The ratio \(a/t\) is initially one and then nonincreasing, since \(a\) is nonincreasing after \(q>M^{1/3}\). Thus its weighted covariance with \(1-t\), under weights \(t/q\), is nonnegative. The sum of \(t(1-t)/q\) approximates \(m'^2/2-m'^3/3\ge0\) up to \(O(1/z)\) for the remaining mass \(m'<3-\sqrt3\). The ratio is bounded by one, including when this approximation has small negative error. This proves the conditional endpoint. This binary comparison and its decreasing-ratio argument precede (1).

Consider now a true valuation score \(W(x)=\sum_p\lambda_p v_p(x)\), where outside a fixed finite set the prices are \(c1_P(p)\), with \(1/2\le c\le1\). Cap each price at one. The original source hinge is at most the capped hinge plus the price surplus. On the target the decomposition is exact, since a site with positive surplus has capped score at least one. The first moment of the surplus on the target dominates that on the source. Pick \(z\) above the fixed exceptional primes. On the source the extra valuation above the first occurrence at primes \(p>z\) costs \(O(M/z)\), and ignoring such extra valuations on the target only lowers its hinge. Cap each remaining small valuation at an integer \(L\) and condition on its residue modulo \(\prod_{p\le z}p^L\). The ignored source tail costs at most \(M\sum_{p\le z}p^{-L}/(p-1)\). The small score \(u\) is now fixed on each class. If \(u\ge1\), first moments suffice. If \(u<1\), the residual target threshold is \(b=(1-u)/c\in[0,2]\); the residual source threshold \((2-u)/c\) is at least \(2b\). Apply the conditional comparison to the remaining prime hits and multiply by \(c\). For a fixed residue modulus the conditional comparison can use an additional fixed small-prime cutoff and then send it to infinity, just as in its proof. Let \(M\to\infty\) first, then take \(z,L\) arbitrarily large. This establishes
\[
                 \sum_S(W-2)_+\le \sum_I(W-1)_+ +o(M)
\]
in the stated price family. It also tolerates perturbations of the capped large-prime prices with vanishing reciprocal-weighted total absolute error: source costs use \(\sum_{p>z}|\Delta_p|/(p-1)\), and the target uses only first hits, costing at most \(M\sum_{p>z}|\Delta_p|/p+\pi(M)\).
