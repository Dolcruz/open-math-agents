# Simultaneous divisors from a consecutive window in Erdős 396

Write $B(n)=\binom{2n}{n}$. Let $K(n,H)$ be the maximum cardinality of a subset of $n-H+1,\ldots,n$ whose **combined product** divides $B(n)$, for $1\le H\le n$. The full problem requires $K(n,H)=H$ for at least one $n$ for every $H$. The following results concern all prime divisors.

Let $X\to\infty$ through positive integers, average uniformly over $X\le n<2X$, and let $H=\lfloor X^\alpha\rfloor$ for fixed $0<\alpha<1$. The dyadic mean has the following orders and, in the first three cases, leading constants.

| Window exponent | Mean of $K(n,H)$ |
| --- | --- |
| $0<\alpha<1/3$ | $(C_\alpha+o(1))H/\log X$, with $C_\alpha>0$ |
| $1/3\le\alpha<1/2$ | $(2\log(4/3)+o(1))H/(\log X)^2$ |
| $\alpha=1/2$ | $(J(1)+o(1))H/(\log X)^2$, with $J(1)>0$ |
| $1/2<\alpha<1$ | $\asymp_\alpha \sqrt X/\log X$ |

In the second range the difference between $K(n,H)$ and the count of balanced semiprimes $pq$ in the interval, $3p/2\le q\le 2p$, is $o(H/\log^2 X)$ in mean absolute value. In the first and last ranges a fixed positive fraction of endpoints attain at least a fixed positive multiple of the stated order. These conclusions allow omissions anywhere in the window. A second theorem determines the maximum length **without omissions** when the primes being tested extend up to a subpower of $X$. [Binary cutoff theorem](./Erdos396BinaryCeiling.md)

## A prime can be used only as often as it occurs in the binomial coefficient

If $p\mid m$ and $2i<p$, then $v_p B(m+i)=v_p B(m)$. In fact
$$(x+1)B(x+1)=2(2x+1)B(x).$$
For $m\le x<m+i$ none of the factors $x+1,2(2x+1)$ is divisible by $p$; the nonempty case has $p>2$. In particular if $p\mid m$, $2i<p$ and $p^2>2m$, the row $m$ cannot be selected at $n=m+i$. Its units digit in base $p$ is zero and there is no higher carry. For any selected row $m$ we have $P^+(m)\le\max(2H,2\sqrt X)$.

In any feasible subset, the number of rows divisible by at least one prime $p\le z$ is at most
$$\sum_{p\le z}v_pB(n)\le\sum_{p\le z}\frac{\log(4X)}{\log p}.$$
Kummer's formula gives the last inequality by counting possible carry positions. Take $z=H/(\log X)^4$. The sum is $O_\alpha(z/\log X)$, by splitting at $\sqrt z$ and applying the prime number theorem. We may discard this many rows from an optimal subset. Conversely every collection of intrinsically divisible rows $m\mid B(m)$ with all prime divisors above $2H$ is simultaneously feasible. Such rows are pairwise coprime since their differences are smaller than $H$.

For $\alpha<1/3$ a uniform upper bound $K(n,H)\ll_\alpha H/\log X$ also follows by charging primes up to $H^{1/4}$ and applying the elementary upper-bound sieve for integers coprime to their product in an arbitrary interval of length $H$. The sieve dimension is one, its remainder per squarefree divisor is at most one, and level $H^{2/3}$ suffices. [Upper-bound sieve](https://ford126.web.illinois.edu/sieve2023.pdf)

## Three or more large prime factors

Up to $o(H/\log X)$ in dyadic mean, $K(n,H)$ equals the number of integers $m$ in the window with $P^-(m)>2H$ and $m\mid B(m)$. It remains to justify the narrow strip $z<p\le 2H$. The number of $m\asymp X$ having $P^-(m)>z$ and a factor $p$ in that strip is
$$\ll_\alpha \frac X{\log X}\sum_{z<p\le 2H}\frac1p
 \ll_\alpha \frac{X\log\log X}{(\log X)^2}.$$
Indeed $m/p>1$ has a bounded number of factors, all greater than $z$. Fix all but its largest prime, bound the last prime count by $O((X/p)/(d\log z))$ for the fixed product $d$, then sum reciprocal primes above $z$ up to $2X$. Their reciprocal sum is bounded in terms of $\alpha$. Each possible $m$ lies in at most $H$ windows. Repeated large prime factors cost $o(X/\log X)$ globally by summing $O(X/p^2+1)$ up to $\sqrt{2X}$. Changing the cutoff from $2H$ to $X^\alpha$ costs the same negligible order. End effects from $X$ and $2X$ contribute $O(H^2/X)=o(H/\log^2 X)$ to window means for every fixed $\alpha<1$.

Let $w(u)=1-2^{1-\lfloor1/u\rfloor}$ for $0<u\le1$. Then
$$ C_\alpha=\sum_{k\ge 2}\frac1{k!}
\int_{u_j>\alpha,\;u_1+\cdots+u_k=1}
\prod_{j=1}^k\frac{w(u_j)}{u_j}\,du_1\cdots du_{k-1},\qquad
u_k=1-\sum_{j<k}u_j.$$
The sum is finite. For a prime $m\asymp X$, the intrinsic condition fails. The $k=2$ integral vanishes, and for $\alpha<1/3$ the $k=3$ integral is positive on a neighborhood of $(1/3,1/3,1/3)$.

For the formula apply Ford–Konyagin Proposition 3, (4.1), with cofactor one and required exponent one, to products of distinct primes $q_1\cdots q_k$ at $X<m\le2X$. On dyadic prime boxes separated by fixed exponent margins from $u=1/s$ and the domain boundaries, the fraction of successful tuples is $\prod w(u_j)$ with relative error $O(k^2\varepsilon)$ and power-saving additive error per box. Here $u_j=\log q_j/\log X$. Take $\varepsilon$ arbitrarily small compared with $\alpha$, and the parameter $\rho<\varepsilon$ small enough for the fixed margins. The positive exponents under consideration are bounded away from zero, so there are finitely many cuts $1/s$. The product constraint clipped to a coordinate box is one-simple in the sense of the proposition. Sum the $O((\log X)^k)$ boxes and use the prime number theorem as in their equation (6.1). With coordinates $m=q_1\cdots q_k$ and $u_1,\ldots,u_{k-1}$ the prime counting volume becomes $(1+o(1))\,dm\,du_1\cdots du_{k-1}/(\log X\prod u_j)$. Repeated factors have been removed and sorting accounts for $1/k!$. The same counting volume bounds the omitted margins using weight one. Send $X\to\infty$, then $\varepsilon$ and the margins to zero. This proves the mean formula. The positive-fraction assertion follows from the uniform upper bound and the positive mean on the same scale. [Ford and Konyagin, Proposition 3 and §6](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf)

As $\alpha\uparrow1/3$ the coefficient satisfies $C_\alpha\sim(81/16)(1/3-\alpha)^2$. Only triples contribute near this boundary. The allowed triangle in the first two coordinates has area $9(1/3-\alpha)^2/2$. Two coordinates exceed $1/3$ on one third of the triangle, and one exceeds $1/3$ on the other two thirds, by rescaling to the uniform simplex. The weights on either side are $1/2$ above and $3/4$ below. The average product of the three weights is $1/4$ and $1/(u_1u_2u_3)\to27$ uniformly. The limit takes $X\to\infty$ with $\alpha$ fixed first.

## The exact semiprime range

For $1/3<\alpha\le1/2$ a row with all prime factors above $z$ has at most two factors for all sufficiently large $X$. One prime alone exceeds $2H$ and $2\sqrt X$ and fails. For a usable semiprime $m=pq$ both primes are $\asymp\sqrt X$, by the upper bound on the largest prime and $m\asymp X$. Prime squares are negligible in the dyadic mean. At $\alpha=1/3$ there may be triples but all their primes belong to $(z,2X/z^2]$. Summing over two prime reciprocals in this strip and bounding the last prime count gives $O(X(\log\log X)^2/(\log X)^3)$ possible triples. Four factors are impossible.

When $\alpha<1/2$ both primes of any usable semiprime exceed $2H$, so its feasibility is intrinsic. For $5\le p<q$, the exact criterion is
$$ pq\mid B(pq)\quad\Longleftrightarrow\quad 3p/2\le q\le 2p.$$
The $q^2$ cut requires $q\le2p$. In that range the only possible carry at $p$ is the $p^2$ cut with remainder $p(q-p)$; it requires $2q\ge3p$. Both statements and the transfer to the common endpoint are checked in Lean. All eligible balanced rows can be used together. The capacity difference claimed above now follows from the small-prime charge and the negligible boundary triples. To count such products globally change variables to $m=pq$ and $r=q/p$ in the prime counting integral. Its Jacobian is $1/(2r)$ and both logarithms are asymptotic to $(\log X)/2$. Integration over $3/2<r<2$ gives $2\log(4/3)=0.5753641449\ldots$. [Lean carry and ratio proofs](./Erdos396WindowCapacity.lean)

## Windows comparable to the square root

More generally let $H=\lfloor\lambda\sqrt X\rfloor$ with fixed $\lambda>0$. Write $p=P\sqrt X$, $q=Q\sqrt X$, $i=t\sqrt X$, and let $D$ be $0<P<Q,\ 1\le PQ\le2,\ 0<t<\lambda$. Define $E$ in $D$ by the two conditions
$$ \big(\{t/P\}\ge1/2\ \text{or}\ \{Q/P\}\ge1/2\big),
\qquad \big(\{t/Q\}\ge1/2\ \text{or}\ \{P/Q\}\ge1/2\big).$$
Then $J(\lambda)=4\operatorname{vol}(E)/\lambda$. For any fixed $\lambda$ this volume is positive by restricting $t$ near zero and $3/2<Q/P<2$. For $0<\lambda<1/4$ it gives $J(\lambda)=2\log(4/3)$.

Indeed a usable rough semiprime has both primes on the square-root scale. With $n=pq+i$, the $p$ and $p^2$ cuts tend to the two tests shown, and all higher cuts vanish. The same holds for $q$. The region is bounded away from $P=0$ since $Q\le\max(2,2\lambda)$ for a successful row. Its boundary has measure zero. Thus the prime number theorem on fixed scaled rectangles, ordinary Riemann sums in $i$ and approximation off the boundaries give $(J(\lambda)+o(1))H/(\log X)^2$ individually acceptable rough semiprimes per endpoint in mean. For small $\lambda$ the units cuts are unavailable, leaving just the intrinsic ratio.

Two acceptable semiprimes can conflict only by sharing a prime. Such a pair has form $rs,r(s+h)$ with $r,s,s+h\asymp_\lambda\sqrt X$ all prime and $0<h\ll_\lambda1$. For fixed nonzero $h$ the two-linear-form upper sieve bounds the number of prime pairs $s,s+h$ by $O_h(\sqrt X/(\log X)^2)$, and there are $O_\lambda(\sqrt X/\log X)$ choices for $r$. Thus the mean number of conflicting pairs is $O_\lambda(H/(\log X)^3)$. Removing at most one row per pair leaves a simultaneous product. The contribution of small-prime rows to any optimum is bounded by the earlier charge. This proves the asymptotic including $\alpha=1/2$. [Two-dimensional upper sieve](https://ford126.web.illinois.edu/sieve2023.pdf)

## Windows longer than the square root

Each selected row has a prime divisor at most $\sqrt{2X}$. Indeed a prime row itself is $\asymp X$ and too large to be paid when $H=o(X)$. Charging one small divisor per remaining row gives a uniform upper bound $O(\sqrt X/\log X)$.

For a matching lower bound take $m=pq$ in $[X,2X-H]$ with the ratio $q/p$ in a fixed closed subinterval of $(3/2,2)$ of positive length. For every $0\le i<H=o(X)$ both primes divide $B(m+i)$. The fractions $(m+i)/p^2$ and $(m+i)/q^2$ differ from $q/p$ and $p/q$ by $o(1)$, and the chosen ratio gives strict interior carry margins at both squares. The prime number theorem gives $\gg X/\log^2 X$ such pairs. The bipartite graph of these edges at endpoint $n$ therefore has $\gg H/\log^2 X$ edges on dyadic average. Its two sides are disjoint at fixed $n$ since $p$ and $q$ are separated by a fixed ratio and $m=n+O(H)$. Each prime $p$ has potential partners in an interval of length $O(H/\sqrt X)$, and likewise for $q$. Brun–Titchmarsh bounds the maximum degree uniformly by $O_\alpha(H/(\sqrt X\log X))$ when $\alpha>1/2$. Taking an edge greedily deletes at most twice the maximum degree in edges. A matching of the resulting size contributes distinct primes all paid at the common endpoint. This gives mean $\gg_\alpha\sqrt X/\log X$, and the uniform upper bound gives the asserted positive proportion. [Brun–Titchmarsh and upper-bound sieves](https://ford126.web.illinois.edu/sieve2023.pdf)

For a finite illustration, among the 80 consecutive rows ending at 4095 the exact maximum is 11. One attaining subset is $4017,4018,4020,4029,4033,4040,4047,4070,4088,4089,4094$. The standard-library program maximizes over all feasible subsets by exact division, and compares the algorithm with independent exhaustive enumeration at smaller endpoints. Neither this example nor the asymptotic maximum over subsets supplies a full arbitrary-length consecutive product. [Exact integer replay](./Erdos396WindowCapacity.py)
