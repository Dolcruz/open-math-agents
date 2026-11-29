# Three consecutive factors and arbitrarily many additional factors of one central binomial coefficient

Put $B(n)=\binom{2n}{n}$ and
$$
x(t)=840t+391,\qquad N(t)=\frac{x(t)^2-1}{840},\qquad a(h)=840h^2+82h+2 .
$$
For every $m\ge1$ there is a positive integer $d$ for which a set of $t$ of positive upper natural density satisfies
$$
N(t)(N(t)-1)\prod_{j=0}^{m}\bigl(N(t)-a(jd)\bigr)\ \mid\ B(N(t)).
$$
Here $a(0)=2$, so every product includes the consecutive factors at offsets $0,1,2$. One can require $d$ to be divisible by any prescribed positive integer. The added offsets grow quadratically. Offset 3 is missing.

There is also one infinite set of offsets with simultaneous realizations for each finite subset. There are positive integers $d_i$ with $d_i>\sum_{\ell<i}\ell d_\ell$ such that, for each $k$, one can include **all** offsets
$$
 a\!\left(\sum_{i=1}^k j_i d_i\right),\qquad 0\le j_i\le i,
$$
together with $0,1$, on a set of parameters of positive upper natural density. The set of successful parameters may depend on $k$.

For the explicit parameter $t=1279991122044$ and step $d=1$, the product at offsets $0,1,a(0),\ldots,a(15)$ divides $B(1376236908910625759357304830)$. The same endpoint fails at offset 3. Its factor $4897640245233543627606067$ divides $N-3$ and has valuation zero in $B(N)$. Lean verifies the positive and negative assertions, including all prime certificates and valuations. [Exact eighteen-offset witness](./Erdos396AnchoredWitness.lean)

## A carry that survives moving the endpoint

Land introduced this quadratic family in his work on Erdős 727. The three square discriminants $1,29^2,41^2$ give the first three shifts. CurioSAI's four-shift extension adds the fixed offset 171. Their recurrence result for dilated windows gives many eligible common differences for linear patterns of intrinsically divisible integers. Here the endpoint remains Land's quadratic and the same three consecutive factors stay in every product. Recurrence is applied to its **parameter** after protecting carries against the resulting change of endpoint. [Land's proof and formalization](https://github.com/beetree/math_erdos_727) · [CurioSAI's four-shift argument](https://github.com/parton69/open-math-agents/blob/e6ad3c8a2cdd0e6e8d86cf22e53c6bbcc469c75f/research/erdos396/curiosai/four-shifts.md) · [Recurrence for dilated windows](https://github.com/parton69/open-math-agents/blob/4d6f7dd65a8059345a54bd744f55372da287e028/research/erdos396/curiosai/dilated/README.md)

The identity behind the transfer is
$$
840\bigl(N(t)-a(h)\bigr)=(x(t-h)-41)(x(t+h)+41).
$$
For fixed $h$, the difference between $N(t)$ and $N(t\pm h)$ is $O_h(X)$ when $X\le t<2X$. If for $M=p^\ell$ the residue of $N(t\pm h)$ lies between $M/2+X\log X$ and $M-X\log X$ inclusive, it remains in the upper half after the shift, for sufficiently large $X$. This supplies a Kummer carry at $N(t)$. We call the former condition a protected carry. [Lean residue transfer and polynomial identities](./Erdos396StableCarries.lean)

## Density available for protected carries

Work on dyadic blocks $X\le t<2X$. There is a sequence $Y_X=X^{\gamma_X}$ with $\gamma_X\to0$, $Y_X\to\infty$, and a set $A$ occupying more than $10.18\%$ of each sufficiently large block, with the following properties there.

* For $p>Y_X$, no $x(t)-s$ for $s\in\{1,-1,29,-29,41,-41\}$ is divisible by $p^2$.
* If $p>Y_X$ divides such a factor, $N(t)$ has a carry at $p$. For $s=\pm41$ at least one carry is protected.

Here is the calculation. First fix $0<\gamma<1/2$ and retain primes $p\ge X^\gamma$. The finitely many primes dividing slopes or root differences disappear eventually. The square-divisor cost is $o(X)$ since the six linear factors have size $O(X)$, with at most one residue class per factor modulo $p^2$; sum $O(X/p^2+1)$ up to $O(\sqrt X)$. Write $u=\log p/\log X$. For a fixed factor, impose $x(t)-s=pc$ and let $t$ run over its one root progression of length $X/p+O(1)$. There
$$
\frac{N(t)}{p^2}=\frac{c^2}{840}+\frac{2s c}{840p}+\frac{s^2-1}{840p^2}.
$$
The possible residue of $c^2$ modulo 840 is $((391-s)p^{-1})^2\bmod840$.

On compact subintervals with $0<u<1$, the cuts $\{N(t)/p^\ell\}$ for $3\le\ell<2/u$ are jointly equidistributed, uniformly in $p$ and the root class. For $u<1/2$ one may include $\ell=2$ in the same vector. To verify this, write $t=t_0+pz$, and fix a nonzero integer Fourier mode. If its largest active index is $\ell_*\ge3$, the quadratic leading coefficient has reduced denominator $q=p^{\ell_*-2}$ once fixed prime divisors of $840$ and of that mode are excluded. The term for $\ell=2$ has integral quadratic coefficient. With $Z=X/p+O(1)$, on trimmed bands $q,Z$ tend to infinity by fixed powers of $X$ and $q/Z^2\ll X^{-\eta}$ for some $\eta>0$, because $u\ell_*<2$. Quadratic Weyl differencing gives uniform cancellation. With only $\ell=2$ active, $c=c_0+840z$ and the nonconstant phase modulo 1 has reduced denominator $p$ from its linear coefficient $2s/p$ times the mode. Complete periods suffice when $u<1/2$. Finite Fourier approximation of boxes gives the equidistribution claim. This is the quadratic estimate used for the original Land family. [Three-shift calculation](https://github.com/parton69/open-math-agents/blob/e6ad3c8a2cdd0e6e8d86cf22e53c6bbcc469c75f/research/erdos396/curiosai/three-consecutive.md)

For $u<1/2$, put $j=\lfloor 2/u\rfloor$ off the endpoints. At each of the four ordinary roots all indices $2,\ldots,j$ are used. The upper failure fraction is $2^{1-j}+o(1)$. At the two roots requiring protection use just the indices $\lfloor1/u\rfloor+1,\ldots,j$. Each of their moduli is at least $X^{1+\eta}$ on a trimmed band, so deleting $X\log X$ from each end of the upper half costs $o(1)$ by equidistribution (first use a fixed-width approximation, then shrink). Since $\lfloor1/u\rfloor=\lfloor j/2\rfloor$, summing root progressions over primes gives the respective costs
$$
 S=\sum_{j\ge4}2^{1-j}\log(1+1/j),\qquad R=\sum_{j\ge4}2^{-j+\lfloor j/2\rfloor}\log(1+1/j).
$$

For $1/2<u<1$, the $p^2$ cut is determined by $c^2\bmod840$ with a vanishing correction of the sign of $s$. Residues above 420, or residue zero with negative sign, give a carry; residue 420 with positive sign would also suffice. Among the 192 units modulo 840 the six failure counts in the displayed root order are $64,0,64,0,0,32$. The two protected roots never attain 0 or 420: their residue sets are $\{700\}$ and $\{144,456,576,624,744,816\}$. Their successful $p^2$ cuts therefore also have the required margin since $p^2\gg X^{1+\eta}$ on a trimmed band. At failed $p^2$ classes, $\ell=3$ gives another uniform cut for $1/2<u<2/3$, protected when needed. For $2/3<u<1$ we charge the full failure weight. Mertens' formula for primes in fixed reduced residue classes gives upper cost
$$
\frac56\left(\frac12\log(4/3)+\log(3/2)\right)=\frac5{12}\log3.
$$

For fixed $\gamma$, only finitely many band boundaries occur. Their deleted strips have arbitrarily small total reciprocal-prime mass. The endpoint error from counting one linear root progression is $O(\pi(CX))=o(X)$ in total; the range $X<p<CX$ also has reciprocal-prime mass $o(1)$. For all fixed $\gamma$, the limiting lower block proportion is thus at least
$$
 1-4S-2R-\tfrac5{12}\log3=0.10189952\ldots .
$$
Take a sequence of fixed $\gamma$ decreasing to zero and pass to the next only on sufficiently large dyadic blocks to keep the proportion above $0.1018$ and $X^\gamma$ tending to infinity. This defines a single set $A$ once and for all. No assertion about independent prime factors is used. [Rational bounds for the infinite series and modular counts](./Erdos396StableCarries.py)

For any **fixed** finite collection of distinct shifts in this construction, primes $p\le Y_X$ cause a deficiency on $o(X)$ parameters in a block. For clarity, at each fixed prime, remove arbitrarily small $p$-adic neighborhoods of the roots of $N'$ and of the product of the shifted polynomials. On small residue balls away from those roots the demand is bounded and the polynomial, after rescaling its derivative, permutes all higher residue digits. Arbitrarily many high digits occur almost surely. For the other primes the roots are simple and distinct and square-divisor losses above a fixed $P$ have upper proportion $O(\sum_{p>P}p^{-2})$. On the remaining roots one carry suffices. In $X^{1/(2v)}<p\le X^{1/v}$ the next $\lfloor v/2\rfloor$ digits above the first are uniform on complete lifts; the modulus $p^{1+\lfloor v/2\rfloor}$ is at most $X^{3/4}$ for $v\ge4$. Counting full periods bounds the failure by $O((2/3)^{\lfloor v/2\rfloor}/p)$ per root after normalization. The harmonic prime sum in each such band is bounded. Summing on $v=2^j/\gamma$, letting $\gamma\downarrow0$, then $P\to\infty$, gives the assertion because $\gamma_X\to0$. This also handles the combined valuations at primes shared by different shifts. [Detailed small-prime argument](https://github.com/Dolcruz/open-math-agents/blob/7f8e4c90b71e679c6fe8a9d8b93df586910caaa4/research/erdos396/power-families/Erdos396ParameterScale.md)

## Choosing the parameter differences

If a fixed finite set $H$ of nonnegative integers contains zero and $t,t-h,t+h$ all lie in $A$ for each $h\in H$, delete the $O_H(1)$ parameters near either dyadic boundary. The remaining translates use the same $Y_X$. For $p>Y_X$ dividing an added row, the centered identity gives a prime divisor of one of the two protected factors at $t\pm h$. It occurs to exponent one. For large $X$, $Y_X$ exceeds the fixed prime divisors of all differences of distinct offsets and both linear roots in any one row have fixed difference $2(41+840h)$. Thus one carry pays the full demand. The three original rows are already covered above $Y_X$; below $Y_X$ discard $o(X)$ parameters as above.

For any set $E$ of positive upper natural density, any $m\ge1$ and any $Q\ge1$, some positive multiple $d$ of $Q$ satisfies
$$
\overline d\left(\bigcap_{j=-m}^{m}(E-jd)\right)>0.
$$
Indeed along a sequence of dense initial intervals, partition into blocks of a sufficiently large fixed length divisible by $Q$. A positive fraction have density at least a fixed fraction of the initial density. In each such block a residue class modulo $Q$ is dense. Finite Szemerédi gives a progression of length $2m+1$ in that class. There are only finitely many possible positive differences; counting the distinct centers and passing to a subsequence proves the claim. [Szemerédi's theorem](https://doi.org/10.4064/aa-27-1-199-245)

Apply this fact to $A$. This proves the equally spaced parameter version with $H=\{0,d,\ldots,md\}$. Iteratively apply it with $m=i$ to the intersection produced at stage $i-1$, choosing $Q$ larger than the total previous span. The new intersection enforces membership of $t+\sum_{j\le i}e_jd_j$ in $A$ for all $-j\le e_j\le j$ and has positive upper density. At each finite stage the transfer discards a set of natural density zero, which preserves positive upper density. This proves the infinite-set assertion.

The density estimate and recurrence are paper proofs. The Lean files check the transfer arithmetic, the exact finite witness, and its failure at the next consecutive offset. The family only supplies offsets with $840a+1$ a square via the centered identity. In particular $840\cdot3+1=2521$ lies strictly between $50^2$ and $51^2$.
