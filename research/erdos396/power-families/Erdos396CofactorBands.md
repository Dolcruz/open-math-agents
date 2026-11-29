# Kummer carries at large prime divisors of polynomial values

Write $B(n)=\binom{2n}{n}$. For the four-consecutive family of CurioSAI, put
$$
t=288v+23,\qquad x=(t^2-109)/12,\qquad N=(x^2-1)/24.
$$
There is an $\epsilon>0$ such that a set of parameters $v$ of lower natural density greater than $0.0013$ satisfies
$$
v_p\bigl(N(N-1)(N-2)(N-3)\bigr)\le v_p B(N)
\quad\text{for every }p\le N^{1/4+\epsilon}\text{ and every }p>N^{373/1000}.
$$
With upper cutoff $N^{374/1000}$ the lower density exceeds $0.017$, possibly with a different $\epsilon$. There are consequently $\gg X^{1/4}$ distinct such endpoints up to $X$ in each version. On this family the earlier upper cutoff was $64N^{3/8}$ and held at every parameter. The middle prime interval remains open. CurioSAI also has a different, degree-eight family with different cutoffs and a sparser sequence of endpoints. [Quartic family and lower-prime estimate](https://github.com/parton69/open-math-agents/blob/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/four-consecutive-beyond.md) · [Degree-eight family](https://github.com/parton69/open-math-agents/blob/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/four-consecutive-middle.md)

## A bound for each polynomial factor

Let $F,f\in\mathbf Z[V]$ have positive leading coefficients. Assume $f$ is irreducible over $\mathbf Q$, has degree $e\ge2$, and has no fixed prime divisor. For $0<a<b<1$, count pairs $(v,p)$ where $X<v\le2X$, $p$ is prime, $f(v)=ph$ and $X^a<h\le X^b$. Thus the prime being tested is larger than the parameter (by a fixed power). For $j\ge1$ divide over $\mathbf Q[V]$:
$$F/f^j=Q_j+R_j/f^j,\qquad \deg R_j<je.$$
When $R_j\ne0$ define $s_j=je-\deg R_j$. For $0<u<1$ form $J(u)=\{j:R_j\ne0,\ ju>s_j\}$. This is finite since $s_j=je-\deg F$ as soon as $je>\deg F$. Given a positive integer $m$, write $P_m(z)=2^{-z}\sum_{0\le i<m}\binom zi$, interpreting out-of-range binomial coefficients as zero. Then
$$
\limsup_{X\to\infty}\frac{\#\{(v,p)\text{ as above}: v_p B(F(v))<m\}}{X}
\ \le\ 2\int_a^b P_m(|J(u)|)\frac{du}{1-u}. \tag{1}
$$
The same normalized bound holds on any fixed proportional interval $AX<v\le BX$ ($0<A<B$), dividing by $(B-A)X$. This gives a root-by-root criterion for a window of any length once its factors are specified. In an application to a row of multiplicity $r$, one can take $m$ to be $r$ times the requested exponent since $p>h$ for large $X$. Constants shared across rows are handled separately. The estimate is one-sided for prime complementary quotients.

### Uniform distribution on the progressions used by the sieve

On $dh\mid f(v)$ run over the roots of $f$ modulo $dh$. For each root the parameter $v$ runs through an arithmetic progression. The position-$j$ test on $p=f(v)/h$ uses the fractional part of
$$h^jF(v)/f(v)^j=h^jQ_j(v)+h^jR_j(v)/f(v)^j.$$
Split the progressions by the fixed common denominator of the finitely many $Q_j$. The polynomial parts are now constant modulo one. If $u=\log h/\log X$, the amplitude of the last term is comparable to $X^{ju-s_j}$. Trim exponent boundaries where two such exponents coincide or one is zero. There are finitely many on $[a,b]$ since only finitely many indices can be active. On a compact remaining band the active exponents are positive and uniformly separated.

Fix a Fourier mode supported on the active indices. Among its nonzero coordinates let $j$ have the largest exponent and put $Y=h^j X^{-s_j}$. On a root progression of length $Z\asymp X/(dh)$, the absolute value of the $k$th derivative with respect to the progression index is comparable to $Y/Z^k$, for each fixed $k\ge1$. In fact the leading Laurent term is $c v^{-s_j}$ with $c\ne0$, and its $k$th derivative has nonzero coefficient. The remaining terms of the Laurent expansion are smaller by $O(1/X)$ after differentiation, uniformly on the proportional interval. Other coordinates are smaller by a fixed power. These estimates also hold on the fixed-denominator subdivisions.

For $h\le X^{b'}$ in any such band and $d\le D=X^{1-b'-\eta}$ with fixed $\eta>0$, $Z\gg X^\eta$. There are fixed $C,c>0$ with $X^c\ll Y\ll X^C$. Choose fixed $k\ge2$ so large that $Y/Z^k\ll X^{-c'}$ for some $c'>0$. The $k$th derivative test gives a normalized power saving, uniformly in $h,d$ and the root. Indeed the derivative is between constant multiples of $\lambda=Y/Z^k$, with $\lambda$ tending to zero and $Z^k\lambda$ tending to infinity by powers of $X$. This is enough in the explicit derivative estimate even when the phase oscillates more often than the progression has terms. [Arias de Reyna, explicit derivative bound](https://arxiv.org/abs/2407.02094)

For fewer than $m$ successes on the monitored positions, use a nonnegative trigonometric polynomial majorizing that union of boxes with integral at most $P_m(|J|)+\delta$. Continuous upper approximations and uniform trigonometric approximation give this for every $\delta>0$. Each nonconstant frequency then has the power saving above. Using a pointwise majorant matters because the individual upper-bound sieve coefficients have both signs.

### Summing over complementary divisors

Apply Martin's upper linear sieve to the quotient $f(v)/h$. For clarity, write $\sigma(n)$ for the number of roots of $f$ modulo $n$, $G(h)=\prod_{q\mid h}(1-\sigma(q)/q)^{-1}$, and use his multiplicative function $\sigma^*(q^r)=\sigma(q^r)-\sigma(q^{r+1})/q$. An exact cofactor $h$ with prime quotient $p>h$ has $\sigma^*(h)>0$, because the root at $v$ has exact valuation at each prime dividing $h$. Closed bands can always be enlarged by arbitrarily small exponent widths.

On one band $a'<u<b'$ choose the upper sieve of level $D$ above with sifting threshold $z=D$ ($\eta$ chosen with $1-b'-\eta>0$). The actual prime quotients exceed $D$. The sum of sieve weights over the divisors of any quotient majorizes its sifted indicator and is nonnegative, so it can multiply the box majorant. The contribution of nonconstant Fourier modes is $o(X)$ even after summing the absolute errors. The Rosser weights have absolute value at most one, $hd\le X^{1-\eta}$, and $\sigma(hd)\ll_{f,\varepsilon}(hd)^\varepsilon$. Thus the sum of the progression lengths with multiplicity is $O_{f,\varepsilon}(X^{1+\varepsilon})$, which absorbs a uniform power saving on taking $\varepsilon$ small enough. Endpoint errors from all the constant terms are $O(X^{1-\eta+o(1)})$.

For the remaining constant mode, Martin's equations (51)–(53) give a uniform upper bound for the inner sieve at each allowed $h$. In extending the Euler correction in (52) to *all* prime divisors of $h$, the omitted primes $q\ge z$ are eventually outside the fixed discriminant and leading-coefficient primes. At an allowed good $q^r\Vert h$, simple lifting gives $\sigma(q^r)=\sigma(q^{r+1})=\sigma(q)\ge1$. Its correction is $(1-1/q)/(1-\sigma(q)/q)\ge1$. The extension is therefore valid as an **upper** bound also for $h>z$. This is the place where the full initial cofactor interval in Martin's original proposition used $h\le z$.

After this extension the $h$ sum is the positive sum of $G(h)\sigma^*(h)/h$ on $X^{a'}<h\le X^{b'}$. Taking the difference of the two asymptotics in his (55) gives the same Euler constant times $(b'-a')\log X+O(1)$. In (53) and (56) the Euler constants cancel, and the linear sieve at $s=1$ supplies the factor $2$. The normalized bound on this band is consequently
$$ (P_m(|J|)+\delta)\frac{2(b'-a')}{1-b'-\eta}+o(1). $$
A discarded boundary strip obeys the same inequality with box weight one. Subdivide the compact bands, send $X$ to infinity first, then let $\eta,\delta$, the mesh and the trim widths decrease to zero. This proves (1). No lower bound for prime values in a digit box is used. [Martin, *Lower bounds for the number of smooth values of a polynomial*, §§3–5](https://arxiv.org/pdf/math/9807102)

## The fourth row on the quartic family

Above $2t$, the eight linear factors in the first three rows are too small to contain $p$. The remaining two centered quadratics already meet their valuation requirements there. For $y=x+1$ or $y=x-7$ paired with $z=x-1$ or $z=x+7$, respectively, $z-y$ is $-2$ or $14$ and $2|z-y|y<p^2$ for $p>2t$. The residues of $(y/p)^2\bmod24$ are $0$ or $16$, giving a carry in each case with the indicated sign. This is the centered-factor argument of the source. It leaves just the two shifted quadratics at the fourth row. [Centered factors and exact inequalities](https://github.com/parton69/open-math-agents/blob/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/four-consecutive-lift.md)

Write
$$ f=1152v^2+136v+3,\qquad g=432v^2+87v+4. $$
Then $N-3=4fg$ and $8g=3f+t$. Both quadratics have nonsquare discriminant (their discriminants are $64\cdot73$ and $9\cdot73$ respectively) and neither has a fixed prime divisor, as seen at $v=0,1$. If $f=ph$ or $g=ph$ the respective formulas are
$$
 \frac{N}{p^2}=\frac32h^2+h^2\left(\frac{t}{2f}+\frac3{f^2}\right),\qquad
 \frac{N}{p^2}=\frac{32}{3}h^2+h^2\left(-\frac{4t}{3g}+\frac3{g^2}\right).
$$
In each case $s_2=1$. For the third position $s_3=2$ since $N$ has degree four. If $p=X^{\beta+o(1)}$ and $1<\beta<3/2$, then $u=2-\beta+o(1)$. There is one moving cut for $4/3<\beta<3/2$ and two for $1<\beta<4/3$. In fact $p^4>2N$ and $N\bmod p=3$ for large $X$, so these are all the possible carry positions at the two branches away from the boundaries. Each $p$ occurs to the first power in its quadratic since $p^2$ exceeds the value. A common divisor of both quadratics would divide $8g-3f=t$, impossible for $p>2t$. Such a prime divides no other row. The normalized upper loss per branch on a compact $\beta$ interval is bounded by integrating
$$
 \frac{d\beta}{\beta-1}\quad (4/3<\beta<3/2),\qquad
 \frac{d\beta}{2(\beta-1)}\quad (1<\beta<4/3).
$$
A finite constant in $X$ or in the prime cutoff changes only the arbitrarily narrow boundary strips. Above a constant times $X^{3/2}$ every prime passes by the original quartic proof. [Deterministic high-prime bound](https://github.com/parton69/open-math-agents/blob/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/four-consecutive-quartic.md)

The source gives lower density greater than $0.03362$ for simultaneously satisfying every $p\le CX$ (any fixed $C$), and bounds the cost of extending this through $X^{1+\gamma}$ by $O(\gamma)+o(1)$. For an upper cutoff $N^\theta$ with $4/3<4\theta<3/2$, the additional upper loss from both branches is at most $2\log((1/2)/(4\theta-1))$. This dyadic calculation gives the same upper natural density bound by summing proportional intervals. Taking $\theta=373/1000$ costs at most $2\log(125/123)$. The difference from $0.03362$ exceeds $0.00135$, leaving room to take $\gamma>0$ such that the final density exceeds $0.0013$ and $\epsilon=\gamma/8$ suffices at the lower cutoff. Taking $\theta=374/1000$ leaves more than $0.01755$ before the small lower strip. The two sufficient inequalities for these conclusions are independently checked by rational arithmetic.

The general sieve and density estimates are paper proofs. Lean checks the quartic identities, the two exact rational phases, the criterion for one of the two possible carries, all four digit patterns on each branch, and the logarithmic comparison for the $0.373$ cutoff. The theorem for arbitrarily many consecutive terms in Erdős 396 remains open. [Lean certificates](./Erdos396CofactorBands.lean) · [Exact rational bounds and sample valuations](./Erdos396CofactorBands.py)
