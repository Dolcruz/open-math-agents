# Short divisors and arithmetic progressions in an interval

Let $I$ contain $M$ consecutive positive integers and let $D$ be upward closed under divisibility. Write $Y=|I\cap D|$. Fix $\theta>0$. For $M^\theta\le P\le M$, put $B=|D\cap[1,\lfloor M/P\rfloor]|$. Let $\gamma=1.67513\ldots$ be the largest real root of $x^3-4x+2$. For every fixed $r>\gamma$,
\[
                         B\ll_{\theta,r}(Y/P)^r . \tag{1}
\]
There is no assumption on overlap between generators. If $B>0$ a short divisor has at least $\lfloor P\rfloor$ interval multiples. We use integral $P$ below; rounding down gives the real version with an absolute constant.

## Compression into one residue class

Fix a progression length $k\ge2$. Choose a prime $q$ between $P/(3k)$ and $P/k$ coprime to at least half the $B$ short divisors. Such a choice exists for all sufficiently large $M$. Every $d\le M$ has $O_\theta(1)$ prime divisors in this range, whereas the number of primes in the range tends uniformly to infinity. Averaging over the primes gives the assertion, including when $B=1$.

Take the least populated residue class $R$ modulo $q$ among the occupied positions in $I$, and put
\[
          S=\{(y-R)/q:y\in I\cap D,\ y\equiv R\pmod q\}.
\]
Then $|S|\le Y/q$. For each of the chosen $d$ coprime to $q$, the interval contains at least $kq$ consecutive multiples of $d$. In the first $q$ there is a multiple $z$ congruent to $R$. Hence $z,z+qd,\ldots,z+(k-1)qd$ all belong to this same residue class in $I\cap D$. Dividing out $q$ shows that $S$ contains a $k$-term arithmetic progression of step **exactly $d$**. Thus one set of at most $3kY/P$ integers realizes at least $B/2$ distinct progression steps.

For example, take $k=7$. From each progression $x,x+d,\ldots,x+6d$ form the ordered pair $(a,b)=(x+6d,x)$. The coordinates lie in $S$, $a+b\in2\cdot S$ and $a+2b\in3\cdot S$, where the dots denote dilations. The distinct steps give distinct differences $6d$. The four-projection theorem of Katz and Tao bounds their number by $|S|^{7/4}$. This gives the explicit-exponent case $B\ll_\theta(Y/P)^{7/4}$. [Katz and Tao, Theorem 1.1](https://arxiv.org/pdf/math/9906097)

For the general exponent, the rational-projection result of Katz and Tao gives a fixed finite set of rational observation times for each $r>\gamma$. In the interpolation form the observations are $(1-t)a+tb$ and the target is the difference $b-a$. Equivalently, change coordinates in the rational plane to send the target direction to infinity; all other projective directions become finite rational times. Multiply times by a common denominator and translate the resulting integer indices so they belong to $\{0,\ldots,k-1\}$ for some fixed $k$. If a set $S$ contains a progression $x+jd$ for each represented step $d$, choose $a=x+j_0d$ and $b=a+Ld$, where $L$ is the common denominator and $j_0$ the translating index. Every observed value then belongs to $S$ and the target is $Ld$. The number of represented steps is $O_r(|S|^r)$. Applying this to the compressed cell proves (1). [Katz and Tao, *New bounds for Kakeya problems*](https://doi.org/10.1007/BF02868476) · [Tao, rational slopes and the limiting exponent](https://arxiv.org/abs/2511.15135)

## Exceptional primes in a matching obstruction

Suppose at most $h$ primes have unrestricted multiplicity in the minimal generators and all other primes occur at most $b$ times, for fixed $h,b$. Then
\[
   |D^\circ\cap[1,M]|\le(\log 2+o(1))Y
   \quad\text{if}\quad
   Y\le M^\alpha,\qquad
   \alpha<\frac{\gamma}{\gamma+h(\gamma-1)}. \tag{2}
\]
Use the exact exceptional-prime cells of [ExceptionalCutPrimes.md](ExceptionalCutPrimes.md). Choose $r>\gamma$ and $\eta>0$ sufficiently close to $\gamma$ and zero, respectively, that $(r-1)\alpha<r(1-\alpha-\eta)/h$. Cells with exceptional part $t\le M^{1-\alpha-\eta}$ obey the restricted bounded-multiplicity estimate as before. In each remaining cell some prime contributes a full power $P>M^{(1-\alpha-\eta)/h}$. Deletion leaves a member of $D$ through $M/P$, so (1) bounds the number of inputs for each such $P$ by $O((Y/P)^r)$. Sum over at most $h\log_2 M$ powers. The result divided by $Y>0$ tends to zero by the choice of $r,\eta$. If $Y=0$ there is no interior input.

Thus for $n\le M^{0.7127}$ the second-largest prime multiplicity of a failed matching cut must tend to infinity. For $n\le M^{0.5536}$ the third-largest must tend to infinity. The latter includes exponents strictly above $1/2$. The seven-term version alone gives the exact strict thresholds $7/10$ and $7/13$, respectively. These implications concern the matching condition used for [Erdős problem 708](https://www.erdosproblems.com/708).

The arithmetic-progression construction in each residue class is formalized in [ProgressionCutPacking.lean](ProgressionCutPacking.lean). [Finite divisor examples](check_generator_cuts.py) check the occupied cells, progression steps and pair counts. Direct product-cover consequences appear in [ShortCofactorCover.md](ShortCofactorCover.md) and [ThreePrimePowerCover.md](ThreePrimePowerCover.md).
