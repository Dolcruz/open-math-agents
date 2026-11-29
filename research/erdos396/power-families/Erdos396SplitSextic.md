# Two consecutive squared factors of a central binomial coefficient

Write $B(n)=\binom{2n}{n}$. Let $M=100800$, $w=76966$ and put
$$
F(t)=(t^2-1)(t^2-81)(t^2-100),\qquad N(t)=F(t)/M.
$$
For $t=w+Mk$, put $H=N(t)(N(t)-1)$. On **every fixed arithmetic progression of positive integers $k$**, the relative lower density of parameters satisfying both
$$
 H^2\mid B(N(t)),\qquad H^3\mid B(N(t)-2)
$$
is greater than $0.50988$. In particular there are infinitely many such endpoints. For any two fixed integer affine maps $k_i=a_i s+b_i$ with $a_i>0$, the two resulting endpoints both satisfy these divisibilities on a set of $s$ of lower density greater than $0.01976$.

Here lower density refers to the polynomial parameter. Erdős 396 asks for downward products of every consecutive length. These estimates cover two consecutive terms. The square and cube at $k=0$, and a general relation between the two endpoints, have independent Lean proofs. The asymptotic estimates below are paper proofs. [Lean certificates](./Erdos396SplitSextic.lean) · [Exact arithmetic for the density bound](./Erdos396SplitSextic.py) · [Problem 396](https://www.erdosproblems.com/396)

## The two rows

The symmetric size-six Prouhet–Tarry–Escott identity gives
$$
 F(t)-M=(t^2-25)(t^2-36)(t^2-121).
$$
Both sides follow by expansion. The two numerator rows have twelve distinct linear factors between them. Write $R=\{\pm1,\pm5,\pm6,\pm9,\pm10,\pm11\}$. The congruence $M\mid F(w)$ gives integrality on the chosen progression. Land and CurioSAI used quadratic polynomials and carry estimates at linear factors to study three consecutive first powers. Here the two rows split in degree six and the large-prime calculation requires two distinct carries at each prime. [Ideal moment identities](https://doi.org/10.1090/mcom/3917) · [Three consecutive first powers](https://github.com/parton69/open-math-agents/blob/e6ad3c8a2cdd0e6e8d86cf22e53c6bbcc469c75f/research/erdos396/curiosai/three-consecutive.md)

Fix any subprogression $t=w'\bmod K$, $M\mid K$ and $w'\equiv w\bmod M$. Use parameters in $[X,2X]$, with relative probabilities on that progression. For primes $p>P$, take $P$ larger than the prime divisors of $K$, all nonzero root differences and all nonzero Taylor coefficients used below. The set on which some $p>P$ satisfies $p^2\mid t-r$ for some $r\in R$ has upper relative proportion $O_K(1/P)+o(1)$. Indeed the total cost is bounded by summing $O_K(1/p^2+1/X)$ over $p\le\sqrt{2X+11}$. Outside this set a prime $p>P$ dividing $H$ occurs once in just one row. Kummer's formula therefore asks for two indices $j\ge 1$ with $\{N(t)/p^j\}\ge1/2$. Index one fails, since $N(t)$ is zero or one modulo $p$.

## Prime-size bands

Write $u=\log p/\log X$. For now keep $u$ in compact bands inside $(0,1)$, away from the boundary values below. Define
$$
 d=\min(6,\lfloor1/(1-u)\rfloor),\quad k_0=\lfloor6/u\rfloor,\quad z=k_0-d .
$$
For a root $r$, write $F(r+y)=\sum_{h=0}^6 c_h y^h$. Every $c_h$ with $1\le h\le6$ is nonzero at each of the twelve roots. The computation checks this directly. On $p\mid t-r$ put $y=t-r=pc$. For $2\le j\le6$ decompose $N(t)/p^j$ into
$$
 \frac{\sum_{h\ge j} c_h y^h/p^j}{M}+
 \frac{\sum_{h<j} c_h y^h}{Mp^j}.
$$
The first summand is constant modulo one throughout the root progression, with numerator modulo $M$ equal to
$$
 T_{r,j}(p)= p^{-j}\sum_{h\ge j}c_h(w-r)^h \pmod M .
$$
When $2\le j\le d$, the second summand is $O(X^{j-1}/p^j)=o(1)$, with sign that of $c_{j-1}$ for large $X$. Taking $0\le T<M$, the carry indicator is thus one if $2T>M$, if $2T=M$ and $c_{j-1}>0$, or if $T=0$ and $c_{j-1}<0$.

The remaining $z$ positions $d<j\le k_0$ are jointly equidistributed in their unit cube along each root progression, uniformly on trimmed bands. To see this take a fixed nonzero integral Fourier vector with largest active index $J$. On $t=r+p(c_0+K v)$ the length in $v$ is $Z\asymp_K X/p$. If $J>6$, the phase after dropping constant fractions has degree six in $v$. Its leading coefficient has reduced denominator $p^{J-6}$ for all sufficiently large $p$. The coefficient from $J$ has a unit numerator at $p$, and every other contribution of degree six has strictly smaller $p$-denominator. Factors of $M$ disappear from this leading coefficient because $M\mid K$. Now $p^{J-6}/Z^6\ll_K p^J/X^6$ tends to zero by a power. If $J\le6$, remove the displayed constant fraction for each active index. The resulting phase has degree $J-1$, with leading coefficient of exact denominator $p$ because $c_{J-1}\ne0$. In this case $p/Z^{J-1}\ll_K p^J/X^{J-1}$ tends to zero by a power, since $J>d$. In both cases $p$ and $Z$ grow by powers of $X$. Weyl's polynomial inequality gives a power saving in the normalized sum. In the linear case the geometric sum is $O(p)$. Finite Fourier approximation yields the asserted uniform box counts, including the half-interval carry indicators. Independence is used only among positions at a single prime and root. [Weyl's inequality, Theorem 7.1](https://www.math.purdue.edu/~twooley/publ/2014icm.pdf)

For $d=1,\ldots,6$ let $A_d,B_d$ count pairs consisting of a root and a unit class of $p\bmod M$ with exactly zero or exactly one carry in positions $2,\ldots,d$. The exact counts are

| $d$ | $A_d$ | $B_d$ |
| ---: | ---: | ---: |
| 1 | 276480 | 0 |
| 2 | 99840 | 176640 |
| 3 | 49920 | 138240 |
| 4 | 18432 | 86528 |
| 5 | 9152 | 52032 |
| 6 | 4416 | 30368 |

There are $23040$ unit classes. The two ways to fall short of two carries in the monitored positions have weights $(1+z)2^{-z}$ and $2^{-z}$, respectively. Each root progression has relative mass $1/p+O_K(1/X)$. Mertens' theorem for primes in a fixed reduced class on $X^a<p<X^b$ gives mass $\log(b/a)/23040+o(1)$. Summing the rootwise failure probabilities bounds the total failure fraction. Thus an interval $(a,b)$ on which $d,k_0$ are constant contributes at most
$$
 \frac{(1+z)A_d+B_d}{23040\,2^z}\log(b/a).
$$
At fixed lower cutoff $\gamma>0$ there are finitely many boundaries. Deleted strips have arbitrarily small total reciprocal mass as their widths tend to zero. The endpoints near $u=1$ and primes up to $2X+11$ are handled by the same strip estimate and $O_K(\pi(2X+11)/X)=o(1)$.

## Small primes and the numerical bound

For $p\le P$ the probability of a deficiency tends to zero. Indeed the row polynomials and the derivative of the endpoint polynomial have only finitely many zeros in $\mathbf Z_p$. Away from arbitrarily small neighborhoods of those zeros, finitely many residue balls suffice on which the demand is bounded and the nonconstant polynomial maps the higher digits uniformly after a fixed shift. Explicitly, on a sufficiently fine ball the increment divided by its linear coefficient times the ball radius has a unit linear coefficient and all higher coefficients in $p\mathbf Z_p$. Its difference quotient is a unit, so each finite residue level is permuted. Arbitrarily many upper-half digits occur almost surely. This proof applies to $k$ on the fixed subprogression even at $p\mid K$, by expanding the endpoint as a polynomial in its integral parameter. It applies equally to $N(t)-2$ as supply endpoint.

For $P<p\le X^\gamma$ discard the square-divisor set already bounded. In bands $X^{1/(2v)}<p\le X^{1/v}$, with $v=2^j/\gamma$, use $h=\lfloor v/2\rfloor$ digits above the first. Conditional on $t\equiv r\bmod p$ the simple root, $p\nmid K M F'(r)$, gives uniform lifts through $p^{h+1}$. The modulus is $\le X^{3/4}$ for $\gamma<1/4$. Counting residue classes gives a relative cost $O_K((h+1)(2/3)^{h-1}/p)$ for fewer than two digits strictly above the base-$p$ midpoint. Each such digit forces a distinct carry. Here the upper-half digit probability is $(p-1)/(2p)\ge1/3$. Each band has bounded reciprocal-prime mass uniformly (including the last partial band), so the sum tends to zero with $\gamma$. First let $X$ tend to infinity at fixed $P,\gamma$, then let $\gamma$ tend to zero and $P$ tend to infinity.

On $0<u<1/4$, $d=1$ and the contribution of each root is bounded by
$$\sum_{k\ge24} k\,2^{1-k}\log(1+1/k)<2^{-22}.$$
On $1/4<u<1$ break at $6/k$ for $6\le k\le24$ and $(j-1)/j$ for $2\le j\le6$. The rational certificate bounds the sum, including the tail, strictly below $0.49012$ (its upper bound is approximately $0.490118055325$). It uses the positive series for $\log x=2\operatorname{atanh}((x-1)/(x+1))$ with a geometric upper bound for the remainder. It also independently checks every class and root against direct integer remainders at a large representative. This proves the parameter-density bound for $H^2\mid B(N)$. The same argument works in any fixed interval $[aX,bX]$ with $0<a<b$, and summing dyadic intervals gives the lower natural density assertion.

## Moving the endpoint back two places

For any $m,b\ge0$ put $H=(m+1)(m+2)$ and $U=(2m+1)(2m+3)$. The binomial recurrence gives
$$ H B(m+2)=4U B(m),\qquad H(16m+12)=3+U(4m+7). $$
If $H^b\mid B(m+2)$ and $e=b+1$, then $H^e\mid 4U B(m)$. Multiplying the second identity raised to $e$ by $4B(m)$ shows that $H^e\mid 4\cdot3^e B(m)$, by expanding modulo $U$. Lean checks this implication for every $m,b$. Taking $m=N-2,b=2$ supplies the full cube away from 2 and 3. At these two fixed primes the small-prime argument above gives the full cube outside a relative-density-zero set. Finally each affine pullback in the theorem has lower density at least one minus the same strict bound on failure. The complement union bound gives the two-map assertion. As a concrete instance $t=76966$ gives $N=2062210306839181696440595$, with both full divisibilities checked by Lean's kernel.
