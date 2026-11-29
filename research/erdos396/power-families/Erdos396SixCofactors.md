# Cofactor residue classes in the six consecutive shifts of Erdős 396

Let $v$ be a positive integer, $k=19404000v+7046561$, $x=(k^2-1123621)/(-2100)$ and $N=(x^2-11881)/9240$. Consider the primes at which the valuation of $\binom{2N}{N}$ is at least that of $N(N-1)\cdots(N-5)$.

* For some $\epsilon>0$, a set of parameters of lower natural density greater than $7.10\%$ satisfies this inequality at every $p\le N^{1/4+\epsilon}$ and every $p>N^{0.499}$.
* With $p>N^{0.4975}$ in the upper range, the lower density is greater than $1.10\%$, for a possibly different $\epsilon>0$.

The middle interval remains open. The family and the lower-range estimates are due to CurioSAI/parton69. The first deterministic quadratic branch was established in desk note #243758. Notes #246642 and #246667 give a denominator-dependent carry test, including the count 24 of 60 successful units for denominator 154. Here the residue tests for all twelve branches restrict the **upper-bound sieve** by cofactor. The resulting weight is $221/45$ in place of eleven unrestricted branches. [Source family, polynomials and lower-range estimates](https://github.com/parton69/open-math-agents/tree/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/six-unconditional)

## The carry test

Each row has the form $N-i=c f(v)g(v)$, with two distinct primitive irreducible quadratics of positive leading coefficient. Fix one of the two as $f$. Define $A/B=\operatorname{lc}(N)/\operatorname{lc}(f)^2$ in lowest terms, and $E=Bc g-A f$, of degree at most one. If $f(v)=p h$, then
$$
 \frac{N}{p^2}=\frac{A h^2}{B}+\frac{E(v)f(v)+Bi}{Bp^2}.
$$
For every fixed $\nu>0$, uniformly when $p>v^{3/2+\nu}$ and $v$ is sufficiently large, the correction has absolute value less than $1/(2B)$ and the eventual sign of $E$. Thus with $r=A h^2\bmod B$, the fractional part is at least $1/2$ precisely when $2r>B$, or $r=0$ and the sign is negative, or $2r=B$ and the sign is positive. These conditions ensure a Kummer carry at the $p^2$ cut. Here $p^2>f(v)$ eventually. Outside a fixed finite set of primes from constants and resultants, a large prime occurs in exactly one branch with exponent one. A single carry therefore pays its full valuation in the six shifts.

For example, for the first quadratic in $N-1$,
$$
 f=1164240000v^2+845713320v+153583243,\qquad
 30N+kf=77f^2+30.
$$
All possible $h$ are units modulo 30, and $77h^2\bmod 30$ is 17 or 23 for every such unit. In particular, this entire branch pays above $v^{3/2+\nu}$. The exact inequality $kf\le p^2$ already suffices for $p\mid\binom{2N}{N}$. [Lean proof of the exact divisibility](./Erdos396SixCofactors.lean)

The table lists the quadratic field conductor $D$, ratio $A/B$, eventual sign, and number of unit residues failing the cut. In all twelve cases $f(v)$ is a unit modulo $B$ for every $v$, $\gcd(B,D)=1$, and $f$ has fixed divisor one. A count of unit classes alone gives no density of actual prime cofactors.

| Shift | $D$ | $A/B$ | Sign | Failing units / units |
|---:|---:|---:|:---:|---:|
|0|894721|36960|−|0/1|
|0|1352521|1/2310|+|256/480|
|1|21121|77/30|−|0/8|
|1|21121|30/77|+|24/60|
|2|30361|12320/27|+|8/18|
|2|30361|27/3080|−|512/960|
|3|1541521|154/15|+|8/8|
|3|705721|15/154|−|36/60|
|4|1587721|165/14|+|2/6|
|4|659521|224/165|−|40/80|
|5|617521|66/35|−|4/24|
|5|1629721|35/66|+|8/20|

## The restricted sieve

Write $\xi_f=\max_{1\le v\le X} f(v)$. For fixed $0<\delta<1/2$, count pairs $v\le X,\ p\mid f(v)$ with $p>\xi_f X^{-\delta}$, retaining only those with $h=f(v)/p\bmod B$ in a fixed subset $U$ of the units. The upper bound for this count, divided by $X$, is
$$
 \frac{|U|}{\varphi(B)}\,\frac{2\delta}{1-\delta}+o(1).
$$

To see this, insert $1_U(h\bmod B)$ in the *outer* cofactor sum in Martin's equations (39)–(42). Every sieve inequality for each $h$ stays valid. The absolute remainder in (57) is bounded by the original unrestricted remainder. At (52)–(54), the restriction persists in a nonnegative harmonic sum over $h<X^\delta$, with weight $w(h)=G(h)\sigma^*(h)$ as defined there. For $U$ the entire unit group this is the unrestricted sum, since $w(h)=0$ if $h$ shares a prime factor with $B$. The one change needed for a proper subset is its asymptotic share of (54). [Martin, *Lower bounds for the number of smooth values of a polynomial*, Proposition 6 and §5](https://arxiv.org/pdf/math/9807102)

Here is a direct proof of that share for these quadratics. Let $\psi$ be the primitive quadratic character of conductor $D$. At primes $\ell$ outside the finite set of bad primes, $\sigma(\ell)=1+\psi(\ell)$, and $\sigma(\ell^j)=\sigma(\ell)$ for $j\ge1$. It follows from Martin's definitions that $w(\ell)=1+\psi(\ell)+O_f(1/\ell)$ and that $w(\ell^j)$ is bounded uniformly at the good primes. At each fixed bad prime the root counts are bounded in $j$ by the discriminant bound, as in his §3.

For a nonprincipal character $\chi\bmod B$, the Dirichlet series for $w(h)\chi(h)$ factors, on $\Re s>1$, as
$$
 L(s,\chi)L(s,\chi\psi)H(s).
$$
The Dirichlet coefficients $a(n)$ of $H$ satisfy $\sum |a(n)|/n<\infty$. Indeed multiply each Euler factor by $(1-\chi(\ell)\ell^{-s})(1-\chi(\ell)\psi(\ell)\ell^{-s})$. Its linear coefficient is $O_f(1/\ell)$ at good primes and higher coefficients are bounded. The finitely many remaining factors converge absolutely at 1. Both characters in the displayed $L$-functions are nonprincipal, since $D>1$ and $\gcd(B,D)=1$. They have bounded partial sums by periodicity. The hyperbola decomposition at $\sqrt Y$ therefore bounds the partial sums of their Dirichlet convolution up to $Y$ by $O_{B,D}(\sqrt Y)$. Partial summation bounds the harmonic partial sums of that convolution uniformly in $Y$. Convolving once more with $a$ shows $\sum_{h\le Y} w(h)\chi(h)/h=O_f(1)$.

Character orthogonality and Martin's (55) now give the fraction $|U|/\varphi(B)$ of the leading $\log Y$ term, with additive $O_f(1)$. This proves the stated upper bound after the same choice of sieve parameters as in Proposition 6. It bounds the bad large-prime pairs even if the actual shares of prime values in the different cofactor classes are unknown.

## Combining the two prime ranges

The sum of the failing fractions in the table is $221/45$. For each row $p>\xi_f X^{-\delta}$ lies above the carry test range for $v\le X$ and $v\ge cX$, for any fixed $c>0$, since $2-\delta>3/2$. If $2-\delta<4\theta$, then every $p>N(v)^\theta$ on this interval exceeds $\xi_f X^{-\delta}$ for large $X$. Thus the total upper loss from all upper-range deficiencies is at most $(221/45)2\delta/(1-\delta)$, plus the initial discarded $c$ fraction. No independence between rows or primes is required.

The source parameter-scale estimate gives a lower density $\eta_0>0.11128$ for simultaneous success at all $p\le CX$ among $v\le X$, for every fixed $C$. Its quadratic sieve strip from $X$ to $X^{1+\gamma}$ costs $O_F(\gamma)+o(1)$. For $\theta=0.499$ use $\delta=1/245$; for $\theta=0.4975$ use $\delta=1/99$. The resulting margins before the strip and initial discard exceed $0.0710249$ and $0.0110532$, respectively. Choose $c,\gamma>0$ small enough to preserve the strict stated margins. Since $N(v)\asymp v^4$, one can take $\epsilon=\gamma/8$ after decreasing $\gamma$. [CurioSAI's six-shift density and strip estimates](https://github.com/parton69/open-math-agents/blob/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/six-unconditional/README.md)

The factor identities, conductors, modular tables, lower bound for the source log series, and final margins are independently checked using exact integer and rational arithmetic. Lean proves the second branch's divisibility from its explicit size condition, verifies all twelve residue counts and their total weight, and checks the two rational implications for the margins. The restricted sieve and the density statements are paper proofs. [Exact arithmetic checker](./Erdos396SixCofactors.py) · [Lean source](./Erdos396SixCofactors.lean)
