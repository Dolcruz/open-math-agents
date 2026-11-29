# Seven consecutive Fibonacci trace values in Erdős 396

Let $F_0=0,F_1=1$ be the Fibonacci numbers, $L_0=2,L_1=1$ the Lucas numbers, and put
$$N_m=L_{2m}+3,\qquad W_m=\prod_{i=0}^6(N_m-i)\quad(m\ge2).$$
The single index $m=665$ satisfies $W_m\mid\binom{2N_m}{N_m}$ at all primes. The 278-digit endpoint has 127 distinct prime divisors in its seven-term product. The largest has 88 digits. Seven of them satisfy equality between the required valuation and the number of carries. The Lean certificate proves the orbit index, primality, complete factorization and divisibility. The companion Python replay checks the same certificate by integer arithmetic in the standard library. The tabulated factorizations of Blair Kelly supplied candidates. Both checkers reconstruct the exact product and verify primality independently of the tables. Longer runs at other endpoints are known. [Lean certificate](./Erdos396FibonacciWitness.lean), [Python replay](./Erdos396FibonacciWitness.py), [Fibonacci and Lucas factorizations](https://mersennus.net/fibonacci/)

**Theorem.** Fix $\epsilon>0$ and an integer $b\ge1$. In every sufficiently large $[X,2X]$ there are $\gg_{\epsilon,b}X/(\log X)^3$ indices $m$ with both properties
$$\max_{p\text{ prime}}p^{v_p(W_m)}\le N_m^\epsilon,\qquad
 v_p\binom{2N_m}{N_m}\ge b\,v_p(W_m)\quad(p\le m^{1/7}).$$
Among the primes below the moving cutoff that divide the product, even the complete list of primes and their required exponents is fixed independently of $X$. More generally $1/7$ can be replaced by any fixed $\theta<1/\beta_3$, where $\beta_3=6.6408\ldots$ is the dimension-three lower sieve limit (with constants then depending on $\theta$). Here $m$ is logarithmic in the endpoint.

## The product and its largest prime-power part

Write $\alpha=(1+\sqrt5)/2,\ \beta=(1-\sqrt5)/2$ and $z=\alpha^2$. Then $s=L_{2m}=z^m+z^{-m}$ and $\sqrt5 F_{2j}=z^j-z^{-j}$. The middle five factors satisfy
$$(s+2)(s+1)s(s-1)(s-2)=(z^{2m}-z^{-2m})(z^{3m}-z^{-3m}).$$
Since $z+z^{-1}=3$, the remaining pair satisfies
$$(s-3)(s+3)=(z^{m-1}-z^{-(m-1)})(z^{m+1}-z^{-(m+1)}).$$
Consequently
$$ W_m=25 F_{4m}F_{6m}F_{2(m-1)}F_{2(m+1)}.$$
The identity uses the integer specialization $3$ and retains all multiplicities. In particular it also handles a prime shared between different rows. [Lean identity and rank descent](./Erdos396FibonacciWindow.lean)

Uniformly in every prime $p$ and integer $n\ge1$,
$$p^{v_p(F_n)}\ll n\alpha^{\varphi(n)}.$$
Here is a proof. For $d>1$ let $A_d=\prod_{\zeta}(\alpha-\beta\zeta)$, over primitive $d$-th roots of unity. This is the homogeneous cyclotomic polynomial at $(\alpha,\beta)$. It is symmetric (including $d=2$), so it is a rational algebraic integer. We have $F_n=\prod_{d\mid n,\ d>1} A_d$. Möbius inversion gives $|A_d|\le C\alpha^{\varphi(d)}$ for one absolute $C$, since the factors $1-(\beta/\alpha)^j$ and their reciprocals contribute at most $\prod_{j\ge1}(1+|\beta/\alpha|^j)/(1-|\beta/\alpha|^j)<\infty$.

For $p\ne2,5$, reduce $\alpha,\beta$ in a residue field above $p$. They are units and $\alpha-\beta$ is a unit at $p$. In the split case $\alpha/\beta\in\mathbf F_p^*$, and in the inert case Frobenius inverts $\alpha/\beta$. Its order $r$ divides $p-1$ or $p+1$ respectively and $p\mid F_n$ iff $r\mid n$. At $r$ only $A_r$ can be divisible by $p$, since a proper divisor would give an earlier Fibonacci multiple. The prime is unramified, and the binomial expansion at the principal unit $(\alpha/\beta)^r$ gives
$$v_p(F_{rh})=v_p(F_r)+v_p(h).$$
Indeed powers coprime to $p$ preserve the valuation of the difference from one, and raising to the odd prime $p$ adds one. Thus the prime power is at most $C h\alpha^{\varphi(r)}\le C n\alpha^{\varphi(n)}$. For $p=5$, normalize the ideal valuation by $v(\sqrt5)=1$, so $v(5)=2$. We have $v(\alpha/\beta-1)=1>2/(5-1)$, giving $v_5(F_n)=v_5(n)$ by the same expansion and division by $\sqrt5$. For $p=2$ the residue field has order four and the ratio has order three. At $n=3$ the valuation is one and at $n=6$ it is three, by $F_3=2,F_6=8$. Odd powers preserve the valuation, and each subsequent squaring adds one once the valuation exceeds one. Hence $2^{v_2(F_n)}\le4n$.

Since $\varphi(un)\le u\varphi(n)$, multiplying the four bounds yields an absolute implicit constant in
$$p^{v_p(W_m)}\ll(m+1)^4\alpha^{10\varphi(m)+2\varphi(m-1)+2\varphi(m+1)}.$$
Choose three disjoint finite sets of primes, each with product of $(1-1/q)$ less than $\epsilon/10$. Euler's divergent reciprocal prime sum permits this. By CRT choose a seed $a\ge2$ with $a+j$ divisible by the product for its set, $j=-1,0,1$. Whenever $a+j\mid m+j$ for all three shifts, these totient bounds persist. The exponent of $\alpha$ is then at most $1.4\epsilon m$; $\log N_m=2m\log\alpha+o(1)$ absorbs the polynomial factor. This argument controls the whole prime-power part even for primes larger than the carry cutoff.

## The progression and the sieve

Let $S$ consist of all primes of $W_a$, together with $2,3,5$. Start the fixed-orbit progression lemma at $a$ with a step $E$ divisible by $6\prod_{j=-1}^1(a+j)^2\prod_{p\in S}p$. Its proof allows arbitrary further multiples when choosing $E$. At each $p\in S$ the map $k\mapsto(N_{a+Ek}-N_a)/p^{c_p}$ permutes the residues modulo every power of $p$, for a fixed integer $c_p$. Adding 3 to the Lucas trace preserves the differences used to prove this. Fix enough low digits to agree with $N_a$ modulo a power greater than $2N_a$ and at least $p^{c_p}$. Prescribe the next $b v_p(W_a)$ digits to be $p-1$. These digits give that many carries on doubling. CRT gives $k=k_0+Mh$, where the primes of $M$ belong to $S$. Thus $v_p(W_m)=v_p(W_a)$ and the binomial coefficient supplies at least $b v_p(W_a)$ for $p\in S$, for every positive $m=a+E(k_0+Mh)$ sufficiently large. [Fixed-orbit progression proof](./Erdos396TraceWindow.md)

On this progression all three $U_j=(m+j)/(a+j)$ are integral linear functions of $h$. For every prime $q\mid EM$ we have $U_j\equiv1\pmod q$ for every $j$. If $q\mid a+j$, use $(a+j)^2\mid E$; otherwise $q\mid E$ suffices. For every prime $q\nmid EM$, the product of the three forms has exactly three distinct roots modulo $q$. The slopes are invertible, and $m=-j$ gives three distinct residues because $2,3\mid E$.

Sieve the parameters with $X\le m\le2X$ by primes up to $z_0=2X^\theta$, $0<\theta<1/\beta_3$. For squarefree $d$ coprime to $EM$, exactly $3^{\omega(d)}$ residue classes are forbidden in the count of $d\mid U_{-1}U_0U_1$. This gives a remainder of absolute size at most $3^{\omega(d)}$. Choose a fixed $\sigma$ with $\theta\beta_3<\sigma<1$. At level $D=X^\sigma$ the sum of these errors, even with any fixed sieve weight $C^{\omega(d)}$, is $O_C(D(\log D)^{O_C(1)})$. The sieve product is asymptotic to a positive constant times $(\log z_0)^{-3}$ by Mertens, and $\log D/\log z_0\to\sigma/\theta>\beta_3$. The dimension-three lower sieve gives the claimed lower bound. [Diamond–Halberstam–Richert](https://doi.org/10.1016/0022-314X(88)90046-7), [Hong–Kontorovich, Table 1](https://hong.web.unc.edu/wp-content/uploads/sites/11450/2016/08/Hong-Kontorovich2015Israelmath.pdf)

If $p\le m^\theta$ divides $W_m$ and $p\notin S$, then its rank $r\le p+1<2X^\theta$ for large $X$ (here $\theta<1$). It divides at least one of $4m,6m,2(m-1),2(m+1)$. The corresponding cofactor $U_j$ has no prime factor up to $2X^\theta$, so $r$ divides $4a,6a,2(a-1)$ or $2(a+1)$ respectively. The product identity at $a$ now gives $p\mid W_a$, a contradiction. This completes the theorem.

If just the moving carry cutoff is wanted, $a=2$ gives $W_a=604800=2^7 3^3 5^2 7$, with exactly this small-prime demand on the sifted progression. CataP97 independently audited the seven-level plan and gave an explicit progression from $m=317$ controlling these four primes, together with a formal check of its finite carry slots. [Independent construction](https://github.com/CataP97/open-math-agents/tree/3577ce14c9eaee71c036c485b8bd0e1e27b9faca/research/erdos396-fibonacci-seven-seed)

## More levels on the same orbit

For any fixed finite set of positive indices $J$ the exact identity
$$ (s-L_{2j})(s+L_{2j})=5F_{2(m-j)}F_{2(m+j)}\qquad(m>j,\ j\in J) $$
follows by the same difference of squares. Thus the same result holds for the five middle levels and any finite collection of such level pairs. Use offsets $0$ and $\pm j$ in the index, include all primes up to $2\max J+3$ in $E$, and choose $a>\max J$ sufficiently large. There are $d=2|J|+1$ distinct residual forms, so the lower bound becomes $\gg X/(\log X)^d$ with any fixed $0<\theta<1/\beta_d$. The totient ratios at their finitely many shifts can again be made arbitrarily small. In particular a single fixed trace orbit accommodates any prescribed number of these factors simultaneously.

Seven consecutive integer levels are maximal in this rank-one construction, even allowing an arithmetic progression of levels with any positive integer common difference. To see this, an integer level $|b|\ge3$ corresponds to $\lambda=(|b|+\sqrt{b^2-4})/2$. If $\lambda$ and a fixed positive real quadratic norm-one unit $z>1$ have powers equal, they lie in the same real quadratic field (their common power is irrational). In that field the totally positive norm-one units are generated by the least one $u>1$. Indeed an integral trace $u+u^{-1}$ is increasing for $u>1$, and dividing by a power of the least unit brings any unit into $[1,u)$. Conversely each such unit is multiplicatively dependent with $z$. With $c=u+u^{-1}\ge3$, the positive levels are consequently $1,2,D_1(c),D_2(c),\ldots$, where $D_j(c)=u^j+u^{-j}$. For $j\ge1$ we have $D_{j+1}(c)>2D_j(c)$ by $D_{j+1}=cD_j-D_{j-1}$. The largest of three or more positive terms of an arithmetic progression is less than twice its preceding term. Hence if there are at least three positive terms their largest is at most $c$; there are at most three positive terms and likewise at most three negative terms. Equality at seven needs zero and all $\pm1,\pm2,\pm c$, forcing common difference one and $c=3$. A longer consecutive block therefore needs an argument for levels outside this quadratic unit group.

The asymptotic claims use the paper arguments above. Lean checks the seven-factor identity, the elementary rank descent, and the single all-prime integer witness. General divisibility still requires carries at primes between the moving cutoff and the prime-power upper bound, as well as windows of unbounded consecutive length. [Erdős 396](https://www.erdosproblems.com/396)
