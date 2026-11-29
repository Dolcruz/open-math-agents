# Five consecutive shifts of Dickson polynomials in Erdős 396

Write $D_m(z+z^{-1})=z^m+z^{-m}$ and $N=D_m(t)+2$ for $m\ge1,\ t\ge3$. These are the monic Dickson polynomials of the first kind with parameter one, with $D_0=2$. All five rows $N,\ldots,N-4$ factor through traces of roots of unity. This gives arbitrarily small power bounds on the **entire prime-power part** of their product at every prime. A sixth consecutive row cannot share the factorization. In fact $D_m-3$ is irreducible over $\mathbb Q$ for every $m$.

Even with $t=3$ fixed, every prescribed finite set of primes can supply every valuation for an arbitrarily long consecutive window, with any fixed surplus, on an arithmetic progression of indices. A subsequence also makes every prime-power part of the first five factors $N^{o(1)}$. The assertion about carries still has a finite prime set as input.

An actual six-row witness in the same family occurs at $m=3,\ t=53971,\ N=157210444055700$. The product $N(N-1)\cdots(N-5)$ divides $\binom{2N}{N}$. Its 24 prime powers are checked by Kummer's formula. Longer runs are already known in the original problem. [Lean certificate](./Erdos396TraceWitness.lean)

## The five factorizations and the prime-power bound

Let $\Psi_d$ be the minimal polynomial of $2\cos(2\pi/d)$, with $\Psi_1=X-2,\ \Psi_2=X+2$. Its degree is $\varphi(d)/2$ for $d>2$, since inversion pairs the primitive $d$-th roots, with each pair giving one trace. For levels $b=-2,-1,0,1,2$ take respectively $q=2,3,4,6,1$, the order of a root of unity with trace $b$. The monic irreducible factors of $D_m-b$ are exactly the $\Psi_d$ with $d/\gcd(d,m)=q$. The multiplicity is two when $q\le2$ and $d>2$, and one otherwise. Indeed the substitution $X=z+z^{-1}$ turns the equation into $z^{2m}-bz^m+1=0$. The latter has double roots precisely at $b=\pm2$, and the substitution is ramified to order two precisely at $z=\pm1$. [Real cyclotomic polynomials and their degrees](https://cs.uwaterloo.ca/journals/JIS/VOL21/Laohakosol/lao8.pdf)

Take $m$ squarefree and divisible by 6, and let $k$ be its number of prime divisors. Across all five rows the sum of factor multiplicities is $\mu=17\cdot2^{k-2}-2$. For each $q$ there are $2^{k-\omega(\gcd(q,m))}$ admissible $d$, since $d=qg$ with $g\mid m$ and $\gcd(q,m/g)=1$. Double the two endpoint counts and subtract two for $d=1,2$. The maximum of multiplicity times degree is exactly $3\varphi(m)$, attained at $d=6m$. The endpoint factors have weighted degree at most $\varphi(2m)=2\varphi(m)$. The remaining factors have degree at most $3\varphi(m)$, by checking $\varphi(qm)/2$ for $q=3,4,6$.

For $W=\prod_{i=0}^4(N-i)$, uniformly in $p,t$,
$$p^{v_p(W)}\ll_m t^{3\varphi(m)}.$$
Distinct monic factors have $\gcd(f(t),g(t))$ dividing their fixed nonzero resultant. Select a factor with maximum $v_p(f(t))$. All the other contributions are bounded by a constant independent of $p,t$ by those resultants and the multiplicities. The selected contribution is at most $|f(t)|^{e_f}$. This includes ramified primes and primes shared by rows.

For every $\epsilon>0$ one fixed $m$ consequently gives $p^{v_p(W)}\le N^\epsilon$ for **every** prime and all sufficiently large $t$. Use primorials, for which $\varphi(m)/m\to0$, and $N\sim t^m$. On lower parameter density at least $1-2\mu/m$, every prime $p\le t\sqrt{\log(t+2)}$ also supplies its whole demand in the central binomial coefficient by the parameter-scale theorem. This density tends to one along primorials. At $m=30030$ it is at least $983/1001$ and $p^{v_p(W)}\ll_m N^{576/1001}$. At $m=223092870$ the upper exponent is $331776/676039<1/2$. The intermediate prime sizes still need a carry argument. [Parameter-scale theorem](./Erdos396ParameterScale.md)

## How the prime-power demand changes with the degree

Write $N_m=D_m(t)+2$ with $t\ge3$. Suppose $p\ge5$ divides $N_m-i$, $0\le i\le4$, and $\gcd(r,6)=1$ with $r\ge1$. Then the same row remains divisible and its exact exponent is
$$v_p(N_{mr}-i)=v_p(N_m-i)+
  \begin{cases}2v_p(r)&i=0,4,\\v_p(r)&i=1,2,3.\end{cases}$$
Thus adjoining a new index prime other than $2,3$ preserves the five-row demand at every old prime $p\ge5$ other than that index prime. The carry supply at the new endpoint is a further condition.

Choose $z$ with $z+z^{-1}=t$ in the real quadratic field of discriminant square class $t^2-4$. Put $w=z^m,\ s=w+w^{-1}$. The full integer product $W_m$ satisfies
$$w^5(s+2)(s+1)s(s-1)(s-2)=(w^4-1)(w^6-1).$$
In particular $W_m=D_{5m}(t)-D_m(t)$. The factored identity is kernel-checked over every commutative ring for inverse elements. At a prime ideal above $p$, reduction of $w$ has order $q=2,3,4,6,1$ for the five levels $s=-2,-1,0,1,2$ respectively. This follows from the elementary quadratic equations for $w$; their orders stay distinct for $p\ge5$. Raising to $r$ preserves the trace at each level since each unit class modulo $q$ is $1$ or $-1$. A factor $w^a-1$ with $a=4,6$ of positive ideal valuation gains exactly $v_{\mathfrak p}(p)v_p(r)$ on replacing $w$ by $w^r$. Indeed a power coprime to $p$ preserves the valuation of a principal unit minus one. For raising to $p$, the linear term in the binomial expansion has uniquely smallest valuation because the ramification index is at most two and $p\ge5$. A factor of valuation zero still has valuation zero, since the order of the residue divides 4 or 6 and $\gcd(r,6)=1$. Both factors contribute at $s=\pm2$ and only one at each other level. Divide by the ramification index; all five rows are distinct modulo $p$. This proves the formula.

## One fixed orbit for arbitrary consecutive lengths and finite prime sets

Fix any integer $t\ge3$ once and for all. For **every** length $L\ge1$, finite prime set $S$, and integer surplus $B\ge0$, some arithmetic progression of indices $m$ gives
$$v_p\binom{2N_m}{N_m}\ \ge\ B+\sum_{i=0}^{L-1}v_p(N_m-i)\qquad(p\in S).$$
Inside that progression one can take $m\to\infty$ so that simultaneously
$$\max_p p^{v_p(W_m)}=N_m^{o(1)},\qquad W_m=\prod_{i=0}^4(N_m-i).$$
In particular one can take $t=3$, let $S$ exhaust the primes and let $B,L$ grow along a diagonal sequence. There is no uniform upper bound here on the largest untested prime demand for all $L$ rows.

**An exponent progression that controls each finite prime.** Choose $r_0\ge1$ with $N_{r_0}\ge L+1$. At each $p\in S$ fix a prime ideal above $p$ in $\mathbb Q(z)$ with integer valuation $v$ and ramification index $e=v(p)$. The quadratic unit $z=(t+\sqrt{t^2-4})/2$ is real and greater than one, hence no positive power is one. Choose a common positive $E$ with
$$v(z^E-1)>\max\{v(z^{2r_0}-1),e/(p-1)\}$$
at all the chosen primes. Such an $E$ is a common multiple of orders in finite unit groups modulo sufficiently high prime-ideal powers. Put $r=r_0+Ek$. For $k\ge0,\ j\ge1$ the identity
$$z^{r+Ej}\big(D_{r+Ej}(t)-D_r(t)\big)=(z^{Ej}-1)(z^{2r+Ej}-1)$$
gives the exact equality
$$v_p(N_{r+Ej}-N_r)=c_p+v_p(j),\qquad
c_p=\big(v(z^E-1)+v(z^{2r_0}-1)\big)/e.$$
The second factor has the fixed valuation $v(z^{2r_0}-1)$ since $2r+Ej\equiv2r_0\bmod E$. For the first, raising a unit congruent to one to a power coprime to $p$ preserves the valuation of its difference from one. Raising it to $p$ adds $e$ when the starting valuation exceeds $e/(p-1)$, by the binomial expansion. The quotient defining $c_p$ is an integer by evaluating the equality at $k=0,j=1$. The trace difference identity is also checked in Lean.

It follows that $k\mapsto (N_{r_0+Ek}-N_{r_0})/p^{c_p}$ induces a permutation on every $\mathbb Z/p^a$: it preserves the valuation of differences, hence is well-defined and injective. For each $p\in S$ let $d_p=\sum_{i<L}v_p(N_{r_0}-i)$. Choose $a\ge c_p$ with $p^a>2N_{r_0}$. Prescribe that the low $a$ digits of $N_{r_0+Ek}$ agree with $N_{r_0}$ and that the next $B+d_p$ digits all equal $p-1$. The permutation provides a class of $k$ modulo a power of $p$. The low digits fix every row valuation and the upper block forces at least $B+d_p$ carries on doubling, including when $p=2$. The Chinese remainder theorem gives one ordinary progression for all these choices.

**A prime-power bound uniform in the index.** For fixed $t$ there is a constant independent of $p,m$ with
$$ p^{v_p(W_m)}\ll_t m^2 z^{3\varphi(m)}. $$
For $d>2$, $\Psi_d(t)=z^{-\varphi(d)/2}\Phi_d(z)$, by pairing primitive roots with their inverses. Möbius inversion gives $\Phi_d(z)=z^{\varphi(d)}\prod_{j\mid d}(1-z^{-j})^{\mu(d/j)}$, and $\prod_{j\ge1}(1-z^{-j})^{-1}$ converges. Hence $|\Psi_d(t)|\ll_t z^{\deg\Psi_d}$ uniformly in $d$; degrees $d=1,2$ have fixed factors. For any index $a$, the maximum weighted degree is at most $3\varphi(a)$, using $\varphi(qa)\le q\varphi(a)$, $q\le6$, and $\varphi(2a)\le2\varphi(a)$ at the double factors.

For $p\ge5$ strip off its power from $m$, writing $m=p^v a$ with $p\nmid a$. Reduction of $z$ has order coprime to $p$, so $p\mid W_m$ iff $p\mid W_a$. At $a$ there is at most one factor $\Psi_d(t)$ divisible by $p$: the order of the reduced $z$ is exactly $d$, since $d\mid12a$ and $Z^{12a}-1$ is separable modulo $p$. Apply the preceding section's lifting formula to restore $p^v$. The valuation increases by at most $2v$, and $\varphi(a)\le\varphi(m)$. At $p=2,3$ one has $v_p(W_m)\le2v_p(m)+O_t(1)$. Indeed for the fixed residue order $d$ of $z$, only multiples of $d$ contribute to $v(z^j-1)$. From $z^d$, iteration of the $p$-th power strictly increases the valuation of the difference from one until it exceeds $e/(p-1)$, after which each step adds exactly $e$. Apply this to $j=4m,6m$ in the product identity.

In any fixed arithmetic progression of positive indices, impose divisibility by a product of distinct primes outside its modulus, using CRT. Euler's divergent reciprocal prime sum allows the product of their $(1-1/p)$ to be arbitrarily small. One thus obtains $m\to\infty$ with $\varphi(m)/m\to0$. Since $\log N_m=m\log z+o(1)$, the uniform bound gives the assertion. This argument simultaneously controls every prime power in the first five rows and all prescribed Kummer valuations in the longer window. A missing carry can still occur at a prime that changes with the index.

## Why five is the exact limit

Suppose $F\in\mathbb Q[X]$ has degree $d>0$ and positive leading coefficient $A$, and every root of every $F-i$, $0\le i<L$, is a trace of a root of unity. For $L\ge2$ each monic $(F-i)/A$ lies in $\mathbb Z[X]$, since its roots are algebraic integers. Subtracting two adjacent rows gives $1/A\in\mathbb Z_{>0}$. All roots lie in $[-2,2]$.

Put $P=(F-(L-1)/2)/A,\ R=(L-1)/(2A)$. Both endpoint polynomials $P-R,P+R$ have all $d$ roots in $[-2,2]$ counting multiplicities. Their common derivative interlaces either list of sorted roots. By Rolle's theorem, exactly one simple derivative root lies strictly between consecutive distinct roots of either polynomial, and the remaining derivative zeros come from its repeated roots. A repeated derivative root would thus belong to both endpoint polynomials, which have no common root. A derivative root at either boundary would likewise belong to both. Take the $d+1$ ordered nodes consisting of $-2$, the $d-1$ distinct interior derivative roots, and $2$. Interlacing with both levels gives $(-1)^{d-j}P(x_j)\ge R$ at each node, numbering from zero.

Write $w_j=(\prod_{i\ne j}(x_j-x_i))^{-1}$, of sign $(-1)^{d-j}$. The leading coefficient in Lagrange interpolation gives $1=\sum w_jP(x_j)\ge R\sum|w_j|$. The monic $D_d$ satisfies $|D_d(x)|\le2$ on this interval because $D_d(2\cos u)=2\cos(du)$. Its interpolation formula gives $1\le2\sum|w_j|$. Thus $L-1\le4A\le4$. At $L=5$, $A=1,\ R=2$, and both inequalities are equalities. Then $P(x_j)=D_d(x_j)$ at every node, so **$F=2+D_d$** by interpolation. This bound is attained in every degree. The Lean lemmas check the interpolation bound and equality case at alternating nodes, the cosine bound, and the composition factor. Interlacing and algebraic integrality are paper arguments. [Lean lemmas](./Erdos396TraceWindow.lean)

## What happens to the remaining thirteen rows

For $b\ge3$ let $\lambda=(b+\sqrt{b^2-4})/2$. In $K=\mathbb Q(\lambda)$ take a generator $\eta>1$ of the totally positive norm-one units and write $\lambda=\eta^e$. Existence here is elementary: positive norm-one units greater than one have integral traces $u+u^{-1}$ strictly increasing in $u$, so there is a least such unit and division by its powers brings every such unit into $[1,\eta)$. Put $c=\eta+\eta^{-1}\in\mathbb Z_{\ge3}$. Equivalently $e$ is the greatest $j\ge1$ with $b=D_j(c')$ for some integer $c'\ge3$. Indeed the larger root associated with $c'$ has $j$-th power $\lambda$, and its quadratic field equals $K$ since it contains the nonrational $\lambda$.

Every irreducible rational factor of $D_m-b$ has degree divisible by $m/\gcd(m,e)$, and a factor attains this degree. To prove divisibility let $H$ be any monic irreducible factor, of degree $r$. The reciprocal polynomial $G(Z)=Z^rH(Z+Z^{-1})$ is integral and monic. Its roots lie in reciprocal pairs. One of each pair satisfies $z^m=\lambda$ and has modulus $\lambda^{1/m}>1$; the other satisfies $z^m=\lambda^{-1}$. All are simple since $b>2$. The $r$ outer roots are precisely the roots of $\gcd(G,Z^m-\lambda)$ over $K$. Their product $u$ belongs to $K$, is a unit, and the nonidentity automorphism of $K$ sends it to its inverse by exchanging the two gcd polynomials. Thus $|u|$ is a totally positive norm-one unit with $|u|^m=\lambda^r$, giving $m\mid er$. For attainment put $h=\gcd(m,e)$. Composition gives the monic factor
$$D_{m/h}(X)-D_{e/h}(c)\ \mid\ D_m(X)-b.$$
The lower bound on all irreducible factor degrees makes this displayed factor irreducible. Turnwald gives the general reducibility criterion for translates of Dickson polynomials; the norm argument above gives the common divisor of factor degrees in the positive-trace case. [Turnwald, *Reducibility of translates of Dickson polynomials*](https://doi.org/10.1090/S0002-9939-98-04363-9)

For the 18-row window $N-i$, $0\le i\le17$, the exterior levels are $b=i-2=3,\ldots,15$. Since $D_2(c)=c^2-2$ and $D_3(3)=18$, only $7=D_2(3)$ and $14=D_2(4)$ have $e>1$, both with $e=2$. The other **11 exterior rows are irreducible in every degree**. For even $m$ each exceptional row has exactly two irreducibles of degree $m/2$. For odd $m$ all 13 exterior rows are irreducible. Increasing $m$ never splits the sixth row $D_m-3$. An integer specialization can nevertheless supply all required carries, as the six-row witness illustrates.

For a primorial $m\ge6$ put $Y(t)=t\sqrt{\log(t+2)}$. On lower parameter density at least
$$1-\frac{2(\mu+15)+19}{m}$$
all primes up to $Y(t)$ pay the full **18-row** demand, while **15 distinct larger primes** divide the exterior rows, one in each exterior irreducible factor. Dividing a row establishes a demand at such a prime; its supply in the central binomial coefficient is unknown in general.

Indeed for any fixed monic irreducible exterior factor $f$ of degree $s$, the part of $\sum_{t\le X}\log |f(t)|$ due to primes up to $Y(X)$ is at most $(1+o(1))X\log X$, counting all their powers and omitting any zero evaluations. Outside a finite bad set, simple-root lifting gives $\rho_f(p^a)=\rho_f(p)\le s$ roots. Counting each class by $X/p^a+O(1)$ gives a main term at most $X\sum_{p\le Y(X)}\rho_f(p)\log p/(p-1)\sim X\log X$ by the prime ideal theorem for the field of a root and partial summation. The endpoint errors total $O_f(\pi(Y(X))\log X)=o(X\log X)$ since $p^a\ll_f X^s$. Each fixed bad prime contributes $O_f(X)$: Bézout for $f,f'$ bounds derivative valuation near roots, and Hensel lifting on sufficiently small residue balls then bounds $\rho_f(p^a)$ independently of $a$. For $t\ge X/\log X$, $\log|f(t)|\ge(s-o(1))\log X$. Hence the upper density of parameters with no prime above $Y(t)$ is at most $1/s$. Summing over eleven degree-$m$ and four degree-$m/2$ factors costs $19/m$. Their large primes are distinct by pairwise resultants. The eighteen-row parameter-scale estimate costs $2(\mu+15)/m$. At $m=2310$ the resulting simultaneous lower density is $1993/2310$.

The exact checker independently factors the polynomials at selected finite degrees, checks the multiplicities, and evaluates the integer witness by the factorial valuation formula. The all-degree and density statements use the proofs above. [Exact arithmetic checks](./Erdos396TraceWindow.py)
