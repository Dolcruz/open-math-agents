# The first central binomial coefficient that absorbs a consecutive product

Let $B(x)=\binom{2x}{x}$, $W=W_L(n)=\prod_{0\le i<L}(n-i)$, $n\ge L\ge1$. Define the integer
\[
 D_L(n)=\min\{d\ge0:W_L(n)\mid B(n+d)\}.
\]
It exists since any $m\ge n$ with $m\equiv-1\bmod W$ has all the required carries. Erdős 396 asks whether $D_L(n)=0$ for some $n$ for every $L$. The factors in $W$ remain at their original, consecutive positions throughout this note.

For $p>2L$ with $p\mid W$, write $a_p=v_p(W)$ and $r_p=\max(0,a_p-v_p B(n))$. Put
\[
 S_L(n)=\max\big(\{1\}\cup\{p^{r_p}:p>2L,\ r_p>0\}\big).
\]
Only primes dividing $W$ enter the maximum. Write $\Omega$ for the number of prime factors with multiplicity.

**Results.**

1. If $r_p>0$ and $p\mid n-i$, the exact first displacement paying this prime is $(p^{r_p}+1)/2-i$. For $\Omega(W)\le R$ one has $1+D_L(n)\asymp_{L,R} S_L(n)$, uniformly in $n$.
2. Without a restriction on $\Omega$, for fixed $L$ one has
\[
 \frac{\log(1+D_L(n))-\log S_L(n)}{\log n}\longrightarrow 0
 \quad\hbox{in natural density}.
\]
In particular, for $1/2\le u\le1$ the conditions $D_L(n)\le n^u$ and $P^+(W_L(n))\le n^u$ differ on a set of natural density zero. For $L=2$ the logarithmic density of these endpoints is $\rho(1/u)^2$.
3. The upper density of starts with $0<D_L(n)\le n^u$ is at most $L2^{2-\lfloor1/u\rfloor}/\lfloor1/u\rfloor$ for $0<u<1/2$. An approximate-witness density above the sharper threshold (2) therefore gives exact witnesses. The general deterministic transfer is Lean-checked.
4. For each fixed $L,b$ there are arbitrarily large $n$ and $H=n^{o(1)}$ such that in **every** integer interval of length $H$ among nonnegative binomial indices, a proportion $1-o(1)$ of $m$ satisfy $W_L(n)^b\mid B(m)$. This is an existence assertion along a sequence of $n$. It also holds along a diagonal with $L,b\to\infty$.
5. For $N=70020105129170771310930252$, the published 18-term endpoint of Salofe, the exact value is $D_{19}(N)=3894973232139432851$. Both attainment and minimality have an independent Lean proof. The density and uniformity results are analytic or elementary written proofs. [Salofe's witness](https://github.com/lefttosolve2/open-math-agents/pull/58665) · [Lean certificate](./Erdos396ForwardEndpoint.lean) · [Exact computation](./Erdos396ForwardEndpoint.py).

## 1. The exact delay at one deficient prime

Kummer's count is $v_pB(x)=\sum_{j\ge1}(\lfloor2x/p^j\rfloor-2\lfloor x/p^j\rfloor)$. For $p>2L$, exactly one row is divisible by $p$ if any is. Write $n=p^a t+i$ where $a=a_p$, $0\le i<L<p/2$. The lowest $a$ cuts have no carries and the remaining supply is $v_pB(t)$.

More generally, split the digits of $p^k t+s$ after position $k$, where $0\le s<p^k$. If $2s<p^k$ the upper cuts coincide with those of $t$. If $2s\ge p^k$, the incoming carry at the split can only increase the upper count: for $j\ge1$ the doubled upper quotient uses $2t+1$ in place of $2t$, while the undoubled upper quotient is the same. This follows immediately from the floor formula.

Let $r=a-v_pB(t)>0$. Until $s=i+d$ reaches $(p^r+1)/2$, doubling $s$ gives at most $r-1$ carries and no carry reaches beyond the bottom $a$ digits. At $s=(p^r+1)/2$ it carries at every $1\le j\le r$, since $2s=p^r+1$ and $s\bmod p^j=(p^j+1)/2$. The upper supply is at least its original value, including when $r=a$. This proves the exact delay. In particular $S_L(n)\le 2D_L(n)+2L+1$. For an odd prime, the least nonnegative integer whose central binomial coefficient is divisible by $p^r$ is $(p^r+1)/2$. The companion Lean file verifies this last statement in the form $2s=p^r+1$.

## 2. A simultaneous phase lemma

Fix the number $k$ of coordinates. Suppose $H\to\infty$, $q_j\to\infty$ and $q_j/H\to0$ for each $j$. Then a positive lower proportion of $0\le d\le H$ satisfy
\[
                 1/2<\{d/q_j\}<1\quad(1\le j\le k).
\]
One may impose a fixed residue class modulo a fixed integer and add bounded shifts to the numerators. The lower proportion and an interior margin can be chosen uniformly in the denominators as these limits are taken, for fixed $k$ and fixed progression. A single denominator sequence can be repeated. No independent phases are asserted.

Here is a proof accounting for near resonances. Write $d=Ml+d_0$, $0\le d_0<M$, after fixing the progression, $v=(M/q_j)_j$ and $T=H/M$. Along a subsequence make $T h\cdot v$ converge in the extended real line for every $h\in\mathbb Z^k$. Let $\Lambda$ consist of the $h$ with finite limit and denote that additive limit by $c(h)$. This is a saturated integer lattice. Its real span meets the nonnegative orthant only at zero. Otherwise its intersection with the rational simplex $\{u\ge0:\sum u_j=1\}$ would contain a rational point, since it is a nonempty rational polytope. Clearing denominators would give a nonzero nonnegative lattice vector in $\Lambda$. Its pairing with $Tv$ diverges since every $T v_j\to\infty$.

Consequently $\Lambda^\perp$ contains a strictly positive real vector. One direct proof takes a point of the simplex closest to the span. The vector from its orthogonal projection to that point pairs positively with every vertex of the simplex, by the minimum-distance inequality. Thus the compact subgroup $K$ of the torus annihilated by $\Lambda$ contains a point in the open box $(1/2,1)^k$: take a sufficiently small **negative** multiple of the positive vector modulo one. A relatively open neighborhood of this point has positive Haar measure on $K$.

Choose $w\in\mathbb R^k$ representing $c$ on the lattice, so $h\cdot w=c(h)$ for $h\in\Lambda$. For $l$ uniform from $0$ through $\lfloor T\rfloor$ the limiting torus law of $lv$ is the average over $0\le t\le1$ of Haar measure on $K+tw$. Indeed for $h\in\Lambda$ its Fourier coefficient is the integral of $\exp(2\pi i t c(h))$. For all other $h$ it vanishes by the geometric-sum bound since $h\cdot v\to0$ and $T|h\cdot v|\to\infty$. Fourier approximation gives convergence against continuous tests. For all sufficiently small positive $t$ the translated open box still contains a positive-mass neighborhood of the point found above, bounded away from the box boundaries. Bounded shifts in the numerators are $o(1)$ in the phases. This proves the result along each such subsequence. If no uniform positive proportion and interior margin were possible, choose a sequence with the proportion in $(1/2+1/s,1-1/s)^k$ below $1/s$, with the denominator and scale limits, and extract the same subsequence to obtain a contradiction. The empty list imposes no constraint.

## 3. Uniformity for a bounded number of prime factors

For fixed $L,R$ there are constants $c,C>0$ such that whenever $\Omega(W_L(n))\le R$ and $H\ge C S_L(n)$, at least $c(H+1)$ displacements $0\le d\le H$ pay the entire window. It suffices to rule out a sequence with $H/S_L(n)\to\infty$ and success fraction tending to zero.

Pass to subsequences so the prime lists and multiplicities have fixed lengths, the bounded primes and their multiplicities are constant, and every remaining prime tends to infinity. At bounded primes impose $n+d\equiv-1\bmod\prod p^{a_p}$, a single fixed progression for $d$ after extraction. The bottom $a_p$ cuts then all carry. For each unbounded prime, group the powers $p^j$, $1\le j\le a_p$, by whether $p^j/H$ tends to zero or to a positive extended limit, extracting a further subsequence. There are at most $R$ powers. Take a fixed small $\theta>0$ such that for every power in the second group $2(\theta H+L)<p^j$ eventually. In the interval $0\le d\le\theta H$, apply Section 2 to all powers in the first group, with numerator $d+i$ for the appropriate row. For a positive proportion of $d$ all their cuts carry.

If all $a_p$ powers are in the tested group, that prime has been paid. Otherwise let $t<a_p$ be the number tested. Since $p^{r_p}\le S_L(n)=o(H)$ when there was a deficit, $t\ge r_p$. In the untested block $2(d+i)<p^{t+1}$, and $n-i$ is divisible by $p^{t+1}$. Thus cuts above position $t$ retain their original values by the digit split of Section 1, whereas each of the lowest $t$ cuts has gained one carry. This pays every prime simultaneously, a contradiction. Together with the lower bound in Section 1 this proves the two-sided order. The constants from compactness are not evaluated.

The bounded-factor hypothesis occurs on actual families of arbitrarily long unit windows. The unconditional lower-bound sieve construction in the linked paper supplies, for any fixed $L$ and $\epsilon>0$, an $R$ and arbitrarily large $n$ in which $\Omega(W)\le R$ and every deficient prime power is $<n^{\epsilon-\gamma}$ for some $\gamma>0$. Thus on these same windows one obtains a positive proportion of successes in a forward interval of length $O_{L,R}(S_L(n))$, including all prime powers and the fixed multiplier in that construction. [Sieved consecutive windows, §§5–6](./Erdos396Schinzel.md).

## 4. A failure bound valid on every interval

For an integer $W>1$ let $A=\max_{p\mid W}p^{v_p(W)}$ and let $P=P^+(W)$. If only a subset of the prime divisors is tested, take $A$ over that subset and allow $P\ge2$ to be any upper bound for its primes. Put $K=\log W/\log P$, $z=\log H/\log P$ and $\lambda=2^{1/6}(5/6)<1$. On any interval of $H$ successive nonnegative integers, if $H\ge A^{6b}$ and $z\ge1/|\log\lambda|$, the proportion failing at least one tested valuation of $W^b\mid B(m)$ is at most
\[
                       (2/\lambda)K\lambda^z. \tag{1}
\]
Indeed at prime $p$ use $s=\lfloor\log H/\log p\rfloor\ge6b v_p(W)$ low digits. Under uniform residues modulo $p^s$, digits strictly larger than $(p-1)/2$ independently guarantee carries, each with probability at least $1/3$, including $p=2$. For their count $Y$, Markov's inequality applied to $2^{-Y}$ bounds $\Pr(Y<b v_p(W))$ by $2^{s/6}(5/6)^s$. Any interval of length $H$ meets each residue at most $2H/p^s$ times. Finally for $y\ge z$ one has $\lambda^y\le\lambda^z z/y$ since $y\lambda^y$ is decreasing. Sum with $y=\log H/\log p$, bounding $\sum_{p\mid W}\log p$ by $\log W$.

Here are details of the smooth-window consequence. For any fixed $L$ and $\eta>0$ there is an unbounded sequence with $A\le n^\eta$. The elementary simultaneous power construction of Balog and Wooley also bounds prime **powers** after accounting for resultants. Choose pairwise coprime squarefree $m_j$ with $\varphi(m_j)/m_j<\eta/2$ for $1\le j\le L$, possible by divergence of the reciprocal prime sum. Put $D=\prod m_j$, choose $E_i>0$ equal to 1 modulo $m_i$ and 0 modulo the others, and put $C=\prod i^{E_i}$. Then $C/j=a_j^{m_j}$ for positive integers $a_j$. At $n=Ct^D-1$ the row $n-(j-1)$ is
\[
              j\prod_{d\mid m_j}\Phi_d(a_jt^{D/m_j}).
\]
All displayed nonconstant polynomials are pairwise coprime over $\mathbb Q$: different rows differ by a nonzero constant before scaling, and each binomial has simple roots. Each degree is at most $D\varphi(m_j)/m_j$. For a fixed prime take a factor with maximal valuation. The $p$-parts of all other factors divide the fixed pairwise resultants with that factor. The constants $j$ and all those resultants contribute only a bounded multiplier, uniformly in $p,t$. Hence $p^{v_p(W)}\ll n^{\eta/2}$ for every prime. [Balog and Wooley, smooth strings](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf) · [Factorizations and prime-power bounds](./Erdos396Schinzel.md).

Take a diagonal sequence with $\log A/\log n\to0$. Set $P=P^+(W)$ and take $H$ to be the ceiling of the larger of $A^{6b}$ and $P^{32+64\log(2K)}$. Then $\log H=o(\log n)$ and (1) tends to zero because $K\to\infty$ and $64|\log\lambda|>4$. One can take $L,b\to\infty$ along a further diagonal: for each fixed pair the ratios $\log H/\log n$ and the failure bound tend to zero, so choose a fresh window with both as small as desired. This proves the uniform short-interval assertion even when the observation interval begins at $n$.

## 5. Almost every unit window

Here we use ordinary counting measure on $X\le n<2X$, with $L$ fixed, and first fix constants $0<v<w$. We show that, outside $o(X)$ exceptions, $S_L(n)\le X^v$ implies $D_L(n)\le X^w$. It suffices to take $w$ bounded. All constants and proportions in the following argument concern the fixed $L,v,w$.

Put $H=\lfloor X^w\rfloor$. Choose a small fixed $\delta>0$ with $12L\delta<w$. The following elementary exceptional-set estimates will also permit a second small parameter $\eta$ after $\delta$.

* For $p>X^\delta$ dividing a row the exponent is one for almost all $n$, since the cost of a square is $O_L(\sum_{X^\delta<p\le\sqrt{2X}}(p^{-2}+X^{-1}))=o(1)$ in relative measure. No such prime divides two rows. For $p\le X^\delta$ discard any row divisible by a power $>X^{2\delta}$ of $p$. Testing only the first power above that threshold costs $O_L(X^{-\delta}+X^{\delta-1})$. The small-prime part at any one prime in the whole product is then at most $X^{2L\delta}$.
* The mean number of distinct primes $>X^\delta$ dividing $W$ is $O_L(1+\log(1/\delta))$ by counting progressions, the prime number theorem and reciprocal-prime sums. With an exceptional upper proportion $O_L(\sqrt\delta(1+\log(1/\delta)))$ one may bound their number by $\delta^{-1/2}$.
* Exclude primes dividing $W$ with normalized log size in an $\eta$-neighborhood of $w$ or $1/2$. Their cost is $O_{L,w}(\eta)+o(1)$, using the same one-prime count, also at the endpoint $p\asymp X$. Next discard two distinct divisors $p,q$ with log sizes between $\delta$ and $1/2-\eta$ differing by at most $\eta$. For fixed rows the number with both divisibilities is at most $X/(pq)+1$ by CRT. The sum of the floor errors divided by $X$ is $O(X^{-2\eta})$. For each such $p$, the harmonic sum over $q$ in its neighboring exponent band is $O(\eta/\delta)+o_\delta(1)$ for $\eta<\delta/2$, uniformly by Mertens' theorem on compact exponent ranges. Thus the total extra upper proportion is $O_{L,\delta}(\eta)$. These estimates require no shifted prime-factor independence.

For the retained $n$ with $S_L(n)\le X^v$ (take also $\eta<w-v$), all prime divisors larger than $X^{w+\eta}$ already pay and retain their supply for every $0\le d\le H$. Indeed each such prime is $>2(H+L)$ eventually, so Section 1 with $k=1$ applies. For the remaining primes $p>X^\delta$ it suffices to make the **first** cut of $n+d$ carry. Divide them into the small group below $X^{1/2-\eta}$ and the large group above $X^{1/2+\eta}$. All are $\le X^{w-\eta}$. The large group has at most $L$ members since each row has at most one prime $>\sqrt{2X}$.

For $k$ members of the small group and at most $L$ of the large group, a proportion at least $c_L\,4^{-k}$ of $0\le d\le H$ has all these first cuts carrying, for sufficiently large $X$ at fixed $\delta,\eta$. To justify the uniformity, pass to subsequences of fixed group sizes. In the joint phase vector $(d/p)_p$ each Fourier mode having any nonzero coefficient in the small group has vanishing average: the term belonging to its smallest active prime dominates all others by an exponent gap, and its frequency has absolute value tending to zero with $H$ times that value tending to infinity. Thus every weak limit is the product of independent uniform small-group phases and the large-group marginal. Section 2 gives a uniform positive lower mass on an interior upper-half box for the latter, depending only on $L$. Test the small coordinates in $(0.6,0.9)$, of length $0.3>1/4$, and apply open-set lower semicontinuity (shrinking $c_L$ handles the empty small group as well). Adding $i/p=o(1)$ at a prime dividing $n-i$ preserves a first cut on these interior boxes. Subsequence contradiction gives the stated bound uniformly over the retained $n$. This argument includes possible near resonances **among** the primes above the square root.

For primes $p\le X^\delta$ use (1) with $P=X^\delta$, $b=1$ and $A\le X^{2L\delta}$ on the interval starting at $n$. The upper failure proportion is $O((L/\delta)\lambda^{w/\delta})$, which for sufficiently small fixed $\delta$ is less than $c_L4^{-1/\sqrt\delta}$. Hence at least one displacement pays every prime. First send $X$ to infinity, then $\eta$ down to zero for that $\delta$, and finally $\delta$ down to zero. This proves the assertion with exceptional density zero.

For any $\epsilon>0$ cover the possible values of $\log S_L(n)/\log X$ by a finite grid of intervals of width less than $\epsilon/3$ (one may include $0$ and an endpoint just above $1$). Apply the assertion at each upper endpoint $v>0$ with $w-v<\epsilon/3$. Together with the deterministic lower bound of Section 1, this proves the convergence in Result 2.

For completeness, for $u\ge1/2$ any prime of $W$ above $n^{u+\eta}$ is deficient for large $n$: its first cut fails and $p^2>2n$ precludes a higher cut. Conversely a deficiency contributing $p^{r_p}>n^{u-\eta}$ is, outside $o(X)$ parameters, at a prime of multiplicity one at that scale, by the prime-power bounds above. The cost of any prime in a shrinking exponent neighborhood of $u$ tends to zero. These observations and the convergence already proved establish the symmetric-difference claim. At $L=2$ Teräväinen's smooth-neighbor theorem gives logarithmic density $\rho(1/u)^2$, in particular $(1-\log2)^2$ at $u=1/2$. [Teräväinen, Theorem 1.14](https://arxiv.org/abs/1710.01195).

For $L=1$ one can also describe the natural distribution below the square root. At any $0<u<1$ its distribution function for $\log(1+D_1(n))/\log n$ is
\[
 \mathbb E\prod_{U_j>u}\left(1-2^{1-\lfloor1/U_j\rfloor}\right),
\]
where the $U_j$ are the size-biased limiting log prime sizes. The finite product tests only macroscopic primes. Their one-row conditional failure probabilities are $2^{1-\lfloor1/U_j\rfloor}$ by the phase calculation of Ford and Konyagin, and the boundaries have zero probability. This is a distribution of forward displacements, with an atom at exponent zero. [Ford and Konyagin, §§4–5](https://arxiv.org/abs/1909.03903).

## 6. Recovering exact witnesses from short forward displacements

For fixed $L$ and $0<u<1/2$, the upper natural density of the endpoints with a **positive** displacement at most $n^u$ is bounded by
\[
 \overline d\{n:0<D_L(n)\le n^u\}
 \ \le\ L I(u),\qquad
 I(u)=\int_0^u 2^{1-\lfloor1/t\rfloor}\,\frac{dt}{t}
 \ \le\ \frac{2^{2-\lfloor1/u\rfloor}}{\lfloor1/u\rfloor}. \tag{2}
\]
Consequently an upper natural or upper logarithmic density of approximate witnesses strictly above $L I(u)$ forces a positive upper density of **exact** witnesses in the same sense. In particular if the upper densities of $\{D_L(n)\le n^u\}$ stay bounded away from zero as $u\downarrow0$, the unit-gap problem is true at that length. This gives a quantitative criterion at the original binomial endpoint.

The deterministic implication is simple. If $W\mid B(n+d)$ but $W\nmid B(n)$, at least one deficient prime is $\le 2(d+L)$, since Section 1 preserves larger primes throughout the shift. The reverse assembly from a shifted witness and all the small-prime inequalities is kernel-checked as the general theorem **recover_endpoint**. A fixed prime is deficient on a density-zero set: the demand is tight in density by counting congruence classes, and the supply tends to infinity in density by the independent low-digit bound. Thus we can discard the finitely many primes $\le2L$. Every other prime divides just one row, with its intrinsic binomial valuation equal to that at $n$.

On $X\le n<2X$, the density cost for $p\le X^\eta$ is $O_L(\exp(-c/\eta))$ by Ford and Konyagin's Proposition 1 applied to each row $n-i$, with $b=1$. For $X^\eta<p\le 2((2X)^u+L)$ repeated occurrences in one row cost $o(1)$. In a compact log-size band inside $(1/(k+1),1/k)$, conditioning on $p\mid n-i$ leaves $(n-i)/p$ ranging over an interval of length $\asymp X/p$. The next $k-1$ cuts are the only possible ones; $p^{k+1}>4X$ after the boundary bands are removed. No cut carries precisely when the lowest $k-1$ digits of this quotient are each $\le(p-1)/2$. Over a full period the proportion is $((p+1)/(2p))^{k-1}$. The relative period error is $O(p^k/X)=o(1)$ uniformly on a compact interior band. Summing with weight $1/p$ gives the integral of $2^{1-k}\,dt/t$. The boundary bands cost arbitrarily little by Mertens' theorem, including the constant factor multiplying $X^u$. First send $X$ to infinity, then the boundary widths and $\eta$ to zero. A union bound over the $L$ rows and dyadic summation give (2). The displayed numerical majorant follows by summing $2^{1-k}\log(1+1/k)$ over $k\ge\lfloor1/u\rfloor$. Upper natural density bounds upper logarithmic density by partial summation. [Ford and Konyagin, Proposition 1](https://arxiv.org/abs/1909.03903).

In particular the sparse construction in Section 4 would resolve the problem if it could give enough **starting endpoints** to exceed (2). Its high proportion of successful **shifted binomial indices conditional on a fixed starting endpoint** is a different counting statement and does not establish that hypothesis.


## 7. Exact endpoint for the nineteen fixed rows

At Salofe's $N$, the nineteen rows have 88 distinct prime divisors in total. Exactly one is deficient: $p=7789946459403533897$ divides $N-18$ once and has no carrying cut at $N$. Its first possible success is $N+(p+1)/2-18$. Three further obstructions occur before all 88 primes pass. Each half-open interval below has the indicated prime absent from **every** binomial coefficient indexed there.

| First included | First excluded | Missing prime |
|---:|---:|---:|
| 70020105129170771310930252 | 70020109024144001012697183 | 7789946459403533897 |
| 70020109024144001012697183 | 70020109024144002488997572 | 4205234533 |
| 70020109024144002488997572 | 70020109024144003450362780 | 2811892771 |
| 70020109024144003450362780 | 70020109024144003450363103 | 11489 |

To find the next index for a given prime, read candidate digits from low to high and retain the smallest partial numeral for each incoming carry, capped carry count and comparison with the corresponding low digits of the current index. A higher unequal digit overrides that comparison. The change points of the allowed digit set are $0$, the carry threshold, the comparison digit and its successor, so only those digits need testing. Keeping at least as many places as the required carries suffices: replacing that many bottom digits by $p-1$ always gives an admissible successor. For simultaneous primes, jumping to the largest of their individual next indices skips no common solution. Termination follows from a common index congruent to $-1\bmod W$.

The Lean proof checks the four intervals independently of that search. For each relevant $q=p^j$ it verifies $2(\mathrm{hi}-1)<2q\lfloor\mathrm{lo}/q\rfloor+q$. Every $m\in[\mathrm{lo},\mathrm{hi})$ then satisfies $2(m\bmod q)<q$. At the final index it verifies all prime-power demands by Kummer, with Lucas certificates for primality, yielding the exact least index as a theorem. The conclusion concerns the original nineteen fixed factors and a later binomial. The issue left by Erdős 396 is existence at displacement zero for every length. [Lean proof](./Erdos396ForwardEndpoint.lean) · [Computation](./Erdos396ForwardEndpoint.py).
