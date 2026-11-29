# Dyadic dilates of the central-binomial divisibility set

Write $B(m)=\binom{2m}{m}$ and $G_b(m)=1_{m^b\mid B(m)}$ for a positive integer $b$. Let $\overline\delta$ denote upper logarithmic density, obtained by weighting integer bases $n\le X$ by $1/n$ and normalizing by $\log X$.

**Theorem.** For each fixed positive integer $h$, with at most twelve exceptions among the nonnegative integers $e$,
\[
 \overline\delta\{n>h:(2^e n)\,2^e(n-h)\mid B(2^e n)\}>10^{-72}.
\]
The two factors are $2^eh$ apart. There is also a qualitative version for arbitrary powers and finite patterns of doublings. The density results are analytic arguments. Section 5 gives a separate, fully formalized example.

## 1. One integer observed at several doublings

Take independent uniform $V_i$ in $(0,1)$, put $U_i=V_i\prod_{j<i}(1-V_j)$ and put $M=\max_i U_i$. These are the size-biased limiting log prime sizes of an integer. In particular $\sum_i U_i=1$ almost surely and $\Pr(M\le1/v)=\rho(v)$ for the Dickman function $\rho$. Define
\[
 g(u)=\lfloor1/u\rfloor-1,\qquad
 w_b(u)=\Pr\{\operatorname{Bin}(g(u),1/2)\ge b\},\qquad W_b=\prod_i w_b(U_i).
\]

For any fixed distinct nonnegative exponents $e_i$, the indicators $G_b(2^{e_i}n)$ in the natural-density limit are independent Bernoulli variables **conditional on the prime sizes**, with common parameter $W_b$. Thus a prescribed word with $r$ successes and $s$ failures has density $\mathbb E[W_b^r(1-W_b)^s]$. Requiring $P^+(n)\le n^{1/v}$ inserts the factor $1_{M\le1/v}$.

To prove this extension of the single-coordinate law of Ford and Konyagin, first average on $X<n\le2X$. For $p\mid n$, Legendre's formula counts the indices $j\ge1$ with $\{2^en/p^j\}\ge1/2$. The first cut cannot carry. Repeated divisibility by any $p^2$ with $p>X^\eta$ costs $o(X)$ altogether. Put $u=\log p/\log X$. Away from arbitrarily narrow bands about the finitely many points $1/j$ in $[\eta,1]$, only cuts $2,\ldots,g(u)+1$ can contribute. Indeed $p^{g(u)+2}>2^{1+\max e_i}\cdot2X$ eventually. The expected number of prime divisors in the discarded bands tends to zero with the band widths by reciprocal-prime summation.

For the remaining primes the phases are $\{n/p^j\}$ at those cuts. On the prime-size boxes of Ford and Konyagin's Proposition 3, their proof of (4.4)–(4.8) bounds every nonzero integral frequency of the joint phase vector. The endpoints of the half-intervals used in (4.4) enter only through the Fourier coefficients of their interval approximants. One can use any fixed subdivision instead. Majorize each box by a product of nonnegative trigonometric majorants, and lower-bound its mass by subtracting upper bounds for the other boxes. The zero mode contributes its volume to arbitrarily small error; each of the finitely many nonzero modes has the power saving used in (4.7)–(4.8). A prime with fewer than $b$ cuts makes every column fail and can be disposed of first when counting any nonempty intersection of success events. Other words follow by inclusion-exclusion.

Subdivide each phase into intervals of length $2^{-1-\max e_i}$. Whether $\{2^e n/p^j\}\ge1/2$ reads binary digit $e+1$ in that phase. For a uniform phase these digits at distinct specified positions are independent and fair. The joint uniformity at the different cuts gives independent phases. Therefore a prime supplies $b$ carries with probability $w_b(u)$ in each column independently.

For the averaging over size boxes, keep $\eta$ fixed and choose the first $k$ prime-power divisors by the size-biased sampling of Ford and Konyagin §5. Their log-ratio sampling weight is approximated by step functions on size boxes, so the weighted summation following (5.5) applies to each fixed phase box. At fixed $k$ the auxiliary cutoffs for the sampled prime sizes and for distances from the finitely many roots can tend to zero. A remaining cofactor exceeding $X^\eta$ has limiting probability at most $\Pr(\prod_{i\le k}(1-V_i)\ge\eta)$, tending to zero with $k$. Otherwise all primes above the cutoff have been sampled. This also detects the smoothness threshold when $\eta<1/v$. The error from ignoring smaller prime powers in the divisibility tests is $O_{b,e}(\exp(-c_b/\eta))$ in each fixed column by Proposition 1 at $m=2^e n$, with upper endpoint $2^{e+1}X$. Restricting to multiples of $2^e$ costs only this fixed factor, and includes the extra power of two in the demand. Taking $\eta$ down to zero proves the law. The dyadic limits imply the ordinary-density limits by summation. [Ford and Konyagin, §§3–5](https://arxiv.org/abs/1909.03903).

Except at a null boundary, $W_b>0$ precisely on $M<1/(b+1)$, and $W_b<1$ almost surely. Indeed $1-w_b(u)=O_b(u^{1-b}2^{-1/u})$ near zero, hence is $o(u)$ and summable over the $U_i$, and $w_b(M)<1$. Uniformly on $M\le1/v$ for large $v$,
\[
 1-W_b\le\sum_i(1-w_b(U_i))\ll_b v^b2^{-v}.
\]
This bounds $(1-w_b(u))/u$ for $u\le1/v$ and uses $\sum U_i=1$. Every finite set of doublings thus passes together on a set of positive ordinary density. A subset of $\{G_b=1\}$ invariant under doubling up to a density-zero symmetric difference must have upper ordinary density zero. It lies, up to a null set, inside the first $r$ simultaneous successes for every $r$, of density $\mathbb E W_b^r\to0$. Preimages under a fixed dilation preserve density-zero errors.

In fact $\log\mathbb E W_b^r\sim-(\log r)(\log\log r)/\log 2$. Put $u=\log_2 r$ and fix $0<\epsilon<1$. On $M>1/((1-\epsilon)u)$ one has $1-W_b\ge2^{-g(M)}\ge r^{-(1-\epsilon)}$. On $M\le1/((1+\epsilon)u)$ one has $W_b^r=1-o(1)$ uniformly. The assertion follows by squeezing between the Dickman masses, using $\log\rho(v)\sim-v\log v$ (Ford–Konyagin (1.3)) and taking $\epsilon$ down to zero.

## 2. Smooth pairs and transfer to one binomial

The integers $n$ with $P^+(n)\le n^{1/v}$ and $P^+(n-h)\le(n-h)^{1/v}$ have logarithmic density $\rho(v)^2$. At $h=1$ this is Teräväinen's Theorem 1.14. For general fixed $h$ apply his Theorem 1.4 at shift $-h$ to the two multiplicative indicators $1_{P^+(t)\le X^{1/v}}$. The required uniformity in progressions is the $z=0$ case of the proof of Theorem 1.11 before (4.6), independent of the shift. Replacing $X$ by the running argument in the cutoff costs $o(1)$ on the logarithmic windows $[X/\log X,X]$ by the reciprocal-prime bound following (4.6), also after a fixed translation. Summing these windows as in that proof gives the asserted density. [Teräväinen, Theorems 1.4, 1.11, 1.14 and §4](https://arxiv.org/abs/1710.01195).

When $G_b(2^e n)$ and $G_b(2^e(n-h))$ both hold, their two arguments' product to power $b$ divides $B(2^en)$ outside a set of natural density zero. Put $a=2^e(n-h)$ and $d=2^eh$. For any prime $p>2d+1$ dividing $a$, every numerator and denominator in
\[
 B(a+d)/B(a)=\prod_{s=1}^d\frac{2(2a+2s-1)}{a+s}
\]
is a $p$-unit. Also $p$ cannot divide both arguments. For a fixed smaller prime the demand $b(v_p(a)+v_p(a+d))$ is tight in density by counting residue classes. The supply $v_p B(2^en)$ tends to infinity in density. Indeed the lowest fixed number of base-$p$ digits of a uniform integer are asymptotically uniform, and every digit greater than $(p-1)/2$ independently guarantees a carry. Increasing the number of inspected digits gives divergence in density; restriction to multiples of a fixed $2^e$ preserves density-zero exceptions. The same successful bases outside a null set also satisfy $a^b(a+d)^{b+1}\mid B(a)$. Indeed, for $p>2d+1$ dividing $a+d$, exactly the denominator $a+d$ contributes to the displayed ratio, so $v_p B(a)=v_p B(a+d)+v_p(a+d)$. For $p\mid a$ the two supplies coincide, and the fixed-prime argument handles the additional demand there as well. This is the two-row instance of the transfer used by CurioSAI. The same argument applies to any fixed finite list of distinct shifts with the common binomial at the largest argument.

## 3. Thirteen columns

Take $v=23$. In any thirteen prescribed columns, absence of a simultaneous success at $n,n-h$ forces at least seven failures in one row. By Section 1, the natural density of one smooth row with at least seven failures is at most
\[
 \binom{13}{7}\mathbb E[1_{M\le1/v}(1-W_1)^7].
\]
This applies to either row without an independence assumption on their carries.

Put $f(u)=2^{1-\lfloor1/u\rfloor}$, so that $1-W_1\le\sum_i f(U_i)$. Group terms in the seventh power by a partition of seven labeled slots into $r$ blocks of sizes $a_j$, ordered by their least slots. The contribution of that partition on $M\le1/v$ equals
\[
 \int_{(0,1/v]^r} \rho\big(v(1-\textstyle\sum_j u_j)\big)
          \prod_{j=1}^r f(u_j)^{a_j}\frac{du_j}{u_j}.
\]
Indeed, truncate to $u_j\ge\eta$ and count ordered distinct prime divisors $X^\eta\le p_j\le X^{1/v}$ of integers $n\le X$. In $n=(\prod p_j)m$ the cofactor must be $X^{1/v}$-smooth. Its relative count is $\rho(v(1-\sum u_j))+o(1)$ uniformly by the Dickman asymptotic on a compact positive parameter interval ($r\le7<v$). Reciprocal-prime sums give the integral by subdivision, with repeated prime tuples contributing $o(1)$ after truncation. The thresholds in $X$ and $n$ have the same limit by discarding $n<X^{1-\epsilon}$ and squeezing. The jumps of $f$ away from zero have measure zero. The omitted tail in $\sum f(u_j)$ is uniformly small by $f(u)=o(u)$ and the bound on the sum of log sizes. There is no factorial for reordering the distinguished blocks.

Each integral is at most $\rho(v-r)$ times a product of integrals. For integral $v$ and $a\ge1$,
\[
 \int_0^{1/v} f(u)^a\,du/u
 =\sum_{\ell\ge v}2^{-a(\ell-1)}\log(1+1/\ell)
 \le\frac{2^{-a(v-1)}}{v(1-2^{-a})}.
\]
Writing $S(7,r)$ for Stirling numbers of the second kind, the exceptional one-row density is at most
\[
 D=\binom{13}{7}2^{-7(v-1)}
 \sum_{r=1}^7 S(7,r)(2/v)^r\rho(v-r).
\]
The lower logarithmic density of the union of the thirteen divisibility events is at least $\rho(v)^2-2D$. At least one upper logarithmic density is therefore at least $(\rho(v)^2-2D)/13$.

The companion Python file uses exact rational bounds. Its lower and upper enclosures of $t\rho(t)=\int_{t-1}^t\rho(s)\,ds$ use grid spacing $1/96$ and outward rounding to units of $10^{-90}$. At $t=i/96$ the right-endpoint sum gives the lower recursion with divisor $i-1$ after moving the term at $i$ to the left. The left-endpoint sum gives the upper recursion with divisor $i$. In particular $\rho(23)>1.32979\cdot10^{-35}$, $D<3.94272\cdot10^{-71}$ and the certified lower bound on $(\rho(v)^2-2D)/13$ exceeds $7.5370\cdot10^{-72}$. Applying the result to any thirteen proposed exceptions proves the theorem.

## 4. Patterns of doublings at a common base

Fix $b,h\ge1$ and a finite nonempty set $J$ of nonnegative exponents. For all but finitely many $e$ there is a set of bases of positive upper logarithmic density on which
\[
 \big((2^{e+j}n)\,2^{e+j}(n-h)\big)^b\mid B(2^{e+j}n)\qquad(j\in J)
\]
simultaneously. Choose $v$ so large that on $M\le1/v$ the conditional failure probability of one block of $|J|$ columns, $1-W_b^{|J|}$, is below $1/4$. Inside any infinite set of proposed exceptions take arbitrarily many $t$ disjoint translates $e+J$. On one smooth row the number of failed blocks is conditionally binomial, so the upper density of having at least $t/2$ failed blocks tends to zero with $t$, uniformly in the positions, by Chebyshev's inequality. The two rows' joint smoothness has logarithmic density $\rho(v)^2>0$. If no block passes both rows, one row fails at least $t/2$ blocks. For large $t$ a finite union of proposed exceptions would therefore have positive upper logarithmic density. Section 2 transfers throughout this finite union.

For $L$ fixed translates of a base the same argument requires only positive upper logarithmic density of simultaneous smoothness at one sufficiently large fixed $v$. Choose $v$ so that the block failure probability is below $1/(2L)$ and use threshold $t/L$. For consecutive shifts of arbitrary length the sparse smooth strings of Balog and Wooley alone do not give that density. The original problem also requires unit spacing between factors. [Balog and Wooley, Theorem 1](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf).

One unconditional consequence allows arbitrary length when the base spacing may be chosen. Given $L,b,J$ and a finite set $F$ of prescribed exponents, there is a positive integer $h$ such that for all but finitely many $e$, a set of bases $n$ of positive upper logarithmic density satisfies
\[
 \prod_{i=0}^{L-1}(2^s(n-ih))^b\mid B(2^s n)
 \qquad(s\in F\cup(e+J)).
\]
To see this, use Section 1 on the set of smooth bases passing the intrinsic tests at every $s\in F$. Its natural density is $\alpha=\mathbb E[1_{M\le1/v}W_b^{|F|}]>0$ for the $v$ chosen above. By the finite Szemerédi theorem take a block length $T$ such that any subset of $[1,T]$ of density at least $\alpha/2$ has an $L$-term progression. Partition the integers into consecutive $T$-blocks. A positive lower logarithmic proportion of blocks has this density, since the logarithmic mean of their densities is $\alpha$ (replacing the weights within a block by the weight at its end costs a summable error). Choose a progression in each such block. Some one of the finitely many spacings $h$ supplies a set of final terms of positive upper logarithmic density. On this set all $L$ rows are smooth and already pass the fixed tests in $F$. Apply the preceding block argument there, bounding the one-row exceptions by their unconditional smooth-row densities, and transfer all the fixed prime demands. This argument preserves the prescribed tests at the same base as the added block. For $L=1$ any positive spacing may be used.

## 5. An exact example

For $N=2278585447323950534235359011015$ one has, for every nonnegative $e$,
\[
 (2^eN)\,2^e(N-1)\mid B(2^eN)\quad\Longleftrightarrow\quad e<24.
\]
The factorization of $N(N-1)$ is squarefree with 25 primes. Its factor 2 has exponent one, and $N$ has binary digit sum 47. The demand at 2 is $2e+1$ and the supply at 2 is always 47. For $0\le e<24$ a carrying cut for every odd prime divisor is exhibited by bounded kernel computation. The companion Lean theorem proves both directions for every natural exponent. The Python replay independently checks Legendre's valuations and the example factorization.

The prior [CurioSAI dilated construction](https://github.com/parton69/open-math-agents/blob/4d6f7dd65a8059345a54bd744f55372da287e028/research/erdos396/curiosai/dilated/README.md) obtains recurrent gaps. The result here prescribes fixed dyadic rays of gaps and simultaneous tests at a common base. The conjecture for arbitrarily long consecutive products remains open.
