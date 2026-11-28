# Product covers from two large prime factors

Let $A$ be a set of $n$ distinct positive integers in $[1,M]$. A cover of $A$ in an interval $I$ is a subset $B\subseteq I$ satisfying $\prod_{a\in A}a\mid\prod_{b\in B}b$. All intervals below consist of $M$ consecutive positive integers. [Erdős Problem 708](https://www.erdosproblems.com/708)

**Theorem.** Fix $u>1+\sqrt{\mathrm e}$. For all sufficiently large real $z$, depending only on $u$, write each $a\in A$ as its $z$-smooth part $c$ times the product of its prime factors exceeding $z$, counted with multiplicity. Suppose there are at most two such factors. If there are two, write them as $p\le q$ and require $cp\le M/z^u$. For the other inputs require $c\le M/z^u$. Let $t$ count the inputs with at least one prime factor exceeding $z$. Every $I$ contains a cover with at most $n+t$ elements.

**Corollary.** Fix
\[
 \frac{1+\sqrt{\mathrm e}}{3+2\sqrt{\mathrm e}}<\theta<\tfrac12 .
\]
For all sufficiently large $M$, any set of integers in $[1,M]$ each having two prime factors at least $M^\theta$, counting multiplicity, has a cover of size at most $2n$ in every $I$. In particular $\theta=3/7$ works. The permitted pairs and the choice of multiples for each pair are arbitrary.

Indeed set $z=M^{1-2\theta}$. After removing the two factors, the remaining integer $c$ is at most $z$, while the two removed factors exceed $z$. Also $M/(cp)\ge q\ge z^{\theta/(1-2\theta)}$, and this exponent exceeds $1+\sqrt{\mathrm e}$.

## How many hosts are available?

Call an integer rough if it has no prime factor at most $z$, including 1 by convention. Let $R_z(X)$ be the minimum number of rough integers in any run of $\lfloor X\rfloor$ consecutive positive integers. Write $s=\log X/\log z$. Uniformly on each compact subinterval of $2<s<\infty$, the lower linear sieve gives
\[
 R_z(X)\ \ge\ \big(2\log(s-1)-o(1)\big) X/\log X. \tag{1}
\]
Here and below limits are as $z\to\infty$. To see the normalization, use level $D=X/(\log X)^3$. The number of multiples of $d$ is $X/d+O(1)$ uniformly in the shift, so the total remainder is $O(D)$. The main term is $(f(\log D/\log z)-o(1))X\prod_{p\le z}(1-1/p)$. Mertens' theorem gives the product asymptotic $\mathrm e^{-\gamma}/\log z$. In the usual normalization $sf(s)=2\mathrm e^\gamma\log(s-1)$ for $2\le s\le4$. Beyond this interval $(sf(s))'=F(s-1)$ and $vF(v)\ge2\mathrm e^\gamma$ for $v\ge1$, by the initial upper sieve formula and the nonnegative derivative of $vF(v)$ beyond its initial range. This gives (1). For a formulation at fixed sieve parameter one can take a finite mesh strictly below the desired parameters and then use continuity of $f$ and monotonicity in the admissible level. Replacing the prime cutoff by $\lfloor z\rfloor+1$ accounts for the strict-cutoff convention. See Friedlander and Iwaniec, *Opera de Cribro*, Theorem 11.12, and [Tao, statement of the linear sieve, Theorem 2](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).

For $X\ge z^4$, the same sieve at fixed parameter $3$ and level about $z^3$ gives $R_z(X)\gg X/\log z$, with an absolute implied constant. In particular, for fixed $u>1+\sqrt{\mathrm e}$,
\[
 R_z(X)\ge 1+\pi(X)\qquad(X\ge z^u) . \tag{2}
\]
On bounded $s$ this follows from (1), the prime number theorem and $2\log(u-1)>1$. For all sufficiently large $s$ it follows from the fixed-parameter estimate and $\pi(X)\ll X/\log X$.

For a core $c$ occurring in $A$, put $X=M/c$. Let $k_c$ be the number of inputs with that core, and let $m_{c,p}$ count the two-factor inputs with core $c$ and smaller factor $p$. Distinct inputs counted by $m_{c,p}$ give distinct choices of the companion prime. Hence $m_{c,p}\le\pi(M/(cp))$. We also have
\[
 k_c\le 1+\pi(X)+
 \sum_{z<p\le\min(\sqrt X,X/z^u)}\pi(X/p).
 \tag{3}
\]
We claim $k_c\le R_z(X)$. When $u\le s\le u+1$ the sum in (3) is empty and (2) applies. When $u+1<s<4$, the summation has $p\le z^{4-u}\le z^{3/2}$ and $\log(X/p)\ge u\log z$. By the prime number theorem and Mertens' prime reciprocal estimate the sum is at most $((4/u)\log(3/2)+o(1))X/\log X$. Adding the singleton term gives a leading coefficient less than $1+(8/5)\log(3/2)<1.65$. The coefficient in (1) is at least $2\log u>2\log(5/2)>1.83$.

For $4\le s\le S$ with $S$ fixed, summing over the larger range $z<p\le\sqrt X$ gives at most
\[
 \big(\log(s-1)+o(1)\big)X/\log X .
\]
Indeed the prime number theorem is uniform for $X/p\ge\sqrt X$. Partial summation for the remaining primes gives the integral $\int_z^{\sqrt X} dt/(t\log t\,\log(X/t))=\log(s-1)/\log X$, with error $o(1/\log X)$ uniformly on this compact range. Since $\log 3>1$, (1) exceeds (3) with a fixed margin. For unbounded $s$ the sum is $\ll (1+\log s)X/\log X$ by $\log(X/p)\ge\frac12\log X$ and the prime reciprocal estimate. The fixed-parameter sieve gives $\gg sX/\log X$, which dominates (3) for $s$ sufficiently large. This proves the claim for all cores and all shifts with a common threshold for $z$.

## Reserving interval elements

For each core $c$ let $J_c$ consist of all elements of $I$ whose exact $z$-smooth part is $c$. The cells $J_c$ are disjoint. Quotients of interval multiples of $c$ contain a run of $\lfloor M/c\rfloor$ consecutive integers. Keeping the rough quotients gives $|J_c|\ge R_z(M/c)\ge k_c$. Likewise, for $m_{c,p}>0$, using multiples of $cp$ with rough quotients gives at least $R_z(M/(cp))\ge m_{c,p}$ elements of $J_c$ divisible by $p$.

Choose $m_{c,p}$ distinct such elements for each $p$. Choices for different $p$ may overlap. Their union has at most $\sum_p m_{c,p}\le k_c$ elements, so it can be padded inside $J_c$ to a set of exactly $k_c$ elements. The union $C$ over the cores has size $n$. For every prime $r\le z$ and every $j\ge1$, $C$ has exactly as many multiples of $r^j$ as $A$, since the counts depend only on the core.

For $r>z$ let $t_r$ count nonempty prime tails ending in $r$. At the first power of $r$, the deficit in the number of multiples is at most $t_r$. Every input with smaller factor $r$ was counted in the reservations and every other input divisible by $r$ ends in $r$. At $r^2$ the only possible inputs have the repeated tail $r,r$, hence the entire layer has size at most $t_r$. Higher layers are empty.

Every interval of length $M$ contains at least $\lfloor M/d\rfloor$ multiples of $d$, as many as the whole input prefix $[1,M]$. For a fixed $r$, if any layer is deficient, take an unused interval element from the highest deficient layer. It increases every deficient layer by one. Thus at most $t_r$ additions suffice for this prime. Take the union of the additions over all primes. Every prime-power count now dominates its input count, so summing those counts gives the required product divisibility. The size is at most $n+\sum_r t_r=n+t$.

The accompanying Lean file proves the finite selection and product-cover implication from the cell capacities and layer counts. The analytic estimates establishing the capacities are proved above. The unrestricted problem also permits inputs outside these factorization hypotheses.

## Two distinct large primes with arbitrary exponents

The same threshold $u>1+\sqrt{\mathrm e}$ works when each input has at most two *distinct* prime factors exceeding $z$, with arbitrary exponents. In the two-prime case write their full prime powers as $P=p^e\le Q=q^f$ and require $cP\le M/z^u$. With zero or one such prime require $c\le M/z^u$. The same bound $n+t$ holds, where $t$ counts inputs with at least one prime greater than $z$.

To check the padding estimate, replace primes in (3) by prime powers of bases greater than $z$, counting the smaller full power $P$ first. The prime-power counting function satisfies $\Pi_*(Y)=(1+o(1))Y/\log Y$ by the prime number theorem. The extra reciprocal sum from proper powers is at most $\sum_{p>z}1/(p(p-1))=O(1/z)$. For $P\le\sqrt X$ their contribution to the sum in (3) is therefore $O(X/(z\log X))$. All the strict sieve margins are preserved.

For given $c,p$ and $i\ge1$ let $m_i$ count the inputs whose smaller full prime power is exactly $p^i$. If $m_i>0$ put $L=M/(cp^i)\ge z^u$. Then
\[
 \sum_{h\ge i}m_h \le \sum_{k\ge0,\ p^k\le L}\Pi_*(L/p^k)
 \le (1+o(1))L/\log L .
\]
For $k\ge1$ with $p^k\le\sqrt L$ the contribution is $O(L/((p-1)\log L))$. The rest is $O(\sqrt L)$ by the geometric tail bound and $\Pi_*(Y)\le Y$. These errors are uniform since $p>z$. The strict margins used for (2) give at least this many hosts in $J_c$ divisible by $p^i$. Assign the $m_i$ hosts in descending order of $i$, always using distinct hosts for a fixed $c,p$. Previously used hosts for this $p$ number at most $\sum_{h>i}m_h$. Choices for different primes can overlap. After padding, the count at every marked layer $p^j$ covers all inputs whose smaller prime power is divisible by $p^j$. Any remaining deficit at this layer comes from inputs whose last full power is a power of $p$. The same highest-layer repair proves the bound.
