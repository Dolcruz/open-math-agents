# An exact interval product cover for inputs with many distinct prime divisors

Let $M\to\infty$, put $v=\log\log M$, and let $\omega(a)$ count distinct prime divisors. For every set $A\subseteq[1,M]$ in which $\omega(a)\ge8v$ for all $a$, every interval $I$ of $M$ consecutive positive integers has a subset of at most $2|A|$ elements whose product is divisible by $\prod A$. This is uniform in the sizes and exponents of all the prime factors. The proof chooses the small-prime cutoff separately for each input.

## Choosing the cutoff

Write $p_1<\dots<p_k$ for the prime bases of one input, and $W_i=\sum_{j\le i}\log p_j$. Let $R=51/10$, $h=\log(51/41)$. Choose the largest index $i$ with $W_i\ge R\log p_i$. Such an index exists for large $M$. Otherwise every step after the first would increase $W_i$ by a factor greater than $R/(R-1)$, and $W_k\ge(\log2)\exp(h(k-1))>\log M$, since $8h>1$. If $m=k-i$, the same growth after $i$ gives $W_i\le(\log M)e^{-hm}$. On a common grid of cutoffs with successive logarithms in ratio $101/100$, round $p_i$ up to $z$. For example take $\log z=(101/100)^j$ starting at $j=0$; here $i$ tends uniformly to infinity. Set $v_z=\log\log z$. Then
\[
 v_z\le v-hm+O(1),\qquad
 \sum_{p\mid a,\ p\le z}\log p\ \ge (510/101)\log z .                \tag{1}
\]
The number of rough bases of $a$ (those above $z$) is at most $m$, and the number of small bases is at least $k-m$. In the group using this $z$, fix the uniform upper bound $b=(v-v_z+C)/h$ for $m$, with a sufficiently large absolute constant $C$. Thus $b=O(v)$, $b\le v/h+O(1)$ and $k-m\ge(8-1/h)v-O(1)$. In particular $z\gg v$.

Use disjoint blocks of $I$ for the different grid values. Including all grid values through the first one above $M$ costs $H=O(v)$ blocks; equal lengths up to rounding give each length at least $M/(2H)$ for large $M$.

## Two full-power factors per input

In decreasing order of their prime **bases**, alternately put the small bases into two groups, keeping each full prime power intact. The groups differ in cardinality by at most one. The larger product of distinct bases divided by the smaller is at most $z$: in descending order each alternating log difference contributes to a sum bounded by the first log. Hence both resulting smooth factors $c$ satisfy
\[
     c\ge z^{(510/101-1)/2}>z^{2.024},\qquad
     \omega(c)\ge (8v-b)/2-1.                                       \tag{2}
\]
Distribute the remaining full powers in decreasing numerical order into the lighter of the current two factors. The resulting two rows $D=cd$ are coprime. As in the [smooth-part splitting argument](LargeSmoothPart.md), $D^2\le Mg$ for each nontrivial product $g$ of full components of the rough label $d$. Also $M/D$ is at least the complementary smooth factor $c'$.

For this group both $c/(2H)$ and $c'/(2H)$ exceed $z^{2.02}$ uniformly for sufficiently large $M$. When $\log z\ge(\log v)^2$, the block loss in the exponent is $o(1)$ by (2). For smaller $\log z$ the lower bound on $\omega(c)$ in (2) gives $\log c\gg v$, which dominates $\log z+\log(2H)$.

## Room inside the blocks

For any real interval of length $N\ge z^{2.02}$, the number of its integers free of primes through $z^{1.002}$ is $\gg N/\log z$. Use the one-dimensional lower linear sieve at fixed level $D_0=z^{2.01}$. The sieve parameter $2.01/1.002>2$, where the lower sieve function is positive. The total remainder from counting interval multiples is $O(D_0)=o(N/\log z)$. The upper sieve likewise gives $O(N/\log z)$ for the count free of primes through $z$. Endpoints or a bounded change in the interval length do not affect either bound. [Linear sieve bounds and the positive range of the lower function](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)

Within its block, assign each row with $d>1$ a uniformly random host $cdw$ whose quotient $w$ is coprime to $d$ and all primes through $z$. The count in its list is $\gg M/(Hcd\log z)$: the lower sieve just given applies, and the at most $b=O(v)$ rough primes above $z^{1.002}$ dividing $d$ remove at most $b(N/z^{1.002}+1)=o(N/\log z)$ terms, for $z\gg v$ and $N\ge z^{2.02}$. In this estimate $N$ is the actual block quotient length.

Again only rows of the same cell $c$ with a common rough base can conflict. Exponents must agree for a collision to occur. For $g=\gcd(d,f)>1$ in such a pair, the common quotient length on the full interval is $Mg/(cdf)\ge c$. On the block it is at least $c/(2H)>z^{2.02}$ and at most $O(Mg/(Hcdf))$. The upper sieve and the two list-size bounds give collision probability
\[
                           O(H(\log z)\, g/X),\qquad X=M/c .           \tag{3}
\]

For fixed $c,g$ each possible parent of a row with those divisors, divided by $cg$, still contains all the small bases of its complementary factor. Thus it has at least $(8v-b)/2-1$ distinct prime divisors through $z$. The number of such integers through $Z$ is at most $\rho Z$, where
\[
       \rho\ll \exp\!\left(7v_z-\tfrac12(8v-b)\log8\right).
\]
Indeed sum $8^{\omega_{\le z}(m)}$ over $m\le Z$ by expanding into squarefree divisor terms $7^{\omega(d)}$. The mean is at most $\prod_{p\le z}(1+7/p)\ll(\log z)^7$ by Mertens' estimate. Allow two rows per parent. For a fixed row there are at most $2^b$ choices of the nontrivial unitary divisor $g$. The total incident collision probability is therefore $O(H\,2^b\rho\log z)$ by (3). Its logarithm is at most
\[
  O(\log v)+ 8v_z+b(\log2+\tfrac12\log8)-4v\log8
       \ \le\ (8-4\log8)v+O(\log v)\ \longrightarrow-\infty .       \tag{4}
\]
Here $\log2+\tfrac12\log8<8h$ (equivalently $32\cdot41^{16}<51^{16}$), and $v_z+hb=v+C$. The dependency argument of the [smooth-part theorem](LargeSmoothPart.md) supplies a simultaneous collision-free placement.

There are at most $2\rho X$ rows in each cell, using $g=1$ in the parent count. The block has $\gg X/(H\log z)$ hosts in the cell, enough by (4). Pad the representatives to one host per row in total within each cell. The [finite product lemma](SmoothCellPacking.lean) gives all smooth and rough factors. The disjoint blocks finish the proof.

## Combining the upper and lower ranges

Fix $c_0<2/(3\log4)$, for instance $c_0=0.48$. The earlier balanced-divisor theorem assigns two slots to every input with $\omega(a)\le c_0v$. Its initial placement of multi-prime rows also works in either half of $I$: the available lists lose at most a constant factor in the sieve estimate, and intersecting compatible labels have least common multiple at most $M$, so the collision bound changes by at most an absolute factor. The incident probability bound still tends to zero. Its single-prime repairs can be made globally after both initial placements. [Balanced-divisor theorem, project note 170136](https://lefttosolve.com/api/desk/board?problem=erdos-708&since=170135)

Use one half of $I$ for that initial placement and the other for the high-$\omega$ construction just proved (doubling $H$ preserves every estimate). For a fixed prime, high-input occurrences of full powers have distinct representatives: small bases use the padded cells, rough bases use the collision-free assignment, and the two smooth factors of each input use disjoint bases. The low-input multi-prime rows also have distinct representatives for each prime. Placements in the two halves are disjoint. At each positive prime-power layer the shortfall therefore comes only from charged inputs. Charge the unplaced low-input singleton packets, and charge all prime bases in the remaining middle inputs. The [positive-layer repair lemma](PartialMatching.lean) now gives, for arbitrary $A$,
\[
 \tau(A,I)\le 2n+
       \sum_{\substack{a\in A\\ c_0 v<\omega(a)<8v}}(\omega(a)-2)_+ .
\]
Thus an arbitrary mixture of inputs from the two outer ranges has an exact $2n$ cover. The missing middle range includes the normal order $\log\log M$.
