# Sparse Hall cuts require a prime of unbounded multiplicity

For a finite family $G$ of divisibility-minimal generators let $D$ be their set of multiples. Its interior $D^\circ$ consists of integers that stay in $D$ after the full power of any one prime factor is deleted. For $1\notin G$, this means that the generators dividing the integer are nonempty and have gcd one. Write $I$ for any interval of $M$ consecutive positive integers and $Y=|I\cap D|$.

**Theorem.** Fix $b\ge1$. Suppose each prime divides at most $b$ members of $G$. Along any sequence $M\to\infty$ for which $Y=o(M)$,
\[
                  |[1,M]\cap D^\circ|\le(\log 2+o_b(1))Y. \tag{1}
\]
The estimate is uniform in the generators and the shift under the indicated sparsity condition. Their common-prime graph can have arbitrarily large connected components. Consequently a failed adaptive Hall cut with $o(M)$ inputs must have a prime dividing an unbounded number of its minimal generators along any sequence of failures. [Hall's condition for the product-cover problem](LargestPrimeObstruction.md)

Discard generators exceeding $M$; this preserves the left side and can only reduce the right side. If the reduced interval count vanishes then there are no remaining generators, since any $g\le M$ has an interval multiple. We use $Y$ for the reduced count in the proof. Each remaining generator satisfies $Y\ge\lfloor M/g\rfloor$, so the minimum generator tends to infinity under the sparsity assumption. The case $1\in G$ is excluded by that assumption.

## The frequency of the small generators

Put $G_0=\{g\in G:g\le\sqrt M\}$, $m=|G_0|$ and $s=\sum_{g\in G_0}1/g$. We have $m/\sqrt M\le s$ and $m\le b\pi(\sqrt M)$ by assigning a prime divisor to each generator. Thus $(m+m^2)/M=o_b(s)$, including when $s$ is small.

For a fixed $g>1$ there are at most $(b-1)\omega(g)$ other generators sharing any prime with $g$. Moreover,
\[
             \prod_{h\in G\setminus\{g\}}\gcd(g,h)\ \mid\ g^{b-1}. \tag{2}
\]
At a prime dividing $g$ only $b-1$ other generators can contribute, and each contributes at most the exponent in $g$. In particular at most $2(b-1)$ other generators have $\gcd(g,h)\ge\sqrt g$. For all other $h\ge g$ sharing a prime with $g$, we have $\gcd(g,h)/h\le 1/\sqrt g$. It follows that
\[
 \sum_{h\ge g,\ h\ne g,\ (h,g)>1}\frac1{\operatorname{lcm}(g,h)}
             \ll_b\frac1g .
\]
This uses $\omega(g)\le\log_2 g$ and allows the labels in the sum to be composite.

If $Z$ counts the small generators dividing a random interval element, interval counts of multiples, (2) and the rounding estimate above give $\mathbb EZ\ge(1-o(1))s$ and $\mathbb EZ^2\ll_b s+s^2$. For coprime pairs the intersection modulus is the product. For the other pairs use the preceding estimate, and allow one rounding error per pair. Cauchy–Schwarz now gives $Y/M\gg_b s/(1+s)$, hence $s=o(1)$ and $Ms\ll_b Y$.

For $g\in G_0$, give preference to larger generators that share a prime with $g$. Let $F_g(t)$ count the positive integers through $t$ which avoid the moduli $h/\gcd(g,h)$ for these larger neighbors $h\in G_0$. Its density $v_g$ exists by periodicity. Inclusion–exclusion gives $F_g(t)=v_g t+O(E)$, also for a translated interval of real length $t$, where one can use a common
\[
                    E=2^{(b-1)\max_{g\in G_0}\omega(g)}=M^{o_b(1)} .
\]
Indeed $k!\le g$ if $k=\omega(g)$, giving $k=O(\log M/\log\log M)$. Use $E=1$ if $G_0$ is empty. Set $U=\sum_{g\in G_0}v_g/g$. At an integer $a$, count a generator $g\mid a$ if $a/g$ meets the exclusions for $g$. At least one generator is counted whenever any small generator divides $a$. Any two counted generators are coprime. The excess of that count over the union indicator is bounded by the number of unordered coprime generator pairs dividing $a$. Consequently
\[
                  Y\ge M U-O(Ms^2+m^2+mE)=M U-o_b(Ms). \tag{3}
\]
Here $mE/M\le sE/\sqrt M$. All error estimates involving $s$ can be read as zero when $G_0$ is empty.

## Inputs divisible by two coprime generators

Two small coprime generators contribute at most $Ms^2/2=o_b(Y)$ inputs. Two generators above $\sqrt M$ cannot have a common input if they are coprime. The composite generators above $\sqrt M$ have reciprocal sum $o_b(1)$, since each has a prime factor at most $\sqrt M$ and each such prime occurs at most $b$ times. Thus pairs with a small generator and a coprime large composite contribute $o_b(Ms)$.

It remains to consider an input divisible by a large prime $p>\sqrt M$ and some small generator. Every small generator dividing the input divides its quotient by $p$. Bounding the small union in that quotient by the sum of the counted generators above gives the upper bound
\[
                \sum_{g\in G_0}\ \sum_{\sqrt M<p\le M/g} F_g(M/(gp)).
\]
Choose $H=\exp(\log M/\sqrt{\log\log M})$, so $E/H\to0$. For $p\le M/(gH)$ the summand is at most $(v_g+E/H)M/(gp)$. The full prime reciprocal sum from $\sqrt M$ through $M$ is $\log2+o(1)$. For the remaining primes use $F_g(t)\le t$. Their reciprocal sum is $o(1)$ uniformly in $g$, by Mertens' estimate: the endpoints both lie between $\sqrt M$ and $M$ and their ratio is at most $H$. We obtain at most $(\log2) M U+o_b(Ms)$ inputs, hence at most $(\log2+o_b(1))Y$ by (3).

## Inputs requiring several overlapping generators

For every remaining interior input, take an inclusion-minimal subfamily $W$ of its dividing generators with gcd one. There is no coprime pair, so $W$ is a clique of size $k\ge3$ in the common-prime graph. Removing any one member leaves a common prime among the other $k-1$, hence $k\le b+1$. Write $g=\min W$ and $L=\operatorname{lcm}(W)$. At each prime at least one member is missing, giving $\prod_{h\in W}h\mid L^{k-1}$ and
\[
                   L/g\ge g^{1/(k-1)}\ge g^{1/b}.
\]
We need only $L\le M$. The number of possible $W$ with minimum $g$ is $O_b((1+\log g)^b)$, since the other at most $b$ members must be among the at most $(b-1)\omega(g)$ neighbors of $g$. Thus the witnesses with $g\le\sqrt M$ account for at most
\[
           O_b\!\left(M\sum_{g\in G_0}\frac{(1+\log g)^b}{g^{1+1/b}}\right)
                    =o_b(Ms)
\]
inputs. The minimum generator tends to infinity.

For witnesses with $g>\sqrt M$, put $r=L/g$. Every prime divisor of $g$ is at most $r$. Indeed some $h\in W$ omits that prime, so the prime divides $L/h\le L/g$. Also $r>M^{1/(2b)}$. Color the possible minimum labels so that labels of the same color are pairwise coprime. Greedy coloring needs $O_b(1+\log M)$ colors by the neighbor bound. Enumerate the witnesses at each minimum in any order, giving $O_b((1+\log M)^b)$ possible indices.

Fix a color, an index and a dyadic range $R\le r<2R$. The resulting labels $g_i$ are distinct and pairwise coprime. Each has a prime divisor at most $r_i<2R$, different for different labels. Thus there are at most $2R$ labels. Let $V$ be their total number of interval multiples counted with multiplicity and $l$ their number. Since $g_i r_i\le M$, each has at least $r_i\ge R$ interval multiples. Distinct pairs share at most one interval position, as $g_i g_j>M$. By Cauchy–Schwarz for the incidence counts, the union of their interval multiples has size at least $V^2/(V+l(l-1))\ge V/3$, since $l\le2R$ and $V\ge lR$. This union lies in $I\cap D$. The inputs associated with this batch therefore number at most
\[
          \sum_i\lfloor M/(g_i r_i)\rfloor\le V/R\le3Y/R .
\]
The sum of $1/R$ over the nonempty dyadic ranges is $O(M^{-1/(2b)})$. Even after summation over colors and indices these inputs contribute only $O_b(Y(1+\log M)^{b+1}M^{-1/(2b)})=o_b(Y)$. Together the three counts prove (1).

As a consequence, if $X\subseteq D^\circ\cap[1,M]$ and $Y<|X|=o(M)$, then deleting generators until every prime occurs at most $b$ times must delete generators dividing at least $(1-\log2-o_b(1))|X|$ members of $X$. Apply (1) to the retained subfamily. If a member of $X$ is divisible by no deleted generator, its original gcd-one certificate is retained. This consequence holds for each fixed $b$, independently of the choice of retained generators.

The finite valuation, witness-size, and singleton-intersection lemmas are in [GeneratorMultiplicity.lean](GeneratorMultiplicity.lean). The asymptotic estimates above are written proofs.

## Dependence on the interval count

For $0<\beta\le1$ fixed, also suppose $Y\le M^\beta$. The coefficient in (1) can be replaced by
\[
 c(\beta)=
 \begin{cases}
 0 & \beta\le 1/2,\\
 -\log(2(1-\beta)) & 1/2<\beta<3/4,\\
 \log 2 & \beta\ge3/4.
 \end{cases}
\]
Only the sum over large prime generators in the coprime-pair argument needs improvement. Each such prime $p>\sqrt M$ contributes $\binom {k_p}2$ pairs of occupied positions, where $k_p$ is its number of interval multiples. Distinct primes cannot contribute the same pair since their product exceeds every positive interval difference. Hence $\sum_p\binom {k_p}2\le\binom Y2$. For $\sqrt M<p\le Q\le M/2$ we have $k_p\ge\lfloor M/p\rfloor\ge2$, and so
\[
 \sum_{\substack{\sqrt M<p\le Q\\p\in G}}\frac1p
       \ll \frac{Q}{M^2}\sum_p\binom {k_p}2
       \ll QY^2/M^2 .
\]
If $\beta<3/4$, take $Q=M^{\min(1,2(1-\beta))-\delta}$ with any sufficiently small fixed $\delta>0$. The last bound tends to zero. The full reciprocal sum above $Q$ is $-\log(\min(1,2(1-\beta))-\delta)+o(1)$ by Mertens' theorem. Only actual prime generators are required in the preceding sum over $F_g$. Apply (3) and then let $\delta$ decrease to zero. This proves the stated coefficient, including the endpoint $\beta=1/2$.
