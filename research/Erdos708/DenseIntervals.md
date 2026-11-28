# A dense range for the Erdős–Surányi interval product problem

Let $A\subseteq\{1,\ldots,M\}$ have $n$ distinct elements. For each interval $I$ of $M$ consecutive positive integers, let $\tau(A,I)$ be the least size of a subset whose product is divisible by $\prod_{a\in A}a$.

**Theorem.** For every fixed $c<1260/629$, all sufficiently large $n$ satisfy
$$
 M\le cn \quad\Longrightarrow\quad \tau(A,I)\le2n .
$$
At $M/n\le 1260/629+o(1)$, the conclusion is $\tau(A,I)\le 2n+o(n)$. Both bounds are uniform over the inputs and interval shifts. In particular $c=2.0031$ gives the exact $2n$ conclusion.

Erdős asked for the asymptotic bound with unrestricted $M$. Qingzhen Hu obtained the dense range $M\le2.0001n$. We adapt the union estimate in Hu's Lemma 1.1 to prime powers, count triples at seven factor sizes, and apply the estimate directly to divisibility requirements close to saturation. [Erdős, 1992, p. 35](https://hrj.episciences.org/125/pdf) · [Hu, Theorem 1 and Lemma 1.1](https://aixiv.science/abs/aixiv.261127.000002)

## A finite covering inequality

Write $D$ for the set of prime powers $p^j\le M$, $j\ge1$, and $N_A(d)$ for the number of input multiples of $d$. Fix $0<t<1$. Call $d\in D$ heavy if $N_A(d)>(1-t)\lfloor M/d\rfloor$. Let $H$ consist of the heavy powers minimal under divisibility. They are pairwise coprime, and every heavy power has a divisor in $H$.

Give each interval element a weight of one if it is a multiple of some $h\in H$, and $1-t$ otherwise. At each heavy $d$, the total weight on multiples of $d$ is at least $\lfloor M/d\rfloor$. At every other $d\in D$, the weight is at least $(1-t)\lfloor M/d\rfloor$. Thus all $N_A(d)$ demands are covered fractionally. Since at most $\lfloor M/h\rfloor+1$ interval elements are multiples of $h$, the fractional cost is at most
$$
 M-t\left(M-\sum_{h\in H}(\lfloor M/h\rfloor+1)\right).
$$

Preserve the $|D|$ coverage sums and the total cost. If more than $|D|+1$ coordinates are strictly fractional, their constraint columns are linearly dependent. Move the coordinates along a nonzero dependence until one reaches zero or one. Repetition gives at most $|D|+1$ fractional coordinates. Rounding each up preserves all lower bounds. Summing the layer counts $N_A(p^j)$ over $j$ proves the required product divisibility. Consequently
$$
 \tau(A,I)\le M-t\left(M-\sum_{h\in H}(\lfloor M/h\rfloor+1)\right)+|D|+1. \tag{1}
$$
The Lean theorem DenseIntervalCover.heavy_cover proves (1) for arbitrary $M,A,I$ and rational $0\le t\le1$. DenseIntervalCover.minimal_coprime proves the coprimality assertion.

## Reciprocal mass of the heavy powers

Take $t=1/63$, assume $2n<M$, and put $S=\sum_{h\in H}1/h$. We show $S<0.9$ for all sufficiently large $M$, uniformly in $A$. The prime number theorem and the elementary count of proper powers give $|D|=o(M)$. All error terms below are uniform. For a uniform $a\in\{1,\ldots,M\}$, let $X$ count the members of $H$ dividing $a$. Coprimality and the floor bound give $\mathbb E X^2\le S+S^2$. Heaviness gives
$$
  (1-t)(S-|D|/M)\le\mathbb E[1_A X]
           \le\sqrt{(S+S^2)/2}.
$$
If $S\ge0.9$, take $M$ sufficiently large that $|D|/M\le0.0001$. The left side is at least $0.984 S$, implying $S\le 1/(2(0.984)^2-1)<1.07$.

Let $U=\mathbb P(X>0)$. At most $t\lfloor M/h\rfloor$ multiples of $h$ lie outside $A$. Hence $U\le n/M+t S<0.5+1.07/63<0.5171$.

## Intersections of multiples

Let $b=\sum_{h>\sqrt M}1/h$ and $T=\sum_{h\le\sqrt M}1/h^2$, taking both sums over $H$. Let $e_j$ sum the reciprocal products over unordered $j$-subsets of $H$ whose product is at most $M$. Fourth-order Bonferroni gives
$$
 U\ge S-\frac{S^2}{2}+\frac{b^2+T}{2}+e_3-e_4-o(1). \tag{2}
$$
Pairs of powers above $\sqrt M$ have empty intersection. Every other distinct pair has intersection proportion at most the reciprocal of its product. For the positive triple term, each admissible triple loses at most $1/M$ to the floor. The products are distinct integers with exactly three prime divisors, by pairwise coprimality and unique factorization. There are $o(M)$ such integers through $M$. To see the last assertion, count the divisibility indicators for a fixed finite set of primes with reciprocal sum $L>3$. On a full period their mean is $L$ and their variance is at most $L$ by the Chinese remainder theorem. The upper density of integers with at most three prime divisors is therefore at most $L/(L-3)^2$. The divergence of the prime reciprocal sum allows $L$ arbitrarily large. The fourth intersection term is at most $e_4$, and $4e_4\le S e_3$ by dropping one factor.

For $i=0,\ldots,6$, set $z_i=(6+i)/24$. Place each $h\le\sqrt M$ in the first bin with $h\le M^{z_i}$. Let $F$ be the sum of $1/(h_1h_2h_3)$ over ordered triples of these powers whose bin indices sum to at most six, allowing repetitions. Their products are at most $M$. The tuples with repeated entries have mass at most $3ST$, so $F\le 6e_3+3ST$. Since $S<1.07$, (2) implies
$$
 U\ge S-S^2/2+b^2/2+0.12F-o(1).
$$
Here $1-S/4\ge0.72$ and $0.36S\le1/2$, which absorb the repeated entries.

**Bin estimate.** We have $b^2/2+0.12F\ge0.02217$. For $b\ge0.22$, the first term suffices. Otherwise take $j=\lfloor100b\rfloor$, so $0\le j<22$. The reciprocal mass above $M^{z_i}$ through $\sqrt M$ is at most $\log(12/(6+i))+o(1)$ by Mertens' prime reciprocal sum. The proper prime powers contribute $o(1)$, since $\sum_p\sum_{k\ge2}p^{-k}$ converges. For all sufficiently large $M$, these six upper bounds are strictly below $u_i/1000$, where
$$
 (u_0,\ldots,u_6)=(694,539,406,288,183,88,0).
$$
The final tail is empty. Thus the cumulative mass through bin $i$ is at least $C_i/1000$, with $C_i=\max(0,890-10j-u_i)$. Set $w_i=C_i-C_{i-1}$, $C_{-1}=0$. Replacing the seven bin masses by $w_i/1000$ can only decrease $F$. Indeed, with two indices fixed the sum over the third is a prefix sum, and all weights are nonnegative. Replace the three coordinate measures one at a time.

The remaining finite check, with all entries integral, is
$$
 5{,}000{,}000\,j^2+
 12\sum_{i+k+l\le6} w_i w_k w_l\ \ge\ 2{,}217{,}000{,}000
 \qquad (0\le j<22).
$$
Dividing by $10^{11}$ proves the bin estimate. DenseIntervalCover.band_certificate verifies the 22 inequalities in Lean. The log caps are certified by DenseIntervalCover.band_tail_numbers, which uses the degree-ten positive Taylor lower bound for the exponential.

On $0.9\le S\le1.07$, $S-S^2/2\ge0.495$. We obtain $U\ge0.51717-o(1)>0.5171$, contradicting the upper bound. This proves $S<0.9$.

## Conclusion

In (1), $\sum_{h\in H}(\lfloor M/h\rfloor+1)\le MS+|D|$. Therefore $\tau(A,I)\le(629/630+o(1))M$ whenever $2n<M$. If $M\le2n$, taking the whole interval suffices since its product is a multiple of $M!$. For $2n<M\le cn$ with fixed $c<1260/629$, the strict margin absorbs the uniform $o(M)$ term. At the stated endpoint $M=O(n)$, so the error is $o(n)$.

## Periodic inputs in arbitrary shifts

Let $q\ge1$ and let $R$ consist of $K$ residue classes modulo $q$. If the inputs comprise all the integers in those classes through $M$, then
$$
  \tau(A,I)\le n+K(1+|D|).
$$
For fixed $K$ and bounded $M/n$, this is $n+o(n)$, uniformly in the offset and modulus.

Select the same classes in $I$, obtaining a set $C$. In any one class the counts in two length-$M$ intervals differ by at most one. Intersecting that class with the multiples of $d$ gives either the empty set or a single class modulo $\operatorname{lcm}(q,d)$. Hence $|C|\le n+K$ and $N_A(d)\le N_C(d)+K$ for each $d$. For each layer independently, add enough unselected multiples of $d$ to make up its deficit. The whole interval has at least $\lfloor M/d\rfloor$ such multiples. Taking the union of the additions costs at most the sum of the deficits, and the layer counts give product divisibility. DenseIntervalCover.periodic_cover verifies the finite bound in Lean.

## An obstruction at interval length three times the input size

Let $M=210k$, $k\ge1$, and select all numbers divisible by at least two of $2,3,5,7$. There are $n=70k$ inputs. The fractions of the multiples of these four primes selected in each period, in increasing order, are $19/35,23/35,5/7,11/15$. Give every host a baseline weight $\beta\in[0,1]$ and raise to one the weight of every multiple of a prime power whose demand fraction exceeds $\beta$, as in (1). From the four primes alone, the five successive lower bounds on the cost per period are
$$
 162+48\beta,\quad 114+96\beta,\quad 66+144\beta,\quad
 30+180\beta,\quad 210\beta.
$$
The smaller expression applies at each breakpoint. Every bound on its own range is at least 154. The construction therefore spends at least $154k>2n$ at every baseline, in every shift. The preceding periodic theorem gives the same inputs a cover of size $n+o(n)$. DenseIntervalCover.period_counts and DenseIntervalCover.period_obstruction verify the counts and all five inequalities.

## Arithmetic progressions of arbitrary step and size

**Theorem.** If the $n$ inputs form an arithmetic progression, then every interval of $M$ consecutive positive integers, with $M$ at least the largest input, has a cover of size at most $2n+\pi(n)$. The estimate is uniform in the first term, common difference and shift. In particular it gives $(2+o(1))n$ for all arithmetic progressions.

First divide the inputs by their common factor $g$ so that the initial term and step $q$ are coprime. The multiples of $g$ in the host interval contain a scaled interval of $\lfloor M/g\rfloor$ consecutive integers. A cover there lifts by multiplying its entries by $g$. If it has fewer than $n$ entries, enlarge it to $n$ before lifting, so that its product also supplies $g^n$.

For the primitive progression, each prime-power layer $d$ contains at most $\lfloor n/d\rfloor+1$ inputs. A prime dividing $q$ divides no input. For every other prime power the indices hitting that layer form one residue class modulo $d$. Take a block of $n$ consecutive hosts and, for each input, choose any host divisible by it. These choices use at most $2n$ positions. The block covers at least $\lfloor n/d\rfloor$ occurrences. When $d>n$, at most one input lies in the layer, and its chosen multiple covers it. For each prime $p\le n$ with a deficit, take the highest deficient power of $p$ and add one unused host divisible by it. Such a host exists because the whole interval has enough multiples. This corrects all deficient powers of that prime. Summing layers gives product divisibility. ProgressionCover.lean verifies the finite bound, including common-factor removal, in DenseIntervalCover.full_progression.

The same argument applies to any $n$ inputs satisfying $N_A(p^j)\le\lfloor t/p^j\rfloor+1$ for all prime powers, where $n\le t\le M$. It gives $n+t+\pi(t)$ hosts. In particular it covers subsets missing $o(n)$ terms of an arithmetic progression at the same asymptotic cost.

## A factorial and least-common-multiple criterion

For arbitrary nonempty $A$ and $2t\le M$, one can cover $t!\operatorname{lcm}(A)$ with at most $n+t+\pi(t)$ hosts. Thus if the input product divides $n!\operatorname{lcm}(A)$, the bound $2n+\pi(n)$ holds for every host interval. When $M<2n$, the whole interval suffices.

Take a block $C$ of $t$ consecutive hosts. In the next block of length $t$, for each prime $p\le t$ choose one multiple of its largest power at most $t$. Denote the augmented set by $T$. After deleting any one position from $T$, its product is still divisible by $t!$. Indeed, a deletion outside $C$ leaves the block intact. A deletion inside $C$ can lose one occurrence in any layer $p^j\le t$, and the second block restores at least one in every such layer. These are all the layers contributing to $t!$.

Adjoin one host divisible by each input $a$. Delete its chosen host temporarily. The other positions still supply $t!$, so the full product is a multiple of $t!a$ for every $a$. Dividing by $t!$ gives a common multiple of the inputs. Both the deletion theorem and the factorial–LCM conclusion are kernel-checked in FactorialCover.lean.
