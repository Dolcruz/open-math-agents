# Covering all multiples of pairs of large primes

Fix $C\ge1$ and let $P$ be any subset of the primes in $(M^{1/3},C\sqrt M]$. Let $A\subseteq[1,M]$ consist of **all** numbers divisible by two distinct primes in $P$, and put $n=|A|$. For every interval $I$ of $M$ consecutive positive integers,

$$
                 \tau(A,I)\le 2n+O(M/\log M)
$$

as $M\to\infty$, uniformly over $P$ and the interval shift. The implied constant may depend on $C$. Here $\tau$ is the fewest interval entries whose product is divisible by $\prod A$. In particular, the bound is $(2+o(1))n$ whenever the reciprocal sum of $P$ is bounded away from zero. This includes the positive-density inputs exhibiting the excess obstruction in AdaptiveProfiles.md.

Write $r=\sum_{p\in P}1/p$. Mertens' estimate gives $r\le\log(3/2)+o(1)<1$. No input can contain three prime factors from $P$, counted with multiplicity. The pair blocks in $A$ are therefore disjoint and

$$
 n=\sum_{p<q\text{ in }P}\left\lfloor\frac M{pq}\right\rfloor,
 \qquad 0\le Mr^2-2n\le M\sum_{p\in P}p^{-2}+|P|^2.
$$

For $b\in I$, let $X(b)$ count the primes in $P$ dividing $b$. Use fractional weight $w(b)=1-(1-r)^{X(b)}$. Its total cost is at most

$$
 r\sum_{p\in P}(M/p+1)\le Mr^2+r|P|
                      \le 2n+O(M/(\log M)^2).
$$

Here $|P|\ll\sqrt M/\log M$ and $\sum_{p\in P}p^{-2}\ll M^{-1/3}$. For $p\in P$ the weight is at least $r$ at every multiple of $p$. The input count $N_A(p)=\sum_{q\ne p}\lfloor M/(pq)\rfloor$ is at most $r\lfloor M/p\rfloor$. Higher powers of $p$ make no demand.

## Divisors outside the marked primes

Let $d$ be a prime power coprime to $P$, put $L=M/d$, and define $P_0=\{p\in P:p\le\sqrt L\}$, $u=\sum_{p\in P_0}1/p$ and $m=|P_0|$. An input from the $pq$ block can be divisible by $d$ only if $pq\le L$. Every such pair meets $P_0$. Counting all pairs that meet $P_0$ by their reciprocal products, and dropping the negative diagonal term, gives

$$
 N_A(d)\le L(ur-u^2/2).
$$

Let $X_0(b)$ count the primes of $P_0$ dividing $b$. The first two Bonferroni terms for independent marks, each with probability $r$, give the pointwise bound

$$
 w(b)\ge rX_0(b)-r^2\binom{X_0(b)}2.
$$

Sum this over interval multiples of $d$. Counts of multiples of $dp$ and $dpq$ give respectively

$$
 \sum X_0(b)\ge Lu-m,\qquad
 \sum\binom{X_0(b)}2\le Lu^2/2+\binom m2.
$$

Since $r^2\le1$, the sum of the weights covers $N_A(d)$ with a deficit at most $rm+r^2\binom m2$. Crucially the floor errors only count primes through $\sqrt{M/d}$; primes larger than this may still supply the other member of an input pair.

When $m=0$ there is no demand. Otherwise $L\ge M^{2/3}$, so $m\ll\sqrt L/\log M$. The loss in this layer is at most $O(L/(\log M)^2)$. Sum its ceiling over the prime powers $d\le M$. The reciprocal sum is $O(\log\log M)$ and the number of powers is $O(M/\log M)$, giving total integer loss $O(M/\log M)$.

Fractional rounding across all prime-power layers costs at most the number of layers plus one. Add one unused multiple per remaining missing occurrence. The full interval has at least the corresponding prefix count, so the repairs exist and give the claimed bound. The weight inequalities, the first- and second-moment comparison, and the rounding-with-loss theorem are kernel-checked in MarkedPairs.lean. The identification and summation of the number-theoretic layers above are written proofs.

For the original interval length $m=\max A$, observe that $m>M/2$ whenever $A$ is nonempty. Indeed the largest multiple through $M$ of any contributing pair product exceeds $M/2$. The same set $A$ is obtained by stopping at $m$. Its marked primes lie in $(m^{1/3},C\sqrt{2m}]$, so applying the theorem at $m$ proves the bound for every interval of exactly the length asked for by Erdős and Surányi.

## Arbitrarily many groups of primes

The estimate also holds for **every partition** $P=\bigsqcup_i P_i$ when an input qualifies precisely if it is divisible by two distinct primes in the same group. Let $r_i=\sum_{p\in P_i}1/p$. Mark each divisor from $P_i$ independently with probability $r_i$, giving host weight $1-\prod_i(1-r_i)^{X_i(b)}$. The total weight is at most $M\sum_i r_i^2+|P|$, while disjointness of the input pair blocks gives $M\sum_i r_i^2=2n+O(M/\log^2 M)$. A marked-prime demand is covered by the rate of its own group.

For a coprime layer $d$, let $u_i$ be the reciprocal mass of group $i$ through $\sqrt L$, and $s=\sum_i r_i u_i$. Counting eligible pairs inside each group bounds the demand by $L(s-\tfrac12\sum_i u_i^2)$. The two Bonferroni terms for the small-side marks supply at least $L(s-s^2/2)-O(m+m^2)$, where $m$ still counts all marked primes through $\sqrt L$. Cauchy–Schwarz gives

$$
 s^2\le\Bigl(\sum_i r_i^2\Bigr)\Bigl(\sum_i u_i^2\Bigr)
     \le \Bigl(\sum_i r_i\Bigr)^2\sum_i u_i^2\le\sum_i u_i^2.
$$

This pays the full main term at every layer. Summing the same errors and rounding proves $2n+O(M/\log M)$ independently of the number of groups. The relative conclusion is $(2+o(1))n$ whenever $n\log M/M\to\infty$.
