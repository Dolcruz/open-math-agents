# Matching prescribed prime factors in interval product covers

Let $A$ be a set of $n$ distinct positive integers at most $M$, and let $I$ be any interval of $M$ consecutive positive integers. Write $N_A(d)$ for the number of inputs divisible by $d$ and $\tau(A,I)$ for the least number of interval elements whose product is divisible by $\prod A$. Put

$$
 e_p=\max_{j\ge1}\bigl(N_A(p^j)-\lfloor n/p^j\rfloor\bigr)_+,
 \qquad
 V(S)=\sum_{p\le n,\ p\notin S}e_p+
       \sum_{n<p\le M,\ p\notin S}N_A(p).
$$

**Theorem 1.** Fix $R\ge1$. If $M\le n^R$ and $S$ is any set of $s=o(\log n)$ primes, then

$$
                  \tau(A,I)\le n+V(S)+o(n).
$$

The primes can depend on the entire input. The error is uniform if $s$ is bounded by any prescribed function $o(\log n)$. In particular, the theorem gives the conjectured asymptotic upper bound whenever $V(S)\le n+o(n)$, with no restriction on the demands at the primes in $S$.

**Theorem 2.** Suppose $M=O(n)$. The same conclusion holds with $S$ consisting of all primes up to

$$
 y=\exp\!\left(\frac{\log M}{(\log\log M)^4}\right).
$$

Thus a positive linear failure of the conjectured bound in this range requires positive linear excess beyond the available budget even after all of these small primes have been removed from the estimate.

## Matching exact prime factors

The $S$-part of a positive integer is the largest divisor all of whose prime divisors belong to $S$. Consider the $K$ distinct $S$-parts $d$ among the inputs. For each $d$ select, in increasing order in $I$, as many hosts with $S$-part exactly $d$ as there are such inputs, or the whole available class if there are fewer. Each selected class consists precisely of the elements of that class in some prefix $J_d$ of $I$, allowing the empty prefix. Write $C$ for their union and $L=n-|C|$. The $L$ omitted input terms can be designated by matching the selected and input members of each class arbitrarily.

In an interval $J$, the count $H_d(J)$ in one class is the inclusion–exclusion sum of counts of multiples of $de$, where $e$ runs through squarefree products of primes in $S$. Indeed, a multiple of $d$ has the required part exactly when its quotient is coprime to every prime of $S$. Counts of multiples of a fixed integer differ by at most one between equal-length intervals. Therefore $L\le F:=2^sK$.

For $h$ coprime to all primes in $S$, let $H_d(J;h)$ also require divisibility by $h$. Then $|H_d(J;h)-H_d(J)/h|\le2^s$. In each inclusion–exclusion term the quotients of the multiples of $de$ form a consecutive interval, and $h$ is coprime to $de$. Apply this estimate to $J_d$ and sum over the classes to get

$$
                 N_C(h)\ge n/h-L/h-F.
$$

Pad $C$ to size $n$ with arbitrary unused hosts. For any prescribed prime, its maximum layer deficit is at most the number of omitted inputs divisible by it. Outside $S$, a prime $p\le n$ has maximum deficit at most $e_p+\min(2F,\lfloor n/p\rfloor)$. For a prime $p>n$ it is at most $N_A(p)$. For each prime independently, adding an unused multiple of the highest deficient power reduces every positive layer deficit by one. The operation is feasible because the entire interval contains at least $\lfloor M/h\rfloor$ multiples at every layer $h$. Taking the union of the additions establishes the finite estimate

$$
 \tau(A,I)\le n+V(S)+sF+
       \sum_{p\le n}\min(2F,\lfloor n/p\rfloor).
$$

Every input profile has total exponent at most $\lfloor\log_2 M\rfloor$. Consequently $K\le\binom{\lfloor\log_2 M\rfloor+s}{s}$. For $M\le n^R$ and $s=o(\log n)$ the standard binomial bound gives $F=n^{o(1)}$. For fixed $0<\delta<1$, primes through $n^{1-\delta}$ contribute at most $2F n^{1-\delta}=o(n)$ to the displayed sum. The remainder is at most $n(-\log(1-\delta)+o(1))$ by Mertens' prime reciprocal sum. Letting $\delta$ tend to zero proves Theorem 1.

## Simultaneous treatment of all primes through the cutoff

Write $u=\log\log M$, $D=M^{1/u}$, and $S=\{p:p\le y\}$. Discard for the moment the input terms with $S$-part greater than $D$. Their number is at most

$$
 M D^{-\theta}\prod_{p\le y}(1-p^{-1+\theta})^{-1},
 \qquad \theta=1/\log y,
$$

by summing $M/d$ over smooth $d>D$. Here $D^{-\theta}=\exp(-u^3)$ and the product is $\exp(O(u))$. For the latter bound, $p^\theta\le e$, the finitely many primes below 7 contribute a bounded factor for large $M$, and $\sum_{p\le y}1/p=O(u)$. In particular the discarded count is $o(n/(\log M)^3)$.

We give uniform estimates for the retained classes that do not require a full inclusion–exclusion expansion. Let $k$ be the least even integer at least $100u$. The two consecutive Bonferroni truncations at $k-1$ and $k$ bound the number of quotients with no prime factor in $S$. With $\rho=\prod_{p\le y}(1-1/p)$ they imply, for $h$ coprime to $S$ (including $h=1$),

$$
 \left|H_d(J;h)-\frac{|J|\rho}{dh}\right|
 \le \epsilon\frac{|J|}{dh}+E,
 \quad \epsilon=(\log M)^{-100},\quad E=(1+y)^{k+1}.
$$

Each retained count of multiples differs from $|J|/(dhe)$ by at most one. There are at most $E$ terms. The two corresponding main terms differ by at most $(\sum_{p\le y}1/p)^k/k!$ after normalization. By Mertens their numerator uses a reciprocal sum at most $2u$ for large $M$, so this difference is at most $(2eu/k)^k\le\epsilon$. The independent product $\rho$ is between the same two truncations.

Match each retained class as before. Differences between available counts in the prefix and the target interval now yield

$$
 L\le o(n/(\log M)^3)+2\epsilon M(1+\log D)+2DE
      =o(n/(\log M)^2).
$$

Here $L$ includes the discarded inputs, and $DE=M^{1/u+O(1/u^3)}$. For primes in $S$, the sum of the maximum deficits is at most $L\log_2 M=o(n)$, by charging each unmatched input only for its distinct primes. For the other primes, subtract the estimates for $H_d(J_d;h)$ and $H_d(J_d)/h$ and sum to obtain

$$
 N_C(h)\ge n/h-A_0/h-2DE,\qquad
 A_0=L+2\epsilon M(1+\log D)=o(n/(\log M)^2).
$$

Pad to $n$ hosts again. For $p\le z=M^{1-3/u}$ outside $S$, the additional cost over $e_p$ is at most $A_0/p+2DE$ (rounding this bound up costs at most one per prime). Summing gives $o(n)$, since $zDE=o(M)$, $\pi(z)=o(n)$ and $M=O(n)$. In the tail $z<p\le n$ the additional cost is at most $\lfloor n/p\rfloor$ even if the template contributes nothing. Its sum is $o(n)$ because $\log z/\log n\to1$. This proves Theorem 2.

AdaptiveProfiles.lean verifies the finite inclusion–exclusion discrepancy lemma and the conversion of matched layer counts into an integral cover. The selection of the profile prefixes and the asymptotic estimates in both theorems are written arguments.

## A family with excess on polynomially large primes

Fix $1/3<a<b<1/2$ and let $P$ consist of the primes in $(M^a,M^b]$. Take all inputs in $[1,M]$ divisible by two distinct primes in $P$. No input has three such factors, even counting repetitions once two distinct primes are present. The blocks of multiples of distinct pair products are disjoint. With $\lambda=\log(b/a)$,

$$
 n=\sum_{p<q\text{ in }P}\lfloor M/(pq)\rfloor
    =(\lambda^2/2+o(1))M.
$$

Indeed $|P|^2=o(M)$, $\sum_{p\in P}1/p\to\lambda$, and $\sum_{p\in P}1/p^2=o(1)$. For $h$ coprime to $P$, $N_A(h)=\sum_{p<q}\lfloor\lfloor M/(pq)\rfloor/h\rfloor\le\lfloor n/h\rfloor$. In contrast, $\sum_{p\in P}N_A(p)=2n$ and hence $\sum_{p\in P}e_p\ge(2-\lambda-o(1))n$. Removing any $M^{o(1)}$ designated primes changes this sum by at most $M^{1-a+o(1)}=o(n)$. This example prevents the residual estimate $V(S)\le n+o(n)$ from holding universally for the two constructions above. It gives no lower bound exceeding $2n$ on the actual cover. If a literal maximum equal to the interval length is desired, adjoining $M$ changes the input size by at most one and preserves the obstruction.
