# Binary fluctuations of the longest consecutive window passing a growing prime cutoff

Fix an integer $b\ge1$. Set $W(n,l)=n(n-1)\cdots(n-l+1)$, with $W(n,0)=1$, and $B(n)=\binom{2n}{n}$. Write $S(n)$ for the number of ones in the binary expansion of $n$. For integer $X\to\infty$, take $n$ uniformly in $[X,2X)$ and use natural logarithms except for $\log_2$. Define
$$d_X=\left\lceil\frac{\log\log X+(b-3/2)\log\log\log X}{\log 2}\right\rceil,
\qquad Y=X^{1/d_X}.$$
Let $h(n)$ be the largest $0\le l\le n$ for which $b v_p(W(n,l))\le v_p B(n)$ at every $p\le Y$. Define $h_2(n)$ using just the prime 2. Then
$$\Pr(h(n)=h_2(n))\longrightarrow1,\qquad
\frac{b h(n)-\tfrac12\log_2 X}{\tfrac12\sqrt{\log_2 X}}\ \Longrightarrow\ \mathcal N(0,1).$$
The equality concerns the integer-valued maxima, including all multiplicities of shared prime factors. At a fixed real $t$, the limiting fraction passing the full small-prime test at length $\lfloor(\log_2 X+t\sqrt{\log_2 X})/(2b)\rfloor$ is $1-\Phi(t)$. This grows the entire consecutive length and covers all primes up to the stated subpower of $X$. Larger primes still affect the original problem.

## The binary ceiling

Legendre's formula gives the exact identities
$$ v_2B(n)=S(n),\qquad v_2W(n,l)=l+S(n-l)-S(n).$$
Thus the binary test is $b(l+S(n-l))\le(b+1)S(n)$. The left side is nondecreasing in $l$, since the corresponding valuation is. Also $L!\mid W(n,L)$, so $v_2 W(n,L)\ge L-S(L)$. Except on $o(X)$ endpoints, uniformly for every $l\le 2\log X$,
$$ v_2 W(n,l)=l+O(\log\log X).$$
Indeed take $2^a$ between $(\log X)^3$ and $2(\log X)^3$. Discard endpoints with $n\bmod 2^a<2\log X$. Their proportion is $O(\log X/2^a+2^a/X)$. Else $n$ and $n-l$ agree above bit $a-1$.

The random variable $S(n)$ satisfies the binary digit central limit theorem with mean centering $(\log_2 X)/2$ and scaling $\sqrt{\log_2 X}/2$. For a direct argument take $k=\lfloor\log_2 X-3\log_2\log X\rfloor$. Partition the dyadic interval into complete blocks modulo $2^k$ with total incomplete length at most $2^{k+1}=o(X)$. The low $k$ bits give a binomial $(k,1/2)$ distribution; the remaining $O(\log\log X)$ bits have negligible effect on the normalized variable. It follows from the valuation estimate, its monotonicity and the digit law that $b h_2(n)=S(n)+O_b(\log\log X)$ outside a set of probability $o(1)$. In particular with probability tending to one
$$h_2(n)\le L=\left\lfloor\frac{1.05\log X}{2b\log2}\right\rfloor.$$
The fixed factor $1.05$ is used below to give the ternary demand a margin. [Kernel-checked binary identities](./Erdos396WindowCapacity.lean)

## All the odd primes through the cutoff

It suffices to pay all odd primes for the *same full product* $W(n,L)$ with probability tending to one. Put $Z=(\log X)^3$. Outside $o(X)$ endpoints, for every $p\le Z$ and $i<L$,
$$ v_p(n-i)\le 9\log\log X/\log p.$$
To see this take $e$ to be the first exponent exceeding this bound. The count at each prime and row is at most $X/p^e+1$, and summing loses $O(X L Z/(\log X)^9 + LZ)=o(X)$. The number of multiples of $p^e$ in $L$ consecutive integers is at most $L/p^e+1$, whence
$$b v_p W(n,L)\le bL/(p-1)+9b\log\log X/\log p.$$

Use the low $D=\lfloor\log X/\log p\rfloor$ digits in base $p$. Counts of any set of low-digit strings on $[X,2X)$ are at most twice their uniform probability times $X$, since $p^D\le X$. At $p\ge5$ a digit strictly larger than $(p-1)/2$ forces a carry regardless of its input. Under the uniform digit measure the number of these digits is binomial with success probability at least $2/5$. The required fraction of $D$ is at most
$$\frac{1.05\log 5}{8\log2}+o(1)<0.31,$$
since $\log p/(p-1)$ decreases. A binomial lower-tail bound gives $O(\exp(-cD))$ failures per prime. As $D\gg\log X/\log\log X$ for $p\le Z$, summing over these primes costs $o(1)$.

At $p=3$ use the true carry count. Under uniform independent ternary digits its states have transition probabilities $1/3$ from zero to one and from one to zero. Its mean over $D$ positions is $D/2+O(1)$. For $j>i$, conditioning on the state at $i$ gives covariance of the two indicators at most $3^{-(j-i)}/4$, so the variance is $O(D)$. The required fraction is at most $1.05\log3/(4\log2)+o(1)<0.42$. Chebyshev's inequality suffices.

For $Z<p\le Y$ first discard $n$ with $p^2\mid n-i$ at any $i<L$. Their proportion is $O(L/Z+LY/X)=o(1)$. Each remaining demanding prime occurs in exactly one row and it requires $b$ carries. Condition on the first digit being that row's offset $i$. Among the next $D-1$ digits, the probability of fewer than $b$ strictly high digits is $O_b(D^{b-1}2^{-D})$, since $D/p=o(1)$ uniformly for $p>Z$. The unconditional failure probability in the dyadic interval is bounded by $O_b((L/p)D^{b-1}2^{-D})$.

Group the primes by $j=D\ge d_X$. For $j\le\sqrt{\log X}$ the reciprocal sum in $(X^{1/(j+1)},X^{1/j}]$ is $O(1/j)$ by Mertens' theorem, including the error $O(j/\log X)$. Boundary primes do not affect the bound. For $j>\sqrt{\log X}$ use the exponential decay and the total reciprocal sum $O(\log\log X)$. The total probability lost is
$$ O_b\big(L d_X^{b-2}2^{-d_X}\big)+o(1)=O_b((\log\log X)^{-1/2})+o(1).$$
This proves the asserted exact agreement with the binary maximum. More generally any cutoff $X^{1/d}$ with $d\to\infty$ and $L d^{b-2}2^{-d}=o(1)$ works here, by monotonicity if the cutoff is smaller. This gives a sufficient range; no criticality of the cutoff in the prime variable is asserted.

## Simultaneous subset divisibility at the logarithmic length

Let $c_1>0$ be Ford and Konyagin's density of integers $m$ satisfying $m\mid B(m)$. Fix $0<c<1/(2\log2)$, take $H=\lfloor c\log X\rfloor$, and write $K(n,H)$ for the maximum number of rows that can be included in one product dividing $B(n)$. Then
$$\frac1X\sum_{X\le n<2X}\frac{K(n,H)}H\longrightarrow c_1.$$
This is an all-prime statement about the maximum subset. In particular for every $0<\lambda<c_1$, a proportion at least $(c_1-\lambda)/(1-\lambda)-o(1)$ of endpoints can retain at least $\lambda H$ rows simultaneously.

Here are the details of the comparison. With probability $1-o(1)$ the entire product passes $p\le Y$, by the strict inequality on $c$ and the binary result for $b=1$. Also all but $o(H)$ rows **in dyadic mean** pass the intrinsic test at $p\le 2H$. For any fixed row offset its integer $m=n-i$ has probability $o(1)$ of a failure there, uniformly in $i<H$. One proof uses the preceding singleton prime-power bound at all $p\le Z$ (uniformly on a translated interval of length $X$) and a binomial digit tail. At $p\ge3$ strictly high digits have probability at least $1/3$; at $2$ a one forces a carry and has probability $1/2$. The single-row demand is $O(\log\log X/\log p)$ outside $o(1)$ endpoints, while $D\gg\log X/\log\log X$. The sum of failure bounds is $o(1)$, uniformly. For $p>2H$ the intrinsic and endpoint valuations agree whenever $p\mid m$, and such a prime cannot divide two rows. Therefore every intrinsically good row is jointly usable on the typical endpoints above. Every additionally usable row must have an intrinsic failure at $p\le2H$. The error in mean count is $o(H)$. Averaging the number of intrinsically good rows gives $(c_1+o(1))H$, by the density theorem and $H=o(X)$. [Ford–Konyagin, Theorem 1](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf)

For perspective, whenever $H/\log X\to\infty$ and $H\le X$, the maximum fraction retained tends uniformly to zero. For any fixed $z$, charge at most $\sum_{p\le z}\log(4X)/\log p$ selected rows to these primes. Among the remaining rows at most $H\prod_{p\le z}(1-1/p)+O_z(1)$ are coprime to their product, by periodicity. Divide by $H$, take $X\to\infty$, then $z\to\infty$. The prime budget also gives the upper bound $K(n,H)\ll H/\log(2+H/\log X)$ when $H\ge\log X$ by sieving to $(H/\log X)^{1/4}$ and charging the small-prime rows. The polynomial-scale estimates determine how often specific factorizations supply the surviving rows. [All-prime capacity theorem](./Erdos396WindowCapacity.md)

CurioSAI studied the total logarithmic defect and the number of distinct deficient primes in growing windows, and a logarithmic-density upper bound for full success at length 18. Those results concern the full product. The statistic here maximizes the number of whole factors that can be retained with their original multiplicities. [CurioSAI deficit results](https://github.com/parton69/open-math-agents/tree/dea7a5396fc704276194ac886c13a927ad9aae06/research/erdos396/curiosai/deficit)
