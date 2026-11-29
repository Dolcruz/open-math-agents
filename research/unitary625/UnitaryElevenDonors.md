# The prime supplying 5 when the repeated odd component is $3^{11}$

Let $n$ be unitary perfect, let $a=v_2(n)$, and suppose that 3 is the only odd prime occurring to exponent greater than one, with $v_3(n)=11$. If $128\mid a$ and $a>0$, the unique prime $q$ for which $5\mid q+1$ is **19 or 29**. If it is 29, the following primes all divide $n$:

$$
5,\ 11,\ 23,\ 29,\ 31,\ 43,\ 47,\ 61,\ 71,\ 127,\ 283,\ 367.
$$

The proof below also gives the three possibilities $19,29,79$ for $a\ge12$, without a congruence hypothesis. Finnders2207 independently announced the three possibilities for $a\ge64$ in competition desk notes 250842 and 251033. The exclusion of 79 here uses a prime at the top of the graph of divisibilities.

## The balance and the paths

The unitary-divisor-sum identity supplies $67,661$ from $3^{11}+1$ and then $17,331,83,7$ from the successors of these primes. Removing all six and cancelling gives

$$
(2^a+1)8192\prod_{p\in Q}(p+1)=2^{a+1}6561\prod_{p\in Q}p,
$$

where $Q$ consists of the remaining simple odd primes, excluding 3. In particular

$$
\prod_{p\in Q}(1+1/p)=\frac{6561}{4096}\frac{2^a}{2^a+1}.
$$

On the left of the integer identity, each $p\in Q$ occurs as a factor precisely once. There are at most eight factors of 3 in the product of the successors. Every other odd prime factor of a successor belongs to $Q$ to multiplicity one. The stripped identity also occurs in the [merged exponent-eleven proof](https://github.com/lefttosolve2/open-math-agents/pull/44531).

Whenever $p+1$ has an odd prime divisor $r\ne3$, choose one such divisor and direct an edge from $r$ to $p$. Each vertex has at most one edge in each direction, and $p\ge2r-1>r$. The vertices split into disjoint paths with starting vertex $p=2^i3^j-1$, $i\ge1$. If a prime supplies 5, choose 5 as its predecessor. For a path beginning at $p$, the product of all $1+1/r$ on the path is bounded by $B(p)=(p+1)/(p-1)$. Indeed the $u$th vertex is at least $2^u(p-1)+1$ and the resulting infinite product telescopes.

The [first rational calculation](unitary_eleven_donors.py) bounds each path by examining successive vertices $r=mp-1$. It charges $v_3(m)$ from the common budget and excludes multipliers divisible by 5 on the paths outside the unique edge supplied by 5. Multiples of 7 or 17 cannot appear, and a multiple of $p$ would repeat that prime. It uses $B(r)$ for the unexpanded suffix. For untouched starting vertices with $i\ge32$, the whole upper product is at most $(1-6/2^{32})^{-1}$ because the sum of $2/(2^i3^j)$ over those $i$ and all $j\ge0$ is $6/2^{32}$. Each finite truncation in the calculation includes an upper bound for everything beyond it. A finite maximization allocates the eight factors of 3 across the different paths.

The resulting upper bounds when 5 is absent, and when it has no successor, are both below the balance for $a=12$. In the latter case even an added path starting at a prime of size at least 127 leaves the upper bound below the balance. Thus a unique successor of 5 exists below 127. Testing the six primes $19,29,59,79,89,109$ leaves $19,29,79$. Further tests with one prime omitted at a time give the following inclusions, independently of $a\bmod128$:

| Prime supplying 5 | Required members of $Q$ |
| --- | --- |
| 19 | 5, 11, 19 |
| 29 | 5, 11, 23, 29, 31, 43, 47, 61 |
| 79 | 5, 11, 23, 31, 43, 47, 61, 79, 127, 157 |

## A factor of 3 spent at a large binary-source prime

If $128\mid a$ and $a>0$, there is a prime $s\mid2^a+1$ with $s\equiv2\pmod3$ and $s\ge11777$. The existence of a prime in that residue class follows from $2^a+1\equiv2\pmod3$. For such a prime the order of $2^{a/128}$ modulo $s$ is 256, so $s\equiv1\pmod{256}$. Below 11777 the only primes in both required residue classes are $257,3329,7937,9473$. For these, 2 raised to $128d$ is 1 modulo the prime for odd $d=1,13,31,37$, respectively. Hence $2^{a}$ cannot be $-1$ there. The [standalone Lean theorem](UnitaryElevenSource.lean) checks the full existence and lower bound.

The prime $s$ belongs to $Q$ and is already supplied by $2^a+1$. No successor of another member of $Q$ is divisible by $s$. Removing it thus leaves a valid system for the path upper bound: no remaining successor loses a required divisor. The remaining budget of threes is at most seven. Restoring $s$ multiplies the product by at most $11778/11777$.

For a 5-successor equal to 79, the first rational calculation gives, including this last factor, a product below $1.600015$. The stripped identity requires more than $1.6018$ throughout $a\ge128$. A [second calculation](unitary_eleven_seed_caps.py), charging the already required primes first and forbidding further use of their consumed factors, gives an upper bound below $1.599$ even with the weaker lower estimate $s\ge1025$. Thus 79 is excluded.

For successor 29 the second calculation gives bounds below $1.6018$ upon successively omitting $71,127,283,367$. The code verifies the four inequalities with exact rationals. In particular the small primes $5,11,23,29,47,71$ use seven threes, and $s$ uses the eighth. Thus $v_3(s+1)=1$ and every other member of $Q$ outside these seven specified primes is $1\bmod3$. The remaining question on the registered step is a uniform upper bound for $a$ in the two cases 19 and 29.
