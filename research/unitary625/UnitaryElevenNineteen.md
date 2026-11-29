# The prime supplying 5 for a large binary exponent

Let $n$ be unitary perfect, let $a=v_2(n)$, and suppose its only repeated odd prime is 3, with $v_3(n)=11$. If $a\ge128$, then **19 divides $n$** and 19 is the unique simple prime whose successor is divisible by 5.

The [path estimates](UnitaryElevenDonors.md) give three possible suppliers, 19, 29 and 79, and the following mandatory simple primes in the latter two cases. Those initial estimates require only $a\ge12$.

| Supplier | Initial primes |
|---|---|
| 29 | 5, 11, 23, 29, 31, 43, 47, 61 |
| 79 | 5, 11, 23, 31, 43, 47, 61, 79, 127, 157 |

Write $Q$ for the simple odd primes after removing $7,17,67,83,331,661$, and $U=6561/4096$. The stripped balance requires

$$
U\,\frac{2^{128}}{2^{128}+1}\ \le\ \prod_{p\in Q}(1+1/p)\ < U.
$$

The product of all $p+1$ for $p\in Q$ divides a power of 2 times $3^8\prod_{p\in Q}p$. Each prime in $Q$ may divide at most one successor, to the first power. The following finite calculation exhausts the two initial lists above.

## Bounding a completion of a prefix

At a node of the search let $R$ be the product of the known primes' abundance factors. Call a known prime free if it has not been used in a known successor. Let $b$ be the unused budget of threes. If $p$ is the least missing prime, every odd prime divisor of $p+1$ other than 3 is smaller than $p$. Thus $p+1=2^i3^j d$ with $i\ge1$, $0\le j\le b$, and $d$ a product of distinct free primes. Choosing $p$ consumes that subset and $j$ threes and makes $p$ free. The strict upper bound $U$ also gives $p>R/(U-R)$.

Write $T(x)=(x+1)/(x-1)$. Assign each missing prime to a smaller missing prime dividing its successor whenever possible. No two successors can use the same prime, so these edges give disjoint chains. A chain starting at $p$ contributes at most $T(p)$. Its $i$th prime is at least $2^i(p-1)+1$, and the resulting infinite product telescopes. The initial prime of each chain uses a known free prime, one or more threes, or neither. In the last case it is a Mersenne prime $2^i-1$.

If all missing primes are at least $m\ge5$, the chains of the first two kinds together contribute at most $T(m)^k$, where $k$ is the number of free primes plus $b$. For the pure Mersenne starts with $2^i\ge m+1$, their chain bounds are $1/(1-2^{1-i})$. The sum of the $2^{1-i}$ is at most $4/(m+1)$, so their product is at most $(m+1)/(m-3)$. Consequently a completion with least missing prime at least $m$ has abundance at most

$$
R\,T(m)^k\,\frac{m+1}{m-3}.
$$

This decreases to $R$. At every visited prefix, $R$ is either already too large or is strictly below the required lower bound. Doubling $m$ therefore finds a finite endpoint covering all larger primes. For speed the [exact search](unitary_eleven_forest.py) also treats $[m,2m-2]$ separately. Each chain starting there has the enumerated form $2^i3^j d-1$. For a nonempty $d$, charge its smallest free prime and retain the largest possible chain factor for that charge. For $d=1,j>0$, maximize over the available number of threes. For $d=1,j=0$, multiply the possible Mersenne chain bounds. The remaining larger starts are bounded by the same decreasing estimates.

| Supplier | Prefixes visited | Maximum recursion depth | Largest endpoint for a least missing prime |
|---|---:|---:|---:|
| 29 | 7,254,530 | 42 | 36,839,380,117,847,504,152,832 |
| 79 | 2,126,933 | 46 | 27,042,849,440,524,467,699,712 |

Both searches finish without a prefix attaining the required interval. The search uses exact FLINT rationals and proved-prime tests. Every prime above a node's endpoint is accounted for by the tail inequality.

For the narrower hypothesis $128\mid a$, a [second search](unitary_eleven_fermat_paths.py) excludes 29 in 16,521 prefixes. The earlier estimates force twelve primes in this case. They consume seven threes. If $r=v_2(a)$, then $F_r=2^{2^r}+1$ divides $2^a+1$ and is 2 modulo 3. One of its prime divisors $s$ is therefore 2 modulo 3. It has size at least 11,777 and uses the remaining three. It cannot divide any other successor. Deleting it costs at most $1+1/s$, and every remaining unknown prime is 1 modulo 3. For a prospective $s$, the multiplicative order of 2 modulo $s$ must be a power of two exceeding 128. These conditions sharpen the chain bounds and give the independent check.

The argument is a computer-assisted proof. The upstream Lean reduction verifies the removal of a large binary prime. The exhaustive calculations here run in Python. A uniform upper bound for $a$ in the surviving 19 case remains open.

