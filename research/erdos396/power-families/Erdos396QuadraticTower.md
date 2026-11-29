# Irreducible shifts in quadratic constructions for Erdős 396

Let $F=q_1\circ q_2\circ H$ over $\mathbb Q$, where $q_1,q_2$ are quadratic and $H$ is any nonconstant polynomial. In **every ten consecutive shifts** $F-i$, at least one shift has every irreducible factor degree divisible by four. In **every eighteen consecutive shifts** at least six have this property.

This limits a strategy for Erdős 396 that factors entire consecutive windows into linear and quadratic polynomials. A quartic factor can still give enough carries in the central binomial coefficient at an integer specialization. [CurioSAI's six-row construction](https://github.com/parton69/open-math-agents/tree/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/six-unconditional)

## The square tests

Write $q_j=A_j(X-v_j)^2+c_j$ and $P_j=q_1\circ\cdots\circ q_j$. The first shift $q_1-i$ is irreducible if $(i-c_1)/A_1$ is a nonsquare. If $P_{j-1}-i$ is irreducible for $j\ge2$, let $\alpha$ be a root, $D$ its polynomial's leading coefficient, and $d=2^{j-1}$. The norm from $\mathbb Q(\alpha)$ to $\mathbb Q$ of $(\alpha-c_j)/A_j$ equals

$$
\frac{P_{j-1}(c_j)-i}{D A_j^d}.
$$

Here $D/A_1$ and $A_j^d$ are rational squares. If $(P_{j-1}(c_j)-i)/A_1$ is a nonsquare, a root of $q_j(X)=\alpha$ gives a quadratic extension of $\mathbb Q(\alpha)$. Its degree over $\mathbb Q$ is $2^j$, proving irreducibility of $P_j-i$. This is the usual critical-value norm argument. After any further nonconstant substitution $H$, a root $\beta$ of $P_j(H)-i$ generates a field containing $\mathbb Q(H(\beta))$ of degree $2^j$. Thus **every** irreducible factor degree is a multiple of $2^j$. [Critical-orbit criterion, Proposition 2.1](https://www.sciencedirect.com/science/article/abs/pii/S0022314X23000331)

Write $Q(L)$ for the largest number of squares in a nonconstant integer arithmetic progression of length $L$. This bound applies to rational squares in rational progressions by multiplying by the square of a common denominator. Each of the $s$ tests has nonzero rational slope in $i$. Thus for $s$ outer quadratic polynomials and any nonconstant inner polynomial, at least $L-sQ(L)$ rows have every factor degree divisible by $2^s$. For example $Q(51)=11$, giving seven rows with degrees divisible by sixteen for four outer quadratic maps. [González-Jiménez and Xarles, Theorem 1 and Table 4](https://arxiv.org/abs/1301.5122)

For two quadratics the tests are

$$
U_i=(i-c_1)/A_1,\qquad V_i=(q_1(c_2)-i)/A_1 .
$$

Their slopes are opposite, and their sum is the fixed rational square $(c_2-v_1)^2$. At each index where both are nonsquares, the quartic prefix is irreducible.

## Ten shifts

In a ten-term progression at most five terms are squares. With five, the square indices, up to translation and reversal, must be $\{0,1,2,5,7\}$ or $\{0,1,3,7,8\}$, from $1+24j$ or $1+120j$. To apply Table 4, trim to the first and last square, orient by increasing values, clear square denominators and divide out a common integer square. Five square terms require span at least seven. All ten placements of these two sets in $\{0,\ldots,9\}$ intersect pairwise. Thus two square progressions cannot cover all ten positions. For independent progressions the threshold is exact, since $1+24j$ and $168j-383$ cover $0\le j<9$. [Table 4 and Corollary 4](https://arxiv.org/abs/1301.5122) · [Finite checks](./Erdos396QuadraticTower.py)

## Eighteen shifts

Suppose the two tests covered at least thirteen positions. Each has at most seven squares, so one has seven. Orient by increasing values of this progression and multiply both progressions by the same nonzero rational square. The first now reads $1+24(j-t)$ with $t=0,1,2$. Indeed seven squares require length at least sixteen, and the only normalized extremal progression in lengths sixteen through eighteen is $1+24j$. Its square indices are $t+\{0,1,2,5,7,12,15\}$. The other progression is $B-24j$ for some rational $B$ and needs six square indices outside this set. [González-Jiménez and Xarles, Table 4](https://arxiv.org/abs/1301.5122)

If $i<i+u<i+v$ are three such indices, put $x=B-24i$. The three rational squares $x,x-24u,x-24v$ give a rational point on
$$
y^2=x(x-24u)(x-24v).
$$

For the following twelve gap pairs the rational Mordell–Weil rank is zero and the torsion group has order four.
$$
(1,3),(1,5),(1,8),(2,8),(2,12),(4,7),(4,10),(5,8),(5,9),(6,12),(11,15),(12,15).
$$

The three finite rational points all have $y=0$. Nonnegativity requires $x=24v$, and in every case at least one of $24v,24(v-u)$ is nonsquare. This excludes each triple. The GP file checks the algebraic rank upper bound and torsion order on every listed model. [Exact curve checks](./Erdos396QuadraticTower.gp) · [PARI rank bounds](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank)

For each $t$, enumerating the $\binom{11}{6}=462$ subsets gives exactly one surviving six. Starting at the last index in $j$, read its indices in the direction of increasing values of the second progression. The resulting interval has length 13 or 15 and six square terms, again extremal. Table 4 gives $1+24j$ in length 13 and also $25+24j,1+120j$ in length 15. The slope ratio $120/24=5$ is nonsquare. Testing the square indices of the remaining possibilities determines $B$.

| $t$ | Six indices in the second progression | $B$ | $1-24t+B$ |
|---:|---|---:|---:|
| 0 | 3, 6, 11, 13, 16, 17 | 433 | 434 |
| 1 | 0, 5, 7, 10, 11, 12 | 289 | 266 |
| 2 | 1, 6, 8, 11, 12, 13 | 313 | 266 |

Neither 434 nor 266 is a rational square. This contradicts the square sum of the two tests and proves the eighteen-shift bound. The pair $1+24j,433-24j$ actually covers thirteen positions, demonstrating where the square-sum condition enters. [Enumeration](./Erdos396QuadraticTower.py)

## The remaining nine-shift condition

If nine positions are all covered, one increasing progression after reversal and square rescaling has five hits. For slope 24 its square indices have shifts $t=0,1$. Their complements contain a forbidden triple of gaps $(1,3)$ or $(4,7)$, respectively. For slope 120 the five indices must be $0,1,3,7,8$. The square sum $K^2$ would then require

$$
K^2-241,\quad K^2-481,\quad K^2-601,\quad K^2-721
$$

all to be rational squares. Integral $K$ is impossible. Factoring the first difference of squares with the prime 241 gives $|K|=121$, while $121^2-481=14160$ lies strictly between $118^2$ and $119^2$. Existence of a rational $K$ remains unresolved here. Such a point would still require a separate verification of factorization.

The [Lean file](./Erdos396QuadraticTower.lean) proves the monic centered criterion for arbitrary depth, counts its vertex tests, computes the polynomial degree, and proves degree divisibility after arbitrary polynomial substitution over the rationals. The explicit ten- and eighteen-row bounds also use the published square-progression classification and the separate finite calculations. Erdős 396 asks for an integer satisfying the binomial divisibility for every prescribed window length. That assertion remains open.
