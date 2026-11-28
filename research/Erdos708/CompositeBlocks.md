# Product covers with overlapping composite divisors

Suppose the part of an input outside a fixed set of small primes is written as a divisor $d$ followed by at most one prime power. Requiring a separate host for every input with the same small-prime part can waste many hosts. The necessary separation is local to each prime dividing the prescribed divisors $d$.

**Theorem.** For every fixed nonnegative integer $D$ there is a constant $u=u(D)$ with the following property for sufficiently large $z$. Let $A\subseteq[1,M]$ be a set of $n$ positive integers. For each $a\in A$ write
\[
 a=c\,d\,Q,
\]
where $c$ is its exact $z$-smooth part, $d$ is any positive integer, and $Q$ is either $1$ or a power of a prime greater than $z$. Require $M/(cd)\ge z^u$. For each fixed $c$, form the set of distinct labels $d>1$ that occur. Require that each label shares a prime with at most $D$ numerically larger labels in this set. Then in every interval of $M$ consecutive positive integers there is a cover with at most $n+\#\{a:Q>1\}\le2n$ elements.

The number of prime factors of one label, their exponents, and the number of smaller labels sharing a prime with it can all be arbitrarily large. The base of $Q$ is allowed to divide $d$. For example, take labels that are products of consecutive pairs along a path of distinct primes greater than $z$. Their overlap graph is a path, so $D=2$ works in any numerical order. Each input may use any prime-power companion satisfying the size condition; any inputs may be omitted.

## Capacity estimates

Let $\Pi_*(Y)$ count all prime powers up to $Y$, with positive exponent. The prime number theorem gives $\Pi_*(Y)\ll Y/\log Y$ for $Y\ge2$, since proper prime powers contribute $O(\sqrt Y\log Y)$. From the linear sieve at parameter $3$ there is an absolute $\kappa>0$ such that any run of $\lfloor X\rfloor$ consecutive positive integers contains at least $\kappa X/\log z$ integers coprime to all primes through $z$, whenever $X\ge z^4$ and $z$ is sufficiently large. The derivation from the level $z^3$ is given in [Product covers from two large prime factors](RoughCofactors.md).

In the interval, reserve the cell $J_c$ of elements whose exact $z$-smooth part equals $c$. For fixed $c,d>1$ let $m_d$ be the number of inputs with this pair of labels. Put $L=M/(cd)$. The companion values are distinct, hence $m_d\le1+\Pi_*(L)$. There are at least $\kappa L/\log z$ elements of $J_c$ divisible by $d$, by retaining multiples of $cd$ with rough quotient. Choose $u(D)$ large enough that
\[
 \kappa L/\log z\ \ge (D+1)(1+\Pi_*(L))
 \qquad (L\ge z^u).
\]

We also need room in $J_c$ for the total $k_c$ of all inputs with that core. Write $X=M/c$, $s=\log X/\log z$. Every prime $p>z$ occurs in at most $D+1$ distinct labels, since the smallest label containing $p$ meets all the others containing $p$. Assign to each nontrivial label any prime dividing it. Each assigned prime identifies at most $D+1$ possible labels. Inputs with $d=1$ contribute at most $1+\Pi_*(X)$ and those with $d>1,Q=1$ at most $(D+1)\pi(X)$. Each remaining input gives a prime $p>z$ and a prime power $Q$ of base $>z$ with $pQ\le X$, with at most $D+1$ inputs per ordered pair.

At least one of $p,Q$ is at most $\sqrt X$. Sum first over that smaller quantity. For a fixed smaller value $v$ the number of possibilities for the other is $O(X/(v\log X))$. The reciprocal sum of primes in $(z,\sqrt X]$ is $O(1+\log s)$ by Mertens' estimate. The contribution from proper prime powers of bases $>z$ is at most $\sum_{q>z,\ q\ {\rm prime}}1/(q(q-1))=O(1/z)$. We have proved with an absolute implied constant that
\[
 k_c\ll (D+1)(1+\log s)X/\log X .
\]
Increasing $u(D)$ if necessary ensures this is at most $\kappa X/\log z$ for every $s\ge u(D)$. Thus $|J_c|\ge k_c$.

## Greedy selection and repair

Process the distinct labels $d>1$ in each cell in descending numerical order. Choose $m_d$ distinct multiples of $d$ inside $J_c$, excluding all hosts already assigned to a larger label sharing a prime with $d$. There are at most $D$ such earlier labels $d'$. Their required sizes are each at most $1+\Pi_*(M/(cd'))\le1+\Pi_*(L)$. The first capacity estimate leaves at least $m_d$ available hosts. The union of these choices has size at most $\sum_{d>1}m_d\le k_c$. Pad the union inside $J_c$ to exactly $k_c$ hosts. The union over the disjoint cells has size $n$ and matches all small-prime layers.

Fix $p>z$ and $j\ge1$. All reserved labels divisible by $p^j$ share $p$, so their host sets within a cell are pairwise disjoint. Each host selected for such a label is a multiple of $p^j$. If $p^j\mid a$ but $p^j\nmid d$, the companion $Q$ must be a positive power of $p$, since $p\nmid c$. Consequently the deficit at every layer of $p$ is at most the number of inputs with companion a positive power of $p$. Repairing each prime at its highest deficient layer as in the two-prime proof costs at most one additional host per nontrivial companion. This proves the bound.

The Lean file verifies the two finite steps in the greedy argument, choosing a new set after removing the conflicting labels, and summing disjoint reservations for each prime power. The capacity estimates and their application to the factorization of $A$ are proved here.
