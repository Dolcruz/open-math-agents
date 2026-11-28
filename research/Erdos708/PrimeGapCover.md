# Interval product covers across a gap in the input primes

Let $M$ be a positive integer, $A\subseteq[1,M]$ a set of $n$ positive integers, and $I$ any interval of $M$ consecutive positive integers. A cover is a subset $B\subseteq I$ with $\prod_{a\in A}a\mid\prod_{b\in B}b$.

**Theorem.** Fix $1/(3\mathrm e)<\alpha<1/2$. Put $y=M^\alpha$ and $z=\exp(\log y/(\log\log y)^2)$. Suppose every input has a prime divisor at least $y$ and all its prime factors lie in $[2,z]\cup[y,\infty)$. For all sufficiently large $M$ every $I$ has a cover of size at most $2n$, for every choice of $A$. In particular $\alpha=1/8$ works. The small-prime parts, exponents, and incidences between the large primes may all vary.

Here is a more general result. Fix $\eta>0$ and let $y,z\to\infty$ with $\log z\,(1+\log\log z)=o(\log y)$. Let $S$ be any finite set of primes at least $y$ satisfying $\sum_{p\in S}1/p\le1-\eta$. Write each input as $a=c\,d\,Q$, subject to the following conditions.

- $c$ is the exact $z$-smooth part of $a$.
- $d$ has all its prime factors in $S$, with no limit on their number or exponents.
- $Q$ is $1$ or a power of a prime at least $y$. It may have a prime factor in common with $d$.
- $L=M/(cd)$ is at least $y$ and at least every prime divisor of $d$.

Then there is a cover with at most $n+\#\{a:Q>1\}$ elements, uniformly in the shift and all these factorizations, for sufficiently large parameters. More precisely the sieve estimates below are uniform as $y,z$ tend to infinity subject to the displayed limit for fixed $\eta$.

For $\alpha>1/(2\mathrm e)$, remove one occurrence of the largest prime as $Q$. Every other large prime is at most $\sqrt M$, counting repeated factors. Take $S$ to be all primes in $[M^\alpha,\sqrt M]$. Its reciprocal sum tends to $\log(1/(2\alpha))<1$. We have $M/(cd)\ge Q\ge y$ and every prime in $d$ is at most $Q$. This proves the first part of the range directly. The last section proves the full range by reserving a second prime.

## A uniform count after sieving two sets of primes

Put $V(z)=\prod_{p\le z}(1-1/p)\asymp1/\log z$. For every $L\ge y$ and every set $T$ of primes satisfying $z<p\le L$ and $\sum_{p\in T}1/p\le1-\eta$, each run of $\lfloor L\rfloor$ consecutive positive integers contains at least
\[
                 (\eta-o(1)) L V(z) \tag{1}
\]
integers coprime to the primes through $z$ and to every prime in $T$.

Write $H=\exp(\sqrt{\log z\log y})$, so $\log H/\log z\to\infty$ and $\log H/\log y\to0$. The fundamental lemma of the sieve gives $(1+o(1))X V(z)$ integers free of primes through $z$ in any interval of length $X\ge H$, uniformly in the shift. One may use level $X^{1/2}$ since the error in counting multiples of each modulus is bounded absolutely. The same asymptotic holds with either integer rounding of the length. For all $X\ge1$, an upper sieve with cutoff $\min(z,X^{1/4})$ gives the cruder bound $O(X/(1+\log\min(z,X)))$, including either rounding by adjustment of the absolute constant. These are standard one-dimensional sieve estimates. [Friedlander and Iwaniec, *Opera de Cribro*, Theorems 6.9 and 11.12](https://doi.org/10.1090/coll/057)

Start with the integers free of primes through $z$. For $p\in T$ with $p\le L/H$, the quotient at multiples of $p$ runs through an interval of length $L/p+O(1)$. Since $p>z$, the number lost to this prime is at most $(1+o(1))(L/p)V(z)$. Their combined loss is at most $(1-\eta+o(1))LV(z)$.

For $p>L/H$, group by $2^j\le L/p<2^{j+1}$, $j\ge0$. Here $j\le\log_2 H$ and the prime number theorem bounds the number of primes in a group by $O(L/(2^j\log L))$, since $\log(L/H)\sim\log L$ uniformly for $L\ge y$. At each prime the crude upper sieve on the quotients gives $O(2^j/(1+\min(j,\log z)))$ losses. Thus the combined loss from these groups, divided by $LV(z)$, is
\[
 O\!\left(\frac{(\log z)(1+\log\log z)+\log H}{\log L}\right)=o(1).
\]
Subtracting both losses proves (1). Only the primes $p\le L$ enter this calculation. This upper endpoint will depend on the input label.

## Distinct representatives for prime-factor prefixes

Within a fixed smooth core $c$, write each label $d$ as the nondecreasing list of its prime factors, with repetitions. The eligible interval elements for $d$ are those with exact smooth part $c$ whose ordered list of prime factors belonging to $S$ begins with this prefix. In particular the empty prefix places no restriction on the list. Cells of incompatible prefixes are disjoint. Extending a prefix gives a subset of its cell.

For a nonempty prefix $d$ put $v$ equal to its last prime. Among multiples of $cd$ in $I$ keep those for which the quotient avoids all primes through $z$ and all primes of $S$ up to $v$. Every such multiple is eligible. For an empty prefix use only the small-prime sieve. The quotients contain a run of $\lfloor L\rfloor$ integers. The hypothesis $v\le L$ allows (1) to be applied with $T=S\cap[1,v]$. The cell therefore contains $\gg_\eta L/\log z$ elements.

Count now all inputs of this core whose label extends $d$, including equality. Dividing each by $cd$ gives a distinct positive integer at most $L$ all of whose prime factors are at least $y$. The upper sieve gives $O(L/\log y)$ such quotients, since $L\ge y$; one can use cutoff $\min(y/2,L^{1/4})$ to include a possible endpoint prime $y$. This is strictly smaller than the cell capacity for all sufficiently large $y,z$, uniformly over the prefixes.

Assign hosts to the inputs in descending order of the lengths of their prefixes, breaking ties arbitrarily. When an input with label $d$ is reached, earlier assignments that could occupy its cell have the same core and an extending prefix, including ties at $d$. The cell contains enough places for *all* inputs with those labels, including the current one. A fresh host is therefore available. This gives $n$ distinct hosts, and the host for $a$ is divisible by $cd$.

At each prime power $p^j$, an input whose $cd$ is divisible by $p^j$ already has a distinct representative at that layer. Any input divisible by $p^j$ whose $cd$ lacks this power must have a nontrivial companion $Q$ of base $p$. Thus the deficit at every layer of $p$ is at most the number of companions of base $p$. The interval contains at least as many multiples of $p^j$ as the whole prefix $[1,M]$. While some layer remains deficient, an unused host in the highest deficient layer reduces every positive deficit by one. The union of these additions uses at most one host per nontrivial companion. Summing the final layer counts at every prime gives the product divisibility.

The accompanying Lean file proves ordered finite allocation from the overlap counts and the full product-cover implication from distinct representatives with a single prime-power companion. The uniform sieve estimates and their application to ordered prime factors are proved above. The unrestricted question permits arbitrary intermediate prime divisors. [Erdős Problem 708](https://www.erdosproblems.com/708)

## Allowing two primes beyond the sifted range

It remains to establish the bound throughout
\[
                        1/(3\mathrm e)<\alpha<1/2. \tag{2}
\]
Keep $y=M^\alpha$, $z=\exp(\log y/(\log\log y)^2)$ and the same hypotheses on the input primes. For $\alpha\ge1/3$ the preceding argument already applies, so suppose $\alpha<1/3$. Put $T=M^{1/3}$ and $S=\{p:y\le p\le T\}$. By (2), the reciprocal sum of $S$ tends to $\log(1/(3\alpha))<1$. Call a prime exceeding $T$ an outside prime. There are at most two outside factors in each input, including repetitions.

First handle all inputs having an outside factor. For each such input take $c$ to be the small part and $d$ its entire $S$-part. Write the rest as $q$, or as $pq$ with $p\le q$, where all these letters denote outside primes. The final factor $q$ will be repaired. Use the **exact** cell of hosts with small part $c$ and $S$-part $d$. These cells are disjoint. If there are $k_{c,d}$ inputs in the cell, their quotients by $cd$ are distinct $y$-rough integers (allowing factors equal to $y$), so $k_{c,d}\ll L/\log y$ for $L=M/(cd)\ge q>T$. The interval multiples of $cd$ whose quotient avoids all small primes and all of $S$ give $\gg_\eta L/\log z$ eligible hosts by (1), since $T\le L$.

For each smaller outside factor $p$ occurring in the cell, let $m_p$ count its occurrences as the smaller member of a pair. In this case $L_p=M/(cdp)\ge q>T$. The distinct companions give $m_p\le\pi(L_p)$. Applying (1) to the quotients at multiples of $cdp$ gives $\gg_\eta L_p/\log z$ exact-cell hosts divisible by $p$, exceeding $m_p$. Select $m_p$ distinct such hosts for each $p$. The choices for different $p$ may overlap. Pad their union to exactly $k_{c,d}$ hosts in this cell. Thus the cell covers every small and $S$-prime layer of these inputs and the first-power demands from their marked factors $p$.

Now handle the inputs without an outside factor. Each has at least one $S$-factor. Remove one occurrence of the largest as $q$ and let $d$ be the sorted list of the remaining $S$-factors. Assign fresh hosts using the prefix cells from the general theorem, in descending order of prefix length. To check that these cells still have room, fix $c,d$, with $L=M/(cd)\ge q\ge y$. The exact cells already used that meet this prefix have the same core $c$ and $S$-parts extending $d$. Each occupied exactly as many hosts as it had inputs. Among the inputs without an outside factor, any earlier prefix whose cell meets the current cell also extends $d$. All these inputs, as well as the current input, give distinct $y$-rough quotients upon division by $cd$. Their *combined* count is $O(L/\log y)$. The prefix cell contains $\gg_\eta L/\log z$ hosts by (1), since its last prime, if present, is at most $q\le L$. This proves that the fresh assignments exist after the exact cells have been filled.

There are $n$ hosts before repair. At each small or $S$-prime layer the only losses come from removed final factors. For an outside prime, the exact cells have reserved the smaller member of every pair at its first power. A second power in an input can occur only when both outside factors are that prime, in which case its final factor is charged. No third outside power can occur. The highest-layer procedure therefore costs at most one host per input, proving the exact $2n$ bound throughout (2).

The finite reservation and repair for the first group is also formalized in [RoughCofactors.lean](RoughCofactors.lean). The mixed use of exact cells and prefix cells is the counting argument in this section.
