# The odd binary exponent for a unitary perfect number with repeated component \(3^{11}\)

**Theorem.** Suppose \(n\) is unitary perfect, \(v_3(n)=11\), and every odd prime other than 3 has exponent at most one in \(n\). If \(a=v_2(n)\) is odd, then \(a=q^j\) for a prime \(q\ge53\) and \(j\ge1\). In particular \(3,5,7,11,13\) cannot divide \(a\).

The proof uses exact finite enumerations. The squarefree-index residue and the restriction on prime divisors of an odd binary component have existing Lean proofs in [the competition reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.lean). VestigeClub's [three-prime proof](https://github.com/lefttosolve2/open-math-agents/pull/52972) proves that 5 divides \(n\) and constructs the set of descendants of a binary factor. Their earlier [two-factor proof](https://github.com/lefttosolve2/open-math-agents/pull/52757) already excludes every factorization \(a=br\) with \(b\ge51\) and \(r\ge2\) both odd. In particular it implies the large mixed-index exclusion below. The four-layer calculation gives an independent arithmetic proof. Combining the theorem above with their result gives the sharper conclusion that **\(a\) itself is prime and \(a\ge53\)**: if \(j\ge2\), take \(b=q\) and \(r=q^{j-1}\).

## The subsets attached to binary factors

The component \(3^{11}\) and the successors of its prime divisors force \(7,17,67,83,331,661\). Let \(P\) consist of the other odd simple primes. Cancellation gives

\[
 (2^a+1)\prod_{p\in P}(p+1)=2^{a-12}3^8\prod_{p\in P}p
\]

when \(a\ge12\). Equivalently, the abundance \(A(P)=\prod_{p\in P}(1+1/p)\) is \((6561/4096)/(1+2^{-a})\), for every \(a\). Write \(U=6561/4096\). The exponent eight counts all factors of 3 in the binary factor and in the successors in \(P\). Each prime in \(P\) occurs once on each side. [Derivation of the stripped balance](UnitaryElevenOddSeeds.md)

For a divisor \(d\) of \(a\), put \(C_d=\Phi_{2d}(2)\); the product of these integers is \(2^a+1\). Attach to \(d\) the prime divisors of \(C_d\) other than 3, then recursively attach every odd prime other than 3 dividing the successor of a prime already attached. All belong to \(P\). Each simple prime has exactly one supplier, so these groups \(T_d\) are disjoint. They cover \(P\): following suppliers in the reverse direction strictly increases the prime until the supplier is the binary factor. For each group, cancellation gives

\[
 A(T_d)=\frac{2^{t_d}3^{h_d}}{C_d},\qquad
 h_d=v_3(C_d)+\sum_{u\in T_d}v_3(u+1),\qquad \sum_{d\mid a}h_d=8 .
\]

Each group has abundance at least one. The product over any selection of groups is strictly less than \(U\).

If \(d\) is squarefree then \(C_d\equiv3\bmod 8\). Indeed in the Möbius product of \(2^e+1\) for \(e\mid d\), only \(e=1\) differs from one modulo 8, and its exponent is \(1\) or \(-1\). Every prime dividing \(2^a+1\) is 1 or 3 modulo 8: \(-2\) is a square modulo that prime since \(a\) is odd. Thus some \(r\mid C_d\) is 3 modulo 8. If \(r=3\) this contributes directly to \(h_d\). If \(r=2\bmod3\), its successor contributes. In the remaining case \(r=1\bmod3\), the odd integer \((r+1)/4\) is 2 modulo 3. It has a prime divisor \(s=2\bmod3\) in the same group, and \(3\mid s+1\). In every case \(h_d\ge1\).

## A small prime and a large prime cannot both divide the exponent

Let \(p\in\{3,5,7,11,13\}\) and let \(q\ge53\) be a prime, both dividing \(a\). Use just the four groups indexed by \(1,p,q,pq\). Further divisors of \(a\) are allowed. The group at 1 is empty, with raw binary factor 3 and cost \(h_1=1\). Direct factorization gives the complete group at \(p\).

| \(p\) | \(C_p\) | \(T_p\) | \(A(T_p)\) | \(h_p\) |
|---:|---:|---|---:|---:|
| 3 | 3 | empty | 1 | 1 |
| 5 | 11 | 11 | \(12/11\) | 1 |
| 7 | 43 | 43, 11 | \(48/43\) | 1 |
| 11 | 683 | 683, 19, 5 | \(864/683\) | 3 |
| 13 | 2731 | 2731, 683, 19, 5 | \(3456/2731\) | 3 |

Put \(b_m=1+2^{-m}\). From \(C_q=(2^q+1)/3\) and \(C_{pq}=3(2^{pq}+1)/((2^p+1)(2^q+1))\), the respective abundances are of the form

\[
 2^u\frac32\,3^{h_q}/b_q,\qquad
 2^v\frac23 b_p\,3^{h_{pq}}\,b_q/b_{pq},\qquad u,v\in\mathbb Z.
\]

Upon dropping the factors \(1/b_q,b_q/b_{pq}\), the relative error is less than \(2^{-50}\). A group must lie in \([1,U)\), an interval of ratio less than two, so at most one integer power of two is possible after allowing this error. The [rational enumeration](unitary_eleven_layers.py) keeps only \(h_q,h_{pq}\ge1\), with sum at most \(7-h_p\), and enforces the upper bound on the product with \(A(T_p)\). The possible pairs are

| \(p\) | \((h_q,h_{pq})\) |
|---|---|
| 3, 5, 7 | \((1,1),(1,3),(1,5),(3,1),(3,3),(5,1)\) |
| 11, 13 | \((1,1),(1,3),(3,1)\) |

If either cost is one, its group's abundance is within relative error \(2^{-50}\) of \(9/8\) for \(q\), or \(b_p\) for \(pq\). The finite exclusions below rule these out. In the remaining case \((3,3)\), the four chosen groups spend all eight threes. Since \(5+1=6\), the group containing 5 must be among them. Neither of the first two contains 5 for \(p=3,5,7\). The approximate abundance at \(q\) is \(81/64\). At \(pq\) it is \(81/64\) if \(p=3\); for \(p=5,7\) even its upper endpoint is below \(6/5\), so it cannot contain 5. Removing the factor \(6/5\) from the group containing 5 leaves abundance within relative error \(2^{-50}\) of \(135/128\), which the second finite exclusion rules out.

## Two large prime divisors are also impossible

For two distinct primes \(p,q\ge53\), use the same four groups. The two single-prime groups both have approximate abundance \(2^u(3/2)3^h\). The pair has approximate abundance \(2^v(2/3)3^h\), since \(1\le b_pb_q/b_{pq}<(1+2^{-53})^2<1+2^{-50}\). Each of the three groups has positive cost, with sum at most seven. A single-prime group of cost one would have abundance near \(9/8\), already excluded. The same exact interval test then leaves just \((h_p,h_q,h_{pq})=(3,3,1)\), with respective approximate abundances \(81/64,81/64,1\). This spends all remaining threes. The group containing 5 must be one of the first two, giving the same excluded interval at \(135/128\).

## The finite abundance exclusions

For the cost-one test there are no prescribed vertices and at most one factor of 3 in all successors of the group. For the test at \(135/128\), the vertex 5 has already been removed, is available as a successor divisor, and has spent one of the three factors of 3. At most two remain. Every unknown successor has the form \(2^i3^jD\), where \(D\) is a product of distinct available primes. Increasing enumeration is complete because all odd prime divisors of \(p+1\) are less than \(p\) for \(p\ge5\).

For a proposed least unseen prime \(x\ge5\), let \(k\) count the available primes and unused threes together. The product of all remaining abundance factors is at most

\[
\left(\frac{x+1}{x-1}\right)^k\frac{x+1}{x-3}.
\]

Indeed, assign each unseen prime to one smaller unseen prime dividing its successor whenever possible. The disjoint chains so obtained have successive terms \(u'\ge2u-1\), hence chain product at most \((u+1)/(u-1)\) for first term \(u\). Starts using an available prime or a three number at most \(k\). The others are Mersenne primes \(2^i-1\ge x\). Their chain bounds have reciprocal product at least \(1-\sum 2/2^i\ge1-4/(x+1)\). This proves the estimate, which decreases to one. It supplies a finite cutoff for the next prime at each prefix below the target interval. All comparisons cover the wider relative interval \(1\pm 2^{-48}\).

| Target | Remaining threes | Available | Refined enumeration | Independent enumeration |
|---|---:|---|---:|---:|
| \(9/8\) | 1 | empty | 17 | 18 |
| \(33/32\) | 1 | empty | 12 | 12 |
| \(129/128\) | 1 | empty | 3 | 3 |
| \(2049/2048\) | 1 | empty | 8 | 8 |
| \(8193/8192\) | 1 | empty | 1 | 1 |
| \(135/128\) | 2 | 5 | 16,137 | 18,038 |

The entries count visited prefixes. None meets the target interval. The [first enumeration](unitary_eleven_mixed_layer.py) also bounds the first interval of possible chain starts separately. The [second](unitary_eleven_layer_replay.py) uses the displayed bound alone, independent candidate generation and integer comparisons.

## Remaining small indices

For each \(d\) on the following list, factor \(2^d+1\) and \(3^{11}+1\) and follow successors. Every row forces some ordinary prime to be supplied twice. Since \(2^d+1\mid 2^a+1\) for odd multiples \(a\) of \(d\), the collision excludes all such multiples.

* The primes \(17,19,23,29,31,37,41,43,47\).
* The powers \(25,27,49,121,169\).
* The ten pairwise products of distinct elements of \(\{3,5,7,11,13\}\).

The [exact checks](unitary_eleven_layers.py) multiply the prime factors back together and run FLINT primality tests. If a small prime divides \(a\), the only exponents still possible are \(3,5,7,9,11,13\). At those exponents the final valuations at \(2,3\) in the full unitary divisor sum are respectively \((13,5),(15,5),(17,5),(16,7),(18,7),(20,7)\). At \(a=1\) they are \((13,4)\). Each differs from the required \((a+1,11)\). This proves the theorem.

Thus the branch of Erdős #1052 asking for a uniform bound when at least one of \(3,5,7,11,13\) divides an odd \(a\) has witness \(A=0\) under the hypotheses above. The proof of the whole theorem here is computer-assisted; the cited kernel-checked results cover its structural inputs. The general finiteness of unitary perfect numbers remains open.
