# Unitary perfect numbers coprime to three

**Theorem.** Suppose that \(n\) is a positive unitary perfect number with \(3\nmid n\). Then \(n\) has at least 601 distinct odd prime divisors, \(2^{1002}\mid n\), and \(n>10^{2394}\).

An independent restriction concerns multiplicities. At least twelve distinct odd primes have squares dividing \(n\). In increasing order, write these primes as \(z_1,\ldots,z_s\). For \(0\leq j\leq11\),

\[
                 \sum_{i>j}\frac1{z_i}>\frac1{6+7j}.
\]

The question whether such a number exists was raised by Subbarao and Warren. The classical bound attributed to Frei is 144 distinct odd prime divisors. [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4) · [Frei's bounds in OEIS A002827](https://oeis.org/A002827) · [Component certificate](unitary_components.py) · [Repeated-prime certificate](unitary_without_three.py)

## The supply of a simple prime

Write \(g(x)=1+1/x\). Multiplication of the unitary divisor sums gives \(\prod_{p^a\parallel n}(1+p^a)=2n\). An odd \(n>1\) would have exactly one prime power in this product, since its 2-adic valuation is one. That prime power would satisfy \(1+n=2n\). Also \(n=1\) fails. Put \(m=v_2(n)>0\). Every component \(p^a\) is 1 modulo 3, since a component that was 2 modulo 3 would put 3 on the left. Thus \(m\) is even and each prime that is 2 modulo 3 has even exponent.

Every odd component contributes at least one binary factor, so their number \(r\) satisfies \(r\le m+1\). For \(m=2,4,6,8\), multiply \(g(2^m)\) by the largest \(m+1\) permitted odd abundancy factors. Their denominators in order begin \(7,13,19,25,31,37,43,61,67\). Each of the four products is below 2. It follows that \(m\ge10\).

Call a prime *simple* if its exponent is one. For a simple \(c\), at most one of the other components can supply \(c\) in its successor \(p^a+1\), and that successor cannot be divisible by \(c^2\). This follows by taking the \(c\)-adic valuation of the product identity.

## Bounding the component count and binary valuation

Let \(Y>1\) and \(L=\log g(Y)\). Give an odd component \(p^e\) cost \(c=1\) for the count bound or \(c=v_2(p^e+1)\) for the binary bound. The total cost is respectively \(r\) or \(m+1\). If it is at most \(J\), the logarithm of the odd abundance product is at most

\[
           JL+\sum_{p^e\parallel n,\ p>2}
                 \max\{0,\log g(p^e)-cL\}.
\]

Primes \(p\ge Y\) have zero score in the sum. Each smaller odd prime \(p\ne3\) can first receive the score of a repeated prime, bounded by \(b_p=\max(0,\log g(p^2)-L)\). A simple prime \(p\equiv1\bmod3\) can replace this score with \(a_p=\max(0,\log g(p)-cL)\), using its exact cost. Allowing the repeated score even for absent primes increases the bound.

For a cutoff \(H\), inspect each subset \(S\) of primes 1 modulo 3 up to \(H\) as the exact set of simple primes there. Add \(a_p-b_p\) for \(p\in S\). Mark the primes of \(S\) used by their successors. A second use or a square of any member of \(S\) rejects the subset. For each larger candidate \(p<Y\), inspect the set \(D\subseteq S\) dividing \(p+1\). A used member or a square makes a simple occurrence impossible. If \(D\) is empty, grant the positive part of its increase \(a_p-b_p\). For each nonempty \(D\) keep the greatest positive increase. The sets actually used by larger simple primes are pairwise disjoint. Maximizing the sum of the retained increases over disjoint sets therefore gives an upper bound. The recurrence either skips the least free prime or assigns a set containing it and removes that set.

The following integers bound the logarithm of the total abundance multiplied by \(2^{48}\), including \(g(2^m)\). The same scaling gives \(\log 2>195103586220398/2^{48}\).

| Total cost at most | \(H\) | \(Y\) | Lower bound used for \(m\) | Surviving subsets | Upper numerator |
|---|---:|---:|---:|---:|---:|
| \(r\le500\) | 61 | 12000 | 10 | 128 | 194072151332877 |
| \(r\le600\) | 97 | 16000 | 500 | 1536 | 195024106981370 |
| \(m+1\le1001\) | 97 | 28000 | 600 | 1536 | 194983306848566 |

Each row is strictly below the required abundance. The first two rows use \(m\ge r-1\) for the next row. The last gives \(m>1000\), hence \(m\ge1002\) by evenness. For the size bound, the least possible odd component at \(p\) is \(p\) if \(p\equiv1\bmod3\) and \(p^2\) otherwise. The 601 smallest such values end at 9643. Their product times \(2^{1002}\) exceeds \(10^{2394}\). All three checks use rational upper and lower bounds from the alternating series of \(\log(1+1/x)\), and the positive series \(2\operatorname{atanh}(1/3)=\log 2\).

## Reciprocal mass of repeated primes

Use the disjoint paths of simple prime divisors described in [the odd-exponent proof](UnitaryPerfectOddExponent.md). Here every simple prime is 1 modulo 3 and the factor \(g(3)\) is omitted. If \(h\) is the sum of the reciprocals of all repeated odd primes, the same Mersenne endpoints and geometric tail give a contradiction for \(h\le1/6\). Indeed, at \(h=1/6\) the rational upper constant \(K=(8598323200/4806612657)/(4/3)\) satisfies \(K<2(1+h)(1-7h/3)\). The right side decreases up to this endpoint.

For a fixed prefix \(B\) of repeated primes let \(\chi\) be the nontrivial character modulo 3 and put

\[
 E_B=\prod_{b\in B}(1-1/b)^{-1},\qquad
 C_B=\prod_{b\in B}(1-\chi(b)/b)^{-1}.
\]

If the reciprocal mass of the other repeated primes \(U\) is at most \(h<1\), the loss from endpoints \(2^id-1\) whose odd part uses a prime of \(U\) is at most

\[
 E_B(E_U-1)+\tfrac13 C_B(C_U-1)
 \ \leq\ (E_B+C_B/3)\,h/(1-h).
\]

Indeed the sum of \(2/2^i\) over admissible exponents \(i\ge1\) is \(1+\chi(d)/3\). Sum the absolutely convergent geometric series over \(d\) and use \(C_U\le E_U\le(1-h)^{-1}\). The other repeated prime powers contribute at most \(1/(1-h^2)\). The endpoints using only \(B\) have the same finite smooth-product estimate and infinite tail as in the preceding paper, with \(g(3)\) omitted. The refined path test is valid when all other repeated primes exceed 49, since each tested multiplier is even and at most 98. The small-prime enumeration uses primes through 43 and obeys the same restriction. [Small-prime path bounds](UnitaryPerfectFiveRepeats.md)

For the induction at \(k\), assume the tail after \(k\) is at most \(d=1/(6+7k)\). At a prefix of length \(i<k\), if the next prime is at least \(p\), its entire remaining mass is at most \(d\) plus the sum of reciprocals of the first \(k-i\) primes starting at \(p\). Both this upper bound and every induced bound for an earlier tail decrease as \(p\) increases. The already established lower bound for the tail after \(i\) also bounds \(p\) strictly by \((k-i)/(1/(6+7i)-d)\). The finite enumeration thus covers arbitrarily large further primes. Every prefix either violates an earlier strict bound, has abundance below two, or is extended. The certificate checks all eleven stages with exact arithmetic.
