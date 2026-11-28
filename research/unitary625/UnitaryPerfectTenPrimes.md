# Ten candidates for a sole repeated odd prime

**Theorem.** Suppose the odd part of a unitary perfect number has exactly one prime factor of multiplicity greater than one. That prime belongs to

\[
                    \{3,5,11,13,17,19,23,41,53,257\}.
\]

Write \(m=v_2(n)\), \(z\) for the repeated odd prime and \(e=v_z(n)\). The preceding theorem gives \(z\le619\). The argument below covers every exponent of every larger simple prime. [Bound for the sole repeated odd prime](UnitaryPerfectSinglePrime.md)

The odd-prime valuations in the unitary-perfect balance

\[
      (2^m+1)(z^e+1)\prod_{p\in P}(p+1)
             =2^{m+1}z^e\prod_{p\in P}p
\]

show that a simple odd prime in \(P\) can occur only once on the left. If a seed such as \(2^m+1\) supplies a prime \(p\in P\), no simple successor \(q+1\) can contain it. Likewise, once one known successor uses \(p\), no other successor can use it.

## Odd exponents and high powers of two

Suppose \(7\le z\le619\) and \(m\ge10\). If \(m\) is odd, the seed \(2^m+1\) supplies the simple prime 3. Start the least-prime descent at the known simple set \(\{3\}\), with 3 already used.

If \(2^{10}\mid m\), put \(t=v_2(m)\). The number \(F_t=2^{2^t}+1\) divides \(2^m+1\) and is 2 modulo 3. It has a prime divisor \(r\equiv2\pmod3\). The order of 2 modulo \(r\) is \(2^{t+1}\), so \(r\ge2049>z\). Thus \(r\) is simple, the binary seed supplies \(r\), and \(r+1\) supplies 3. Remove \(r\) from the simple-prime set. Every other simple successor has all its odd divisors in the remaining set or equal to \(z\), since it cannot contain \(r\). Removing \(r\) changes the product by a factor between 1 and \(2049/2048\). The prime 3 is still present and already used. This gives the same descent for both cases, with its lower abundance target divided by \(2049/2048\). The 111 prime choices take 491 prefixes in total.

For \(2\le v_2(m)\le9\), the existing theorem `H2_two_adic_classes` rules out all choices except \(v_2(m)=2,z=17\) and \(v_2(m)=3,z\in\{11,43,257\}\). At index 3, when \(z=11\) or 43, the prime \(r=257\) plays exactly the preceding role. With the factor \(258/257\), the two descents take 16 and 5 prefixes. [Two-adic exclusions in Lean](https://github.com/lefttosolve2/open-math-agents/blob/c391ca0f38c7d53d980c818d8c65771578421d0b/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean)

## Exponents congruent to two modulo four

Here \(5\mid2^m+1\). The primes 5 and 3 are simple for every \(z\ge7\). The seed supplies 5 and \(5+1\) supplies 3. Start with \(\{3,5\}\), with neither prime available for future successors. A missing simple prime still has successor of the form \(2^i z^j\prod_{c\in A}c\) for some subset of the available smaller simple primes.

For each claimed exclusion the certificate first uses the abundance target for \(m\ge10,e\ge2\), or the target for \(m\ge128,e\ge2\) for \(z=7,37,71,79,139,157\). For \(z=83,97\) it uses \(m\ge128,e\ge16\). For every \(2\le e<16\) in the last two cases the forced simple-prime closures of 5 and \(z^e+1\) give a collision. The checks for \(z=83,97\) above this range take 53 and 64 prefixes.

The following refinement of the path bound is used where indicated in the certificate. If all missing primes are at least \(b\), a path whose smallest vertex uses an available prime \(c\) has weight at most \((q+1)/(q-1)\) at the first admissible \(q\ge b\) with \(2c\mid q+1\). Each \(c\) can be used at most once. One may stop checking candidates at \(2b\) and bound by the first remaining progression member. This keeps all larger candidates. For the paths with no available factor at the smallest vertex, write that vertex as \(2^i z^j-1\), allowing \(j=0\). Sum \(2/(2^i z^j)\) over the possible primes up to \(2^i z^j\le b^2\), discarding proved composites and known vertices. Above \(b^2\) retain the complete geometric sum, including composites. If the resulting sum is \(W<1\), the product of these path weights is bounded by \(1/(1-W)\).

For each remaining finite value of \(m\), factor \(2^m+1\) and close the forced successors. A repeated source of a simple prime is impossible. If the known binary and simple factors already have abundance at least two, the factor \(1+z^{-e}\) makes the total greater than two. Where neither test settles the case, use the exact binary factor in the descent. The balance at 2 gives \(\sum_{p\in P}v_2(p+1)\le m\). Prime factorizations are verified recursively by Lucas certificates. These checks exhaust all \(z\le619\) outside the displayed set. [Complete replay](unitary_single_seeds.py) · [Least-prime descent](unitary_single_paths.py) · [Primality certificates](unitary625_small.py)
