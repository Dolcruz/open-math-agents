# Prime divisors of the exponent of 3 in a unitary perfect number

Let \(n\) be a unitary perfect number in which 3 is the only odd prime dividing \(n\) to exponent at least two. Write \(e=v_3(n)\). Suppose \(e\equiv2\pmod 4\) and write \(m=e/2\).

**Theorem.** Among the 94 odd primes at most 499, the only one that can divide \(m\) under the obstructions proved here is 457. In particular, either \(e=2\) or \(e\ge914\). If \(m\) is composite, then \(e\ge417698\).

The exception denotes an unresolved divisor. The conclusion holds for every value of \(v_2(n)\).

## Proof

Unitary perfection gives the integer identity

\[
\prod_{q\mid n,\ q\ \mathrm{prime}} (1+q^{v_q(n)})=2n.
\]

Let \(d\) be an odd prime dividing \(m\). Because \(m/d\) is odd, \(3^{2d}+1\) divides \(3^e+1\). Consequently every odd prime factor of \(3^{2d}+1\) divides \(n\). If a prime \(q\ge5\) divides \(n\), its component in the product is exactly \(q+1\). Every odd prime divisor of \(q+1\) must in turn divide \(n\).

Each prime \(p\ge5\) has valuation at most one in \(2n\). Thus either of the following ends the argument for a proposed \(d\): two distinct components are both divisible by \(p\), or one component is divisible by \(p^2\). A certificate records the paths of forced primes to those components. The initial source, denoted by 0 in the data, supplies \(3^{2d}+1\); a subsequent source \(q\) supplies \(q+1\).

For example, when \(d=97\), one has \(3^{194}\equiv-1\pmod{389}\). Therefore \(389\mid n\). Both \(389+1\) and \(3^e+1\) are divisible by 5. When \(d=73\), the prime 293 divides \(3^{146}+1\); its component \(294=6\cdot7^2\) already exceeds the allowed valuation at 7.

The [certificate table](UnitaryThreeExponentCertificates.json) gives a contradiction for every odd prime through 499 except 457. The [offline checker](check_three_exponent.py) enumerates the index primes by trial division. It checks all path edges by integer division or modular exponentiation, and verifies primality of every path vertex with FLINT. The 93 rows use 156 different primes; the largest has 212 decimal digits. The checker uses the proof-producing primality decision `is_prime`. The candidates for factors of \(3^{2d}+1\) came from FactorDB. [FLINT documentation](https://flintlib.org/doc/fmpz/fmpz_is_prime.html) · [FactorDB](https://factordb.com/)

If \(m>1\), its least prime divisor is at least 457. If \(m\) is composite, \(m\ge457^2=208849\). Multiplication by two gives the bounds on \(e\). In the range \(2<e<417698\), any surviving half-exponent must therefore be a prime, either 457 or at least 503. A uniform upper bound for the binary exponent remains open.

## The remaining divisor 457

If \(e\) is an odd multiple of 914, then \(n\) has at least two distinct simple prime divisors exceeding \(10^{12}\), each congruent to 1 modulo 1828. The analogous conclusion for an odd multiple of 764 holds with modulus 1528, under the same assumption on the repeated odd primes and without the condition \(e\equiv2\pmod4\).

For the first case set \(C=(3^{914}+1)/10\). Direct integer division gives \(\gcd(C,10\cdot1828)=1\), and \(2^{C-1}\not\equiv1\pmod C\) proves that \(C\) is composite. Every prime \(q\mid C\) gives 3 multiplicative order 4 or 1828 modulo \(q\). Order 4 would give \(q\mid3^2+1=10\), so \(q\equiv1\pmod{1828}\). For the second case use \(C=(3^{764}+1)/82\). The two possible orders are 8 and 1528, and order 8 forces \(q\mid3^4+1=82\). Again the cofactor is coprime to the removed factors and fails Fermat's test to base 2. In either case \(C\mid3^e+1\) divides \(2n\), so every prime factor of \(C\) is simple. Its compositeness therefore forces at least two different primes.

For each modulus \(s\), the [batch gcd checker](unitary_order_factor_scan.py) verifies that every integer \(sj+1\le10^{12}\) with \(j\ge1\) is coprime to the corresponding \(C\). For a block of width \(w\) it forms \(F(X)=\prod_{j=1}^w(X+sj+1)\) over \(\mathbb Z/C\mathbb Z\). Evaluation at \(X=swb\) gives the product of the entire block indexed by \(b\). A gcd with \(C\) checks all its entries at once, and direct division covers the final incomplete block.
