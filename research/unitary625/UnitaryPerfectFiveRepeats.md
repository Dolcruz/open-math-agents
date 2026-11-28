# Five repeated odd primes at odd binary exponents

**Theorem.** If \(n\ne6\) is unitary perfect, \(v_2(n)\) is odd, \(9\nmid n\), and \(25\nmid n\), at least five different odd primes have squares dividing \(n\). If these primes are \(z_1<\cdots<z_k\), then

\[
                          \sum_{i>4}\frac1{z_i}>1/8192.
\]

Write \(g(p)=(p+1)/p\) and \(T(p)=(p+1)/(p-1)\). Use the reciprocal bounds after the first, second and third repeated primes and the prime-path description in the preceding proof. All simple odd primes except 3 are 1 modulo 3, the binary factor already supplies 3, and the binary exponent is at least 10. [Three reciprocal bounds](UnitaryPerfectOddExponent.md) · [Complete calculation](unitary_odd_prefix.py)

Suppose the sum after the fourth prime is at most \(d=1/8192\). Put \((z,y,r,w)=(z_1,z_2,z_3,z_4)\). The preceding theorem gives \(w<8192\), \(r<307\), and \(y<89\), by comparing \(1/8192+d,2/307+d,3/89+d\) with \(1/4096,1/150,1/28\), respectively. For each triple \((z,y,r)\), apply the previously proved smooth-end estimate with all further reciprocal mass bounded by \(h=1/w+d\). The necessary conditions include

\[
        1/y+1/r+h>1/28,\qquad 1/r+h>1/150.
\]

The bound decreases as \(w\) increases. The refined multiplier test for a triple is used only when \(w>104\), which makes every other repeated prime larger than all multipliers tested. The certificate checks 3,123 triples and needs to evaluate 1,316 individual quadruples. For 1,014 of these it uses the following refinement.

For each specified repeated prime \(b\), split its exponent into \(2,3,\ge4\). When the exponent \(e\) is known, factor the forced seed \(b^e+1\). For each resulting prime outside the four bases and below 8192, its reciprocal exceeds the allowance for every further repeated prime. It is therefore simple. For each such prime \(p\), also factor \(p+1\) and continue. A duplicate source of a simple prime or any source of 3 is impossible. At an unclassified prime of size at least 8192 the calculation stops this chain. It leaves that prime in the general path and reciprocal estimates. Every forced simple prime is already supplied, either by a seed or by a forced simple successor. Multiply their exact \(g\)-factors and remove them from the path calculation. Factorizations of all seeds are checked by Lucas certificates.

Enumerate the remaining simple primes at most 43 in increasing order. A prime \(p\) can be included only if every odd factor of \(p+1\) outside the repeated bases is simple, present and still unused, with multiplicity one. Record the resulting simple set and its available primes. For any larger path whose end uses one of the available primes \(c\), bound its weight at the admissible integers \(q\equiv-1\pmod{2c}\) with \(q>43\). Each \(c\) can occur at most once. Every unexamined \(q\) at or above a given point contributes at most \(T(q)\) evaluated at that point.

For ends involving only the specified repeated primes, the earlier finite smooth enumeration and complete geometric tail apply. If \(v_b(n)=e\) is fixed, subtract every copy of \(b\) already supplied by seeds, forced successors or selected small simple successors. Each enumerated end \(q\) uses \(v_b(q+1)\) copies. The largest possible product of the end weights within this remaining budget is computed by a finite knapsack recurrence. Taking the least of the bounds for the different fixed bases preserves the upper estimate. Ends involving an unspecified repeated prime are bounded by the same reciprocal-loss inequality as before; this includes arbitrary numbers of such primes.

The finite smooth split is at \(2^{14}\), or \(2^{18}\) when the first bound reaches two. All larger smooth terms are retained through their geometric sum. Every branch collides or has abundance strictly below two. This contradicts the defining unitary-divisor identity and proves the theorem.
