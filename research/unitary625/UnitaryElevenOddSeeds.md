# Three exclusions for the binary exponent with odd core \(3^{11}\)

Suppose \(n\) is unitary perfect, \(v_3(n)=11\), and every odd prime other than 3 divides \(n\) to exponent at most one. If \(a=v_2(n)\) is odd, then

\[
9\nmid a,\qquad 11\nmid a,\qquad 13\nmid a.
\]

Together these exclusions cover \(109/429\) of the odd residue classes modulo \(2\cdot9\cdot11\cdot13\).

## The fixed prime factors

The odd prime factors forced by \(3^{11}+1\) and their successors are \(7,17,67,83,331,661\). Write \(Q\) for the other simple odd prime factors. Cancelling the six fixed primes in the unitary divisor sum gives

\[
(2^a+1)\,8192\prod_{p\in Q}(p+1)
=2^{a+1}6561\prod_{p\in Q}p.
\]

In particular the product of the abundance factors \(1+1/p\) is \((6561/4096)2^a/(2^a+1)\). Each prime in \(Q\) can occur only once across the binary component and all successors. The total exponent of 3 available on their product side is eight.

For an odd multiple \(a\) of \(d\), the integer \(2^d+1\) divides \(2^a+1\). Its factors and the primes obtained by following their successors are

| \(d\) | \(2^d+1\) | Simple primes forced immediately or through successors |
|---:|---:|---|
| 9 | \(27\cdot19\) | 5, 19 |
| 11 | \(3\cdot683\) | 5, 19, 683 |
| 13 | \(3\cdot2731\) | 5, 19, 683, 2731 |

The last two rows use \(683+1=4\cdot 3^2\cdot 19\) and \(2731+1=4\cdot683\). All three use \(19+1=4\cdot5\). A factor already supplied by the binary component is unavailable to any successor. The [Lean lemmas](UnitaryElevenOddSeeds.lean) verify the odd-multiple divisibility and cancellation from the stripped balance.

## Exhaustion

For \(a\ge128\) the abundance lies between \(L=(6561/4096)2^{128}/(2^{128}+1)\) and \(U=6561/4096\), including the lower endpoint. In each row the [path upper bound](unitary_eleven_seed_caps.py) forces \(11,23,31,43,47,61,127\). To check one prime, the calculation forbids it, includes all previously forced primes, and bounds the product of a completion. Each of these upper bounds is strictly below \(L\). There is one unused factor of 3 after all the forced successors in each row have been counted.

A missing prime in increasing order has the form \(2^i3^j m-1\), where \(i\ge1\), \(m\) is a product of distinct unused known primes, and \(j\) fits the remaining budget of threes. With \(k\) unused known primes and threes counted together, the product of unseen abundance factors above a least candidate \(x\ge5\) is bounded by

\[
\left(\frac{x+1}{x-1}\right)^k\frac{x+1}{x-3}.
\]

The [derivation](UnitaryElevenNineteen.md) assigns unknown primes to chains, bounds each chain by its initial prime, and sums the contributions of the chains whose initial prime is Mersenne. The bound decreases to 1. Every visited prefix either exceeds the allowed interval or lies strictly below \(L\), where the bound gives a finite cutoff for the next prime. The [exact replay](unitary_eleven_odd_seeds.py) covers all larger primes by that inequality.

| \(d\) | Prefixes visited | Maximum depth beyond the forced primes | Largest cutoff |
|---:|---:|---:|---:|
| 9 | 81,336 | 31 | 36,893,206,672,442,392,576 |
| 11 | 53,246 | 30 | 425,356,677,712,418,064 |
| 13 | 86,235 | 33 | 51,791,395,714,760,704 |

For the remaining odd multiples below 128, the same replay factors \(2^a+1\), \(3^{11}+1\), and each forced successor until it repeats a simple prime or terminates. Every simple prime must be reached from one of the two initial components. Indeed, following a simple prime to its supplier strictly increases the prime whenever the supplier is another simple prime. A finite support forces this chain to reach 2 or 3. In the terminating cases \(a=9,11,13\), the final exponents of 2 and 3 are respectively \((16,7),(18,7),(20,7)\); the balance requires \((a+1,11)\). Every other small case has a repeated simple prime. This finishes the three exclusions.
