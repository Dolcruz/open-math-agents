# Six forced repeated prime divisors in the 607 branch

Let \(n\) be unitary perfect, and let \(S\) consist of the odd primes whose squares divide \(n\). Write \(k=|S|\), \(a=v_2(n)\), and put

\[
 P=\{3,5,7,19,31,223,607\},\qquad
 C=\{65537,4365089,58689313,38899171806337,731762088686190817,
                7941317009635833532183463618657\}.
\]

Assume the prime divisors of \(n\) below 2100 are precisely \(P\cup\{2\}\), that \(a\ge48\), and that every \(z\in S\) satisfies \(z\ge128\) and \(z\ge k+3\). Assume also

\[
 \prod_{z\in S}\frac{z+1}{z-2-k}\le\frac{2101}{2097},\qquad
 \prod_{z\in S}(1+5/z)>\frac{5001}{5000},\qquad
 65537^2\mid n,\quad 4365089\in S,\quad v_{65537}(n)\equiv16\pmod{32}.
\]

**Theorem.** Every prime in \(C\) belongs to \(S\), and \(k\ge7\). There is a prime \(z\in S\setminus C\) satisfying \(5707\le z<41000(k-6)\). The only possible additional prime divisor of \(n\) below 5707 is 3967. In the order displayed for \(C\), the exponents of its six primes are divisible respectively by \(16,2,8,16,4,16\). In particular \(n>10^{960}\).

The assumptions hold in the indicated competition branch. They restrict the theorem to a subfamily of unitary perfect numbers. [Formal problem statement](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3)

## Forced factors

The identity \(\prod_{p\mid n}(p^{v_p(n)}+1)=2n\) implies that every odd divisor of any component \(p^{v_p(n)}+1\) divides \(n\). If a prime is simple (has exponent one), its numerator factor is \(p+1\). Each simple odd prime can occur only once in the entire numerator. The primes of \(P\) are simple by the lower bound 128. The successors of 5 and 19 therefore use the only available factors of 3 and 5 respectively.

Since \(v_{65537}(n)\) is an odd multiple of 16, its successor is divisible by

\[
65537^{16}+1=2\cdot4365089\cdot58689313\cdot38899171806337
   \cdot731762088686190817\cdot7941317009635833532183463618657 .
\]

All five odd factors are prime. The displayed factors were obtained using [FactorDB](https://factordb.com/index.php?query=226049105920016995094321394181517456074248221133746444193737153). Exact multiplication and recursively checked Lucas primality certificates verify the identity independently.

The successors of 38899171806337 and 731762088686190817 are divisible by 23 and 131 respectively. Both are absent from \(n\). The successor of 7941317009635833532183463618657 is divisible by 3, already used by 5. Hence all three large factors are repeated.

If 58689313 had odd exponent, its successor would be divisible by \(58689313+1\), hence by 4339. A simple 4339 would give a second factor of 5. A repeated 4339 together with the five repeated primes already known would give \(k\ge6\). Its individual factor in the first product would then be at least \(4340/(4339-2-6)>2101/2097\), and all other factors are at least one. This proves that 4339 is absent and 58689313 has even exponent. More explicitly, the five already known repeated primes exclude 4339 whenever it divides \(n\), independently of the exponent of 58689313.

## Reciprocal sums and the small prime divisors

Write \(Y_C=\prod_{p\in C}(1+5/p)\), \(H_C=\sum_{p\in C}1/p\), and \(h=\sum_{z\in S\setminus C}1/z\). Direct multiplication gives \(Y_C<5001/5000\), so at least one other repeated prime is necessary. Each factor in the first product is \(1+(k+3)/(z-2-k)\). Keeping just the linear terms gives

\[
 h+H_C \le \frac4{2097(k+3)},\qquad
 h\le\frac4{20970}-H_C<\frac1{5706}.
\]

In the other direction, \(\prod_{z\in S\setminus C}(1+5/z)\le 1/(1-5h)\). This follows from \(1+x\le1/(1-x)\) and \(\prod(1-x_i)\ge1-\sum x_i\) for nonnegative \(x_i\) of sum less than one. The second product assumption yields

\[
 h>\frac{1-(5000/5001)Y_C}{5}>\frac1{41000}.
\]

The smallest of the \(k-6\) additional repeated primes therefore belongs to the stated interval.

Every prime divisor of \(n\) between 2100 and 5706 must be simple. For the least such prime \(q\), each odd divisor of \(q+1\) is smaller than \(q\), and all its odd prime factors must therefore belong to \(P\). They are simple and available at most once. The successors of \(P\) have already used \(3,5,7,19\), leaving \(31,223,607\). Enumerating \(q+1=2^i d\) with \(i\ge1\) and \(d\) a product of a subset of these last three gives just one prime in range, 3967. If it is present, the next simple prime using it is at least \(2\cdot3967-1>5706\). All other possibilities were covered by the same enumeration.

## Exponents and size

If \(v_p(n)=2^t u\) with \(u\) odd, then \(p^{2^t}+1\) divides the component \(p^{v_p(n)}+1\). Each row lists a forbidden odd prime divisor of \(p^{2^t}+1\) for successive \(t\), starting at zero.

| \(p\) | Witnesses, in order of \(t\) | Required divisor of \(v_p(n)\) |
|---|---|---:|
| 65537 | given congruence | 16 |
| 4365089 | 3 | 2 |
| 58689313 | 4339, 5, 17 | 8 |
| 38899171806337 | 23, 5, 113, 17 | 16 |
| 731762088686190817 | 131, 5 | 4 |
| 7941317009635833532183463618657 | 3, 5, 97, 593 | 16 |

Here 3 and 5 have already been used by other components. All other witnesses are absent prime divisors. Taking the product of these six minimum prime powers with \(2^{48}\prod_{p\in P}p\) gives a divisor of \(n\) with 961 decimal digits.

The exact rational bounds, the short enumeration and every exponent witness are reproduced by [the arithmetic checker](unitary_607_bounds.py). The [Lean certificate generator](unitary_607_certificates.py) uses [binary modular exponentiation](Unitary607Modular.lean) for its [primality certificates](Unitary607Primes.lean). The [Lean support proof](Unitary607Support.lean) deduces \(C\subseteq S\) and \(k\ge7\) directly from the integer balance and the indicated hypotheses.

## Exactly seven repeated odd primes

Write \(S=C\cup\{z\}\) with \(z\notin C\). The two rational product inequalities leave 3522 primes for \(z\), with smallest 5717 and largest 40823. Then

\[
 64\mid v_{4365089}(n),\qquad n>10^{1371}.
\]

In addition, either \(8\mid v_z(n)\), or \(v_z(n)\) is odd and \(z\in\{7933,8191,16381,19423,37633\}\).

For the first assertion, put \(t=v_2(v_{4365089}(n))\). For \(t=0,1,2,3,4,5\), the respective divisors of \(4365089^{2^t}+1\) are \(3,84589,87121,97,193,769\). The first duplicates the 3 supplied by \(5+1\). The last three are absent by the small-prime list. Neither 84589 nor 87121 belongs to the seven repeated primes. If either divides \(n\), its simple successor forces the absent prime 11 or 127 respectively. Hence \(t\ge6\). Replacing the exponent 2 by 64 in the six-prime divisor above yields a 1372-digit divisor of \(n\).

For the assertion on \(z\), write \(v_z(n)=du\) with \(d\) a power of two and \(u\) odd. For each candidate \(z\), the [successor checker](unitary_607_seeds.py) starts with \(z^d+1\) and the successors of the seven simple primes in \(P\). For each odd prime factor outside \(S\), it adds its successor once. A square factor, a duplicate contribution from distinct components, or a forced prime below 5707 outside \(P\cup\{3967\}\) excludes that candidate. The exact factor products and Lucas primality checks are replayed for every exclusion. For \(d=2,4\) all candidates are excluded. For \(d=1\) only the five displayed primes survive this test.
