# External supply for prime factors congruent to seven modulo eight

Let \(n\) be unitary perfect and write \(e_p=v_p(n)\). Let \(S\) be any set of prime divisors of \(n\) congruent to 7 modulo 8. For a positive integer \(x\), put \(x_S=\prod_{q\in S}q^{v_q(x)}\).

For each \(q\in S\), define

\[
w(q)=
\begin{cases}
q^{e_q},&e_q\text{ even},\\
2^{v_2(q+1)}-1,&e_q\text{ odd}.
\end{cases}
\]

Let \(D\) consist of the odd prime divisors \(p\notin S\) with \(e_p\) odd for which \(p\) is a quadratic nonresidue modulo at least one \(q\in S\). Then

\[
\boxed{\prod_{q\in S} w(q)\ \le\ \prod_{p\in D}(1+p^{e_p})_S.}
\]

In particular the right-hand side is at least \(7^{|S|}\). The full weight of each even-exponent prime power in \(S\) appears in the stronger displayed bound. For a Mersenne prime of odd exponent the weight is the prime itself. The theorem holds for every binary exponent.

## Proof

The unitary divisor sum is \(\prod_{p\mid n}(1+p^{e_p})=2n\), where the product ranges over primes. Taking the part supported on \(S\) gives

\[
\prod_{q\in S}q^{e_q}=\prod_{p\mid n}(1+p^{e_p})_S.
\]

For \(q\equiv7\pmod8\), the residue 2 is a square modulo \(q\), while \(-1\) is a nonsquare. If \(q\mid1+p^{e_p}\), then \(p\) is a nonsquare modulo \(q\) and \(e_p\) is odd. This excludes the binary component at every exponent and shows that the product outside \(S\) equals the product over \(D\).

For an internal prime \(q\in S\) of even exponent, \((1+q^{e_q})_S=1\). For odd \(e_q\), let \(t=2^{v_2(q+1)}\) and \(z=(1+q^{e_q})_S\). The integer \(q+1\) divides \(q^{e_q}+1\), so \(t\mid q^{e_q}+1\). The factors \(t\) and \(z\) are coprime. Thus \(tz\le q^{e_q}+1\), and \((t-1)z\le q^{e_q}\) since \(z\ge1\). In both parity cases,

\[
w(q)(1+q^{e_q})_S\le q^{e_q}.
\]

Multiplying over \(S\) and cancelling the positive internal product in the balance proves the assertion. Each odd-exponent weight is at least 7 because \(8\mid q+1\). An even positive exponent gives \(q^{e_q}\ge49\).

The lower bound \(7^{|S|}\) is attained by the known unitary perfect number \(87360=2^6\cdot3\cdot5\cdot7\cdot13\) with \(S=\{7\}\). Only \(13+1\) contributes to the 7-part, giving external supply exactly 7.

The [Lean proof](UnitarySevenSupply.lean) derives the inequality from the original unitary-perfect predicate and the [unitary-divisor product identity](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean).
