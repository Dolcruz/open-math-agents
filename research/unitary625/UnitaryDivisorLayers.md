# Divisors of the binary exponent of a unitary perfect number

Let \(n\) be even and unitary perfect, let \(a=v_2(n)\), and write \(a=2^s b\) with \(b\) odd. Put
\[
 c=\prod_{p\text{ odd},\,v_p(n)\ge2}p^{v_p(n)},\qquad h=\Omega(c).
\]
Here \(\Omega\) counts prime factors with multiplicity and \(\tau\) counts positive divisors.

**Theorem.** If \(a\) is odd, then \(\tau(a)\le h+1\). If \(s\ge1\), then \(2^{\omega(b)}\le h+2\). If \(b\) has at least two distinct prime divisors, each \(v_q(b)\le h+1\). For fixed \(s\) and \(h\), the total number \(\Omega(b)\) is bounded independently of \(n\) and of the primes dividing \(b\).

## Groups of simple prime factors

Write \(B=2^s\). For each \(d\mid b\) put \(C_d=\Phi_{2d}(2^B)\). Their product is \(2^a+1\). The unitary divisor identity is
\[
 (2^a+1)\prod_{p\mid n,\,p\ {\rm odd}}(p^{v_p(n)}+1)=2n .
\]
Each odd prime \(p\) with \(v_p(n)=1\) occurs in exactly one source on the left, with multiplicity one. Attach all such primes dividing \(C_d\) to \(d\); recursively attach each simple odd prime dividing \(p+1\) for an attached \(p\). The groups \(T_d\) are disjoint. Indeed each simple prime has a unique source, and odd divisors of \(p+1\) are smaller than \(p\). Some simple primes can descend from the repeated odd components and then belong to none of these groups.

For each \(d\), let \(H_d\) count the prime factors with bases dividing \(c\), counted with multiplicity, in \(C_d\prod_{p\in T_d}(p+1)\). These products draw on disjoint sources in the unitary identity, so \(\sum_d H_d\le h\). When \(H_d=0\), cancellation of all the odd factors gives
\[
 A_d=\prod_{p\in T_d}(1+1/p)=2^{t_d}/C_d
\]
for a nonnegative integer \(t_d\). Each \(A_d\ge1\), and the product over any set of groups is strictly less than 2 by the unitary identity.

If \(H_d=0\), the group is closed under odd prime divisors of every successor \(p+1\). Choose one such divisor for each \(p\) that has one. Unique supply partitions the vertices into paths ending at primes \(u=2^i-1\). In the reverse direction a step from \(u\) to \(p\) satisfies \(p\ge2u-1\). With \(W(u)=(u+1)/(u-1)\), the inequality \((1+1/u)W(p)\le W(u)\) telescopes along the path. Thus \(A_d\) is bounded above by the product of \(W(u)\) over its Mersenne endpoints. This path estimate and an odd-threshold version of the following tail argument appear in [VestigeClub's competition proof](https://github.com/lefttosolve2/open-math-agents/pull/52757).

## Size of a cyclotomic factor

Set \(m=Bd/\operatorname{rad}(d)\), \(X=2^{-m}\), \(R=C_d/2^{B\varphi(d)}\), and \(k=\omega(d)\). With \(\operatorname{rad}(1)=1\), Möbius inversion gives
\[
 D=R^{(-1)^k}=\prod_{e\mid\operatorname{rad}(d)}(1+X^e)^{\mu(e)}.
\]
For \(m\ge2\), \(1+7X/8\le D\le1+X\), and the upper inequality is strict for \(d>1\). To see the lower bound, keep the factor \(1+X\), discard the remaining numerator factors, and use \(\prod_j(1+z_j)^{-1}\ge1-\sum_j z_j\). All remaining exponents are at least three, so the discarded denominator costs at most \(X^3/(1-X)\); expand using \(X\le1/4\). For strictness at the upper end, the least prime \(\ell\mid d\) supplies a denominator \(1+X^\ell\). All further numerator exponents exceed \(\ell\). Their product is at most \((1-S)^{-1}\), where \(S\le X^{\ell+1}/(1-X)\le X^\ell/3\). Thus \((1-S)^{-1}<1+X^\ell\). At \(d=1\) the identity gives \(D=1+X\).

Suppose first that \(m\ge2\) and \(k\) is even. If the group has \(H_d=0\), then \(A_dD\) is an integral power of 2, possibly with negative exponent. It exceeds one since \(D>1\) and \(A_d\ge1\). Hence \(A_d\ge2/D\ge8/5\). There is room for at most one such group.

Now let \(m\ge2\) and \(k\) be odd. If \(H_d=0\), then \(A_d/D\) is a power of 2. Since both quantities lie in \([1,2)\), \(A_d=D\). Every vertex \(p\) therefore satisfies \(1+1/p\le A_d<1+2^{-m}\), giving \(p>2^m\). Mersenne endpoints have odd exponents \(i\) here: a prime \(2^i-1>3\) has odd prime exponent. Since \(W(2^i-1)=(1-2^{1-i})^{-1}\), the product for a set of endpoints is at most \(1/(1-\sum_i2^{1-i})\) whenever the sum is less than one. At odd \(m\ge3\), possible exponents begin at \(m+2\), giving sum at most \(2X/3\). Its product bound is strictly below \(1+7X/8\). At even \(m\), omission of \(i=m+1\) makes the sum at most \(X/3\), with the same consequence. We have proved:

* At odd \(m\ge3\) every odd-\(k\) group uses at least one unit of \(h\).
* At even \(m\) each odd-\(k\) group either uses a unit or contains the simple prime \(2^{m+1}-1\). For a given \(m\) at most one group can contain this prime.

## Counting divisors

For odd \(a\), the squarefree \(d>1\) have \(m=1\). Here \(C_d\equiv3\bmod8\), by the Möbius identity on the integers \(2^e+1\): only the term \(e=1\) differs from 1 modulo 8, and \(3^{-1}\equiv3\bmod8\). Every prime divisor of \(2^a+1\) is 1 or 3 modulo 8 since \(-2\) is a square modulo that prime. Choose \(r\mid C_d\) congruent to 3 modulo 8. If \(r\mid c\), then \(H_d>0\). Otherwise \(r\) is simple, and \(r=3\) is impossible because \(C_1=3\) already supplies it. If \(r\equiv2\bmod3\), then \(3\mid r+1\). If \(r\equiv1\bmod3\), the odd integer \((r+1)/4\) is 2 modulo 3, so it has a prime divisor \(t\equiv2\bmod3\). Either \(t\mid c\), or \(t\) is in the same group and \(3\mid t+1\). In both cases any new occurrence of 3 forces it to be repeated. This proves \(H_d>0\) for every squarefree \(d>1\). The squarefree residue argument also appears in [VestigeClub's three-factor proof](https://github.com/lefttosolve2/open-math-agents/pull/52972).

If \(3\mid c\), then \(H_1>0\), and at most one nonsquarefree group can be uncharged by the size estimates. If 3 is simple, then \(A_1=4/3\) and every other group has \(A_d<3/2\), excluding the possible uncharged positive correction. Thus at most one divisor is uncharged in either case. This gives \(\tau(a)\le h+1\).

For even \(a\), the same estimates give
\[
 \tau(b)\le h+1+
 \#\{m=Bv:\ v\mid b/\operatorname{rad}(b),\quad 2^{m+1}-1\text{ is simple in }n\}.
\]
Indeed there is at most one uncharged even-\(k\) divisor and at most one uncharged odd-\(k\) divisor at each \(m\). Restricting to the squarefree divisors, all at \(m=B\), gives \(2^{\omega(b)}\le h+2\). If \(q^e r\mid b\) for distinct primes \(q,r\), use the \(e\) positive-correction divisors \(q^i r\), \(1\le i\le e\): at most one is uncharged. This proves \(e\le h+1\).

## A bound independent of the prime

Suppose \(s\ge1\). For the divisor \(d=q^{j+1}\), the sign is negative and \(m=Bq^j\). Whenever \(m+1\) is composite, its Mersenne number is composite too, so this divisor costs one unit. For any odd prime \(q\) take \(L=Bq+1\). For \(j=1+t\varphi(L)\), \(t\ge1\), Euler's theorem gives \(L\mid Bq^j+1\), and the latter is strictly larger than \(L\). The \(h+1\) indices with \(1\le t\le h+1\) give
\[
 v_q(b)\le 1+(h+1)\varphi(Bq+1).
\]
For \(q\nmid B+1\), take instead \(L=B+1\) and \(j=t\varphi(L)\) to obtain \(v_q(b)\le(h+1)\varphi(B+1)\). The primes dividing \(B+1\) form a fixed finite set, for which the preceding bound applies. Taking the maximum gives a uniform bound for \(v_q(b)\). Combining it with \(2^{\omega(b)}\le h+2\) bounds \(\Omega(b)\). These bounds leave open the size of the prime bases and the possible values of \(s\).

If an odd integer \(\ell>1\) divides \(s\), take \(j=\ell t\) for \(0\le t\le h\). Then \(m=(2^{s/\ell}q^t)^\ell\), and \(m+1\) is composite. Thus \(v_q(b)\le\ell h\) simultaneously for all \(q\). At \(s=20\), this gives \(v_q(b)\le5h\). For \(c=3^7\), the successors \(137+1\) and \(23+1\) in the obligatory chain \(3^7\to547\to137\to23\) already use two factors of 3 outside the binary groups. Hence \(h\) can be replaced by five in this last argument: \(q^{26}\nmid b\) for every odd prime \(q\).

The accompanying [Lean file](UnitaryDivisorLayers.lean) verifies the rational separation inequalities. The group construction, counting, and uniform conclusions above are mathematical proofs on paper.
