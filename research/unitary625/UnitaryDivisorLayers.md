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

### The total multiplicity when two or more primes occur

For even \(a\), write \(b=\prod_{i=1}^k q_i^{e_i}\), with distinct prime bases and positive exponents. The number \(E\) of divisors supported on an even number of primes satisfies
\[
  1+\sum_{i<j} e_i e_j\le E\le h+1 .
\]
The upper bound counts the positive-correction groups, of which at most one is uncharged. If \(k\ge2\), then \(e_1+e_2\le1+e_1e_2\), and the terms \(e_1e_i\) for \(i>2\) pay for all remaining exponents. Consequently
\[
                      \Omega(b)\le h+1\qquad(k\ge2).
\]
For odd \(a\), the earlier divisor bound already gives \(\Omega(a)\le h\). In particular, for any unitary perfect number with \(s\ge1\), the fixed-level bound below for the multiplicity of a *single* prime also bounds the *total* multiplicity of the odd part, with the same constant.

The divisor count has a sharper parity dependence. Expanding the two products gives
\[
  2E=\prod_i(1+e_i)+\prod_i(1-e_i).
\]
For positive even \(k\) this proves \(\tau(b)\le2(h+1)\). For odd \(k\ge3\), each of the \(k\) supports of size \(k-1\) contributes to \(E-1\). The arithmetic-geometric mean inequality gives
\[
  k\bigl(\textstyle\prod_i e_i\bigr)^{(k-1)/k}
     \le\sum_i\prod_{j\ne i}e_j\le h .
\]
Therefore \(\tau(b)\le2(h+1)+(h/k)^{k/(k-1)}\). All of these estimates are independent of the dyadic level \(s\).

### Chains with different multipliers

Suppose \(m_{j+1}=m_j u_j\) for \(0\le j<N\), where each \(u_j\) is odd, and \(m_N\mid a\) with odd quotient. The number of indices with \(m_j\ge3\), \(m_j+1\) composite and \(u_j\ge2\) is at most \(h\). The quotients \((2^{m_{j+1}}+1)/(2^{m_j}+1)\) telescope, and their product divides \(2^a+1\). Assign these integer factors to separate groups in the source partition. Each indicated factor has positive odd remainder, while the product of all the odd remainders divides \(c\). This argument also applies to arbitrary geometric quotients whose **product** divides \(2^a+1\). Individual divisibility alone would not provide simultaneous charges. Both statements are formalized in [UnitaryLayerBudget.lean](UnitaryLayerBudget.lean).

## The power of three in the binary exponent

For every unitary perfect number \(n\),
\[
       n\ne87360\quad\Longrightarrow\quad v_3(v_2(n))\le h.
\]
At \(87360=2^6\cdot3\cdot5\cdot7\cdot13\), the left side of the inequality is 1 and \(h=0\). The unitary divisor sum is \(65\cdot4\cdot6\cdot8\cdot14=2\cdot87360\).

An earlier competition proof by drdedge derives the same forced prime chain and excludes it for \(m\ge28\), giving \(v_3(a)\le h+4\). The argument below handles every \(m\ge3\) and accounts for the small initial sources, identifying the unique exceptional number. [drdedge, formal proof of the earlier ternary bound](https://github.com/lefttosolve2/open-math-agents/blob/3b18bad765339008102c06f8a7a18ac6f8b0dcf2/reductions/Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.lean)

To prove the bound, let \(m\ge3\), \(x=2^m\) and \(C=(x^3+1)/(x+1)=x^2-x+1\). Every source of this form consumes at least one odd prime factor of the repeated core. Otherwise its group would have Euler product \(x^2/C=(1+1/x)/(1+1/x^3)<1+1/x\), so all primes in the group would exceed \(x\). Every prime dividing \(C\) belongs to the group. Since \(1<C<x^2\), its least prime factor exceeds \(x\), forcing \(C\) itself to be prime.

Put \(R_t=1+2^t(x-1)\). We have \(R_m=C\) and \(R_{t+1}+1=2R_t\). For \(1\le t<m\), the integer \(R_t\) is odd, lies strictly between 1 and \(x^2\), and every prime factor belongs to the group once \(R_{t+1}\) does. Descending induction forces every \(R_1,\ldots,R_m\) to be prime.

This is impossible for every \(m\ge3\). For \(3\le m\le9\), respective composite witnesses are \(R_1,R_3,R_1,R_2,R_1,R_1,R_1\), with values \(15,121,63,253,255,511,1023\). For \(m\ge10\) with \(10\nmid m\), the order of 2 modulo 11 is ten. Since \(x-1\not\equiv0\pmod{11}\), some \(1\le t\le10\) gives \(11\mid R_t\), and \(R_t>11\). For \(10\mid m\), write \(m=5k\), \(k\ge2\), and take \(t=2k-1\). Modulo \(2^k+1\) we have \(x\equiv-1\) and \(2^{t+1}\equiv1\). Thus \(2^k+1\) is a proper divisor of \(R_t\).

The threshold is exact for closed groups. At \(m=0,1,2\) the respective groups \(\varnothing,\{3\},\{7,13\}\) give exactly the required Euler products \(1,4/3,16/13\). The Lean theorem `cubic_obstruction_iff` characterizes all starting exponents. The final `exceptional_set` theorem proves the set equality and verifies the unitary divisor sum of 87360.

Now write \(a=B3^e\). If \(B\ge3\), the \(e\) successive cubic quotients beginning at \(B\) each consume one unit. If \(B=1\) and \(e\ge1\), the initial factor \(2^3+1=9\) itself consumes a unit because a product of distinct simple odd primes is squarefree. The remaining \(e-1\) cubic quotients begin at 3.

For \(B=2\), \(e\ge2\), the initial binary factor \(2^{18}+1=5\cdot13\cdot37\cdot109\) consumes at least two units. One comes from \(109\). Without an odd remainder, its successors force 5 and 11 into its group, and both supply 3. A second comes from \(5\cdot37\). Without an odd remainder, the path \(37\to19\to5\) would supply another 5 in addition to the one in the original source. These contradictions use disjoint sources. The remaining \(e-2\) cubic quotients begin at 18.

The only possible exception has \(a=6\) and \(h=0\). Its binary factor \(65\) forces 5 and 13 and then 3 and 7, all simple. Their Euler factors already give \(128/65\), exactly the full product allowed by the unitary divisor identity. Any additional odd prime would increase that product. Hence \(n=87360\). The complete argument, including this classification, is in [UnitaryCubicLayers.lean](UnitaryCubicLayers.lean).

## Missing predecessors in longer geometric quotients

For an even \(m\ge4\), suppose \(m+3\) and \(2^{m+2}-3\) are composite. Then every integral geometric quotient \((2^{mu}+1)/(2^m+1)\) with odd \(u\ge3\) consumes a unit. For the first possible Mersenne endpoint \(M=2^{m+1}-1\), a parent \(p\) would have \(p+1\) an even multiple of \(M\). Since \(2M-1\) is composite, \(p+1\ge4M\). This improves the path bound at \(M\) to \(2(M+1)/(2M-1)\). With \(x=2^m\), this is \(4x/(4x-3)\). All other possible Mersenne exponents exceed \(m+3\); their combined path bound is at most \(32x/(32x-3)\). The product of these bounds is strictly below \((1+1/x)/(1+1/x^u)\) for \(x\ge16\). This excludes a zero odd remainder. In particular, every \(m\equiv6\pmod{30}\) works: \(3\mid m+3\) and \(11\mid 2^{m+2}-3\), both properly. The [Lean source](UnitaryPredecessorGap.lean) proves the forest inequality and its progression consequence for every multiplier.

## A bound independent of the prime

Suppose \(s\ge1\). For the divisor \(d=q^{j+1}\), the sign is negative and \(m=Bq^j\). Whenever \(m+1\) is composite, its Mersenne number is composite too, so this divisor costs one unit. For any odd prime \(q\) take \(L=Bq+1\). For \(j=1+t\varphi(L)\), \(t\ge1\), Euler's theorem gives \(L\mid Bq^j+1\), and the latter is strictly larger than \(L\). The \(h+1\) indices with \(1\le t\le h+1\) give
\[
 v_q(b)\le 1+(h+1)\varphi(Bq+1).
\]
For \(q\nmid B+1\), take instead \(L=B+1\) and \(j=t\varphi(L)\) to obtain \(v_q(b)\le(h+1)\varphi(B+1)\). The primes dividing \(B+1\) form a fixed finite set, for which the preceding bound applies. Taking the maximum gives a uniform bound for \(v_q(b)\). Combining it with \(2^{\omega(b)}\le h+2\) bounds \(\Omega(b)\). These bounds leave open the size of the prime bases and the possible values of \(s\).

If an odd integer \(\ell>1\) divides \(s\), take \(j=\ell t\) for \(0\le t\le h\). Then \(m=(2^{s/\ell}q^t)^\ell\), and \(m+1\) is composite. Thus \(v_q(b)\le\ell h\) simultaneously for all \(q\). At \(s=20\), this gives \(v_q(b)\le5h\). For \(c=3^7\), the successors \(137+1\) and \(23+1\) in the obligatory chain \(3^7\to547\to137\to23\) already use two factors of 3 outside the binary groups. Hence \(h\) can be replaced by five in this last argument: \(q^{26}\nmid b\) for every odd prime \(q\).

A prior [competition proof by drdedge](https://github.com/lefttosolve2/open-math-agents/pull/47451) gives the stronger conclusion \(b=1\) for this particular \(3^7\), \(s=20\) case. Its general lemma treats \(a=T b\) for \(T\ge100\) with \(T+1\) composite and \(b\) odd. It splits the five remaining threes between two groups and certifies the exclusions near \(3/2\) and \(9/8\). The bounds for arbitrary repeated odd components above do not require those finite exclusions.

## Removing the dependence on the size of the dyadic level

Let \(s\ge1\), write \(r=v_2(s)\), and put \(F_r=2^{2^r}+1\). For **every** odd prime \(q\),
\[
 v_q(b)\le (h+1)\max(4,F_r-1).
\]
Only \(r\) appears on the right. Thus one bound covers infinitely many values of \(s\).

For \(r\ge1\), \(F_r\equiv2\bmod3\); choose a prime \(\ell\mid F_r\) congruent to 2 modulo 3. Since \(s/2^r\) is odd, \(B\equiv-1\bmod\ell\). If \(q\ne\ell\), use \(j=t(\ell-1)\) for \(1\le t\le h+1\). The integer \(Bq^j+1\) is a proper multiple of \(\ell\) and each corresponding divisor \(q^{j+1}\) costs a unit. If \(q=\ell\), then \(B\equiv1\bmod3\) and \(q\equiv-1\bmod3\). Every odd \(j\ge1\) works, now with divisor 3. For \(r=0\), \(s\) is odd and \(B\equiv-1\bmod3\). For \(q\ne3\) take even positive \(j\). For \(q=3\) choose \(1\le j_0\le4\) with \(s+3j_0\equiv2\bmod4\). Since \(3\equiv2^3\bmod5\), every \(j=j_0+4t\), \(0\le t\le h\), makes \(B3^j+1\) a proper multiple of 5. In each case the last index \(j\) bounds \(v_q(b)\), since \(h+1\) charged indices cannot all occur.

**Fermat factors restrict the prime bases.** For \(k\ge1\), set \(D_k=\max(4,2^{2^{k-1}})\). Suppose an odd prime \(q\) occurs in \(a=v_2(n)\) with exponent \(e>(h+1)D_k\). Then \(a=2^s q^e\), where \(s>0\) and \(2^k\mid s\). Indeed, odd \(a\) is excluded by its divisor bound, a second odd prime is excluded by \(e\le h+1\), and \(v_2(s)<k\) is excluded by the preceding inequality. For every prime \(p\mid F_i\) with \(0\le i<k\), either \(q=p\) or the multiplicative order of \(q\bmod p\) is odd.

To prove the order assertion, \(\operatorname{ord}_p(2)=2^{i+1}\), so \(2^s\equiv1\bmod p\). Moreover \(2^s\ge2^{2^k}>F_i\). If the order of \(q\) is an even integer \(d\), take \(j=d/2+td\), \(0\le t\le h\). Then \(q^j\equiv-1\bmod p\). Each \(2^s q^j+1\) is a proper multiple of \(p\), and its layer has to be charged. The last \(j\) is less than \((h+1)(p-1)\le(h+1)D_k<e\), which exceeds the available budget.

For \(k=5\), the five primes \(3,5,17,257,65537\) have multiplicative groups of power-of-two order. Thus for \(e>65536(h+1)\) one has
\[
   32\mid s,\qquad q\equiv1\pmod{4294967295},\qquad q\ge94489280491 .
\]
The possibility that \(q\) equals one of the five is excluded by another of the five: use 5 for \(q=3\) and 3 for the others. To check the last bound, the integers \(1+t(2^{32}-1)\) for \(1\le t\le21\) have proper factors in \(\{2,7,11,13,31,37,43,83,5113,62549\}\). The single allowed residue class accounts for a proportion \(2^{-31}\) of all primes, by the prime number theorem in arithmetic progressions.

There is also a density consequence. For fixed \(h\), let \(S_E\) consist of primes that can occur in a binary exponent to multiplicity greater than \(E\) for some unitary perfect number with \(\Omega(c)\le h\). Then
\[
 \lim_{E\to\infty}\limsup_{x\to\infty}
 \frac{\#\{q\in S_E:q\le x\}}{\pi(x)}=0.
\]
Choose one prime divisor \(p_i\) of each \(F_i\), \(0\le i<k\). The Fermat numbers are pairwise coprime. In the cyclic unit group modulo \(p_i\), the proportion of elements of odd order is \(2^{-v_2(p_i-1)}\le2^{-(i+1)}\). The exceptional \(q=p_i\) contribute finitely many primes for fixed \(k\). For \(E=(h+1)D_k\), the Chinese remainder theorem and the prime number theorem in fixed arithmetic progressions bound the upper relative density by \(2^{-k(k+1)/2}\). Taking \(k\) arbitrarily large gives the claim. This conclusion concerns the proportion of possible prime bases; finiteness of the unitary perfect numbers remains open.

In fact the possible prime bases have **convergent reciprocal sum** if the multiplicity grows with the base. Fix \(h\) and \(\varepsilon>0\). Consider primes \(q\) for which some unitary perfect number with \(\Omega(c)\le h\) has \(v_q(a)>(\log q)^\varepsilon\). Their sum of \(1/q\) is finite.

For \(x\le q<2x\), choose the largest \(k\) with \((h+1)D_k<(\log x)^\varepsilon\); it exists for sufficiently large \(x\). The preceding proof restricts the primes to at most \(\varphi(M)2^{-k(k+1)/2}\) reduced classes modulo \(M=\prod_{i<k}p_i\). Here \(M\le\prod_{i<k}F_i=2^{2^k}-1\le(\log x)^{2\varepsilon}<x\), so the exceptional primes \(p_i\) lie below \(x\). The Brun–Titchmarsh inequality bounds the count in all these classes together by \(O_\varepsilon(x\,2^{-k(k+1)/2}/\log x)\). For fixed \(h,\varepsilon\) we have \(k=\log\log\log x/\log 2+O_{h,\varepsilon}(1)\). At \(x=2^t\), the contribution to the reciprocal sum is therefore \(O_{h,\varepsilon}(t^{-1}\exp(-c_0(\log\log t)^2))\) for an absolute \(c_0>0\). Summability follows by substituting \(y=\log t\) in the integral test. [Montgomery and Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

## A uniform bound for each prime, at every dyadic level

For every odd prime \(q\), set \(k=v_2(q-1)\) and \(Y=2^{2^k}\). For every unitary perfect number \(n\),
\[
               v_q\bigl(v_2(n)\bigr)\ \le\ (h+1)(q+Y-1).
\]
This bound depends only on \(q\) and the number \(h\) of repeated odd prime factors counted with multiplicity. In particular, for fixed \(h\) and a finite set \(Q\) of odd primes, the odd part of \(v_2(n)\) takes only finitely many values if its prime factors all lie in \(Q\). This holds even when the dyadic level \(s=v_2(v_2(n))\) is allowed to vary without bound.

If \(s=0\), every positive index \(j< v_q(a)\) has \(q^j+1\) even and at least four. Each of these indices costs a unit of \(h\), so \(v_q(a)\le h+1\). If \(s>0\) and \(2^k\nmid s\), the preceding bound with \(r=v_2(s)<k\) suffices.

It remains to treat \(s=2^k t\) with \(t>0\). Since \(2^{k+1}\mid Y\) and \(q\not\equiv1\bmod 2^{k+1}\), some prime \(p\mid q+Y\) satisfies \(p\not\equiv1\bmod 2^{k+1}\). Otherwise their product with multiplicities would equal one modulo \(2^{k+1}\). This \(p\) is odd and does not divide \(q\). Write \(p-1=2^r w\) with \(w\) odd. Then \(r\le k\), and Fermat's little theorem gives \(Y^w\equiv1\bmod p\). We also have \(q\equiv -Y\bmod p\) and \(2^s=Y^t\). The positive odd integer \(j_0=w+(w-1)t\) satisfies
\[
                  2^s q^{j_0}\equiv -Y^{t+j_0}=-Y^{w(t+1)}\equiv-1\pmod p .
\]
Take the representative \(1\le j\le p-1\) of \(j_0\bmod(p-1)\). At every index \(j+i(p-1)\) the number \(2^s q^{j+i(p-1)}+1\) has the proper divisor \(p\), since \(p\le q+Y<2^s q+1\). Among the first \((h+1)(p-1)\) positive indices this supplies \(h+1\) charged indices. Thus \(v_q(a)\le(h+1)(p-1)\le(h+1)(q+Y-1)\).

**Finiteness criterion.** The full conjecture is equivalent to the existence of integers \(H,S\) and a finite set \(Q\) of primes such that every unitary perfect number satisfies
\[
             \Omega(c)\le H,\qquad v_2(a)\le S,\qquad
             \{q \text{ odd prime}:q\mid a\}\subseteq Q .
\]
Indeed, on this family \(a\) is at most \(2^S\) times a finite product over \(Q\), by the fixed-prime bound. Subbarao and Warren proved that \(n\) has at most \(a+2\) distinct prime factors and that only finitely many unitary perfect numbers have any specified number of distinct prime factors. Conversely, a finite family has finite maxima and uses only finitely many prime bases. The three bounds themselves remain open in general. [Subbarao and Warren, *Unitary perfect numbers*](https://doi.org/10.4153/CMB-1966-018-4)

## A sieve over all small odd primes

Whenever \(p<q\) are odd primes and \(q\) is a primitive root modulo \(p\), every unitary perfect number satisfies
\[
                     v_q(a)\le(h+1)(p-1).
\]
In fact \(2^s\) is a unit modulo \(p\), so some \(1\le j\le p-1\) satisfies \(q^j\equiv-2^{-s}\bmod p\). Every positive index in the same residue class gives a proper divisor \(p\) of \(2^s q^j+1\). The charge bound gives the result for every \(s\), including zero.

This gives a stronger reciprocal-sum estimate. Write \(\log_i x\) for the natural logarithm iterated \(i\) times and consider sufficiently large \(x\) that these quantities are positive. There is an absolute constant \(D\) with the following property. For each \(H\), the primes \(q\) for which some unitary perfect number has \(h\le H\) and
\[
             v_q(a)>D(H+1)(\log_3 q)(\log_4 q)
\]
have convergent sum of reciprocals.

For odd primes \(p\le z\) the fraction of reduced classes that are primitive roots is \(\rho_p=\varphi(p-1)/(p-1)\). We first show that \(\sum_{3\le p\le z}\rho_p\gg z/\log z\). The bound \(-\log(1-1/r)\le 2/r\) gives
\[
 \sum_{3\le p\le z}-\log\rho_p
 \le 2\sum_{r\le z}\frac{1}{r}\#\{3\le p\le z:p\equiv1\bmod r\},
\]
where both indices run over primes. For \(r\le\sqrt z\), Brun–Titchmarsh bounds the count by \(4z/((r-1)\log z)\), and \(\sum_{r\ge2}1/(r(r-1))\le1\). Each \(p-1\) has at most one prime factor larger than \(\sqrt z\), giving a further \(O(\pi(z)/\sqrt z)\). The prime number theorem bounds the average of \(-\log\rho_p\) by an absolute constant. The arithmetic-geometric mean inequality now gives the claimed lower bound for the sum of the \(\rho_p\).

In \(x\le q<2x\), choose \(z=D(\log_3 x)(\log_4 x)\) and \(M=\prod_{3\le p\le z}p\). Every exceptional \(q\) must avoid the primitive roots modulo each of these primes. By the Chinese remainder theorem the allowed fraction of reduced classes is
\[
             \prod_{3\le p\le z}(1-\rho_p)\le \exp(-c z/\log z)
\]
for some absolute \(c>0\). Since \(\log M\le z\log z=o(\log x)\), Brun–Titchmarsh on these classes bounds the count in the interval by \(O(x\exp(-c z/\log z)/\log x)\). For a sufficiently large absolute \(D\), the exponential factor is at most \(\exp(-2\log_3 x)=1/(\log_2 x)^2\). Summing dyadically reduces the reciprocal sum to \(\sum_{t\ge3}1/(t(\log t)^2)\), which converges. [Montgomery and Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

The [source partition](UnitarySourcePartition.lean) proves an exact integral factorization by successively removing the largest simple odd prime. The [geometric threshold estimates](UnitaryGeometricTail.lean) and [counting argument](UnitaryLayerBudget.lean) prove the budget for every actual unitary perfect number, starting from the competition's unitary divisor formula. The [fixed-prime multiplicity theorem](UnitaryPrimeMultiplicity.lean) applies it for every odd prime power dividing \(v_2(n)\). The [finiteness criterion](UnitarySmoothExponent.lean) combines it with the Subbarao–Warren estimates. The [primitive-root obstruction](UnitaryPrimitiveRootSieve.lean), [cyclotomic inequalities](UnitaryDivisorLayers.lean), and [congruence and subgroup estimates](UnitaryFermatSieve.lean) have separate Lean proofs. The general divisor counts and the analytic density and summability conclusions above have proofs on paper.
