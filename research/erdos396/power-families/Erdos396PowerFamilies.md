# Power families for Erdős problem 396

For a run of length \(L\), the question is whether some \(n\) satisfies

\[
 \prod_{j=1}^{L}(n+1-j)\ \bigm|\ \binom{2n}{n}.
\]

Consider endpoints \(n+1=c u^D\), with positive integer parameters. Suppose that for each \(1\le j\le L\) there is a positive divisor \(m_j\) of \(D\) such that \(c/j\) is an \(m_j\)-th power in \(\mathbb Q\). The factors of \(Y^{m_j}-1\), where \(Y=(c/j)^{1/m_j}u^{D/m_j}\), then factor \(c u^D-j\) over \(\mathbb Q\). This is the simultaneous smooth-value construction of Balog and Wooley. Its application to binomial divisibility also requires lower bounds for the number of carries when doubling \(n\). [Balog and Wooley, *On strings of consecutive integers with no large prime factors*](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

## How many exponents can share a prime?

Write \(W(a)=a/\varphi(a)\) and let \(P\) be the union of the prime divisors of the \(m_j\). Put \(W(P)=\prod_{p\in P}p/(p-1)\). For every \(L\ge1\),

\[
 \prod_{j=1}^L W(m_j)\le C_L W(P),\qquad
 C_L=\prod_{p\ {\rm prime},\,2^p\le L}
 \left(\frac p{p-1}\right)^{\lfloor L^{1/p}\rfloor-1}.
\]

Indeed, if \(p\mid m_j\), then \(v_\ell(j)\equiv v_\ell(c)\pmod p\) at every prime \(\ell\). All such \(j\) therefore have the same \(p\)-th-power-free part \(d\), and have the form \(d s^p\). There are at most \(\lfloor L^{1/p}\rfloor\) of them. Group the terms of the product by \(p\), retain one copy in \(W(P)\), and use this bound on the remaining copies.

The constant is sharp for every \(L\). Let \(D\) be the product of the primes \(p\) with \(2^p\le L\). For each \(j\), let \(m_j\) be the product of those \(p\mid D\) for which \(j\) is a perfect \(p\)-th power. Since the primes are distinct, \(j\) is an \(m_j\)-th power. Taking \(c=1\) realizes all the required rational powers and saturates every multiplicity. Taking \(c=(L!)^D\) gives integral roots as well.

For \(L=18\) the capacities are four for \(p=2\), two for \(p=3\), and one for all other primes. Thus \(C_{18}=12\). Equality is attained with \(m_1=6\), \(m_4=m_9=m_{16}=2\), \(m_8=3\), and all other exponents \(1\). If \(W(m_j)\ge K\) for every row then \(K^{18}\le12W(P)\le12(|P|+1)\). The last inequality follows by ordering the distinct primes and using \(p_i\ge i+1\) in the telescoping product. Already at \(K=2\) there are at least 21,845 distinct exponent primes, and some \(m_j\) has at least 1,214 distinct prime divisors. Its squarefree divisors alone give at least \(2^{1214}\) different cyclotomic factors. Substitution of a nonconstant monomial preserves pairwise coprimality over \(\mathbb Q\), by the polynomial Bézout identity.

## Summing bounds that depend on the degree

Let \(d_1,\ldots,d_r>0\) be the degrees of a row's factors, with sum \(D\). If \(d_i\le D/K\) for all \(i\), where \(K\ge1\) is integral, then

\[
 \sum_i 2^{-\lfloor D/d_i\rfloor}\le (K+1)2^{-K}.
\]

For \(s=\lfloor D/d_i\rfloor\) we have \(D<(s+1)d_i\). The sequence \((s+1)2^{-s}\) is decreasing, so each term is at most \((d_i/D)(K+1)2^{-K}\). Sum over \(i\). Thus, **if** the upper density of failure attributable to each factor is at most \(A2^{-\lfloor D/d_i\rfloor}\), the total upper density of these failures over \(L\) rows is at most \(AL(K+1)2^{-K}\). Independence is unnecessary. For \(A=1,L=18,K=8\), the bound is \(81/128\). The next calculation exhibits a family for which the proposed individual density estimate fails for every fixed \(A\) as \(D\) increases.

## Opposite signs at the two linear factors

An estimate with weight \(\log(1+d_i/D)\) behaves differently. The chord inequality for the concave function \(\log(1+x)\) on \([0,1/K]\) gives a sum of **at least** \(K\log(1+1/K)\) in each row. Even at \(K=1\), two rows give more than one. In particular, assigning that full cost to every factor still cannot give a first-moment certificate of total cost less than one. The distinction matters for the following explicit factor.

Fix \(j,m\ge1\) and set \(n=jY^m-1\). If \(Y=bp+1\), where \(p\) is prime, \(b\ge m\), and \(p>2jb^m\), then \(p\mid n+1-j\) and \(v_p\binom{2n}{n}=0\). Indeed the base-\(p\) coefficients of \(n\) are \(j-1\) and \(j\binom mi b^i\) for \(1\le i\le m\). They are all strictly less than \(p/2\), since \(\binom mi\le m^{m-i}\le b^{m-i}\). Doubling produces no carry. This excludes every window of length \(L\ge j\) with that endpoint.

This explicit obstruction has relative density \(\log(1+1/m)\) as \(Y\) runs through **any fixed arithmetic progression**. To see this, write \(\theta=m/(m+1)\) and \(C=(2j)^{1/(m+1)}\). The inequality is equivalent to \(p>C(Y-1)^\theta\). First count \(Y\le X\) using \(p>C X^\theta\). For large \(X\), at most one such prime can divide \(Y-1>0\). In a fixed progression modulo \(Q\) the count for each \(p\nmid Q\) is \(X/(Qp)+O(1)\) by the Chinese remainder theorem. The sum of the errors is \(O(\pi(X))=o(X)\). Mertens' reciprocal-prime formula gives \(\sum_{C X^\theta<p\le X}1/p\to-\log\theta\). Replacing the fixed threshold by \(C(Y-1)^\theta\) changes the count on \(\delta X<Y\le X\) by \(o(X)\) for each fixed \(0<\delta<1\), since the sum of prime reciprocals between \(C(\delta X-1)^\theta\) and \(CX^\theta\) tends to zero. Then let \(\delta\) tend to zero. The finitely many cofactors \(b<m\) account for \(O_m(\pi(X))\) more exceptions. [Mertens, *Ein Beitrag zur analytischen Zahlentheorie*](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0078?tify=%7B%22pages%22%3A%5B50%5D%7D)

In the polynomial variable \(Y\), the factor \(Y-1\) has degree one and the row has degree \(m\). Its failure density is therefore at least \(\log(1+1/m)\), which eventually exceeds \(A2^{-m}\) for every fixed \(A\). This argument counts a free variable in a fixed arithmetic progression. A parameter restricted to nonlinear polynomial values requires its own density estimate.

For \(Y=bp^e-1\) and \(m=2h>0\) there is a sufficient condition in the other direction. If \(j,b,e>0\) and \(4hjb\le p\), then \(p^e\mid\binom{2n}{n}\). Indeed

\[
 n\equiv j-1-2hjb\,p^e\pmod {p^{2e}} .
\]

For \(1\le s\le e\), the residue of \(n\) modulo \(p^{e+s}\) is \(p^{e+s}-2hjb\,p^e+j-1\), at least half of \(p^{e+s}\). These are \(e\) distinct Kummer carries. The same expansion gives \(v_p(n+1-j)=e\), since \(0<2hjb<p\). If \(p\ge L\) and \(j\le L\), this is its entire contribution to the window.

## A substitution that removes every rational linear factor

Start with rows \(cX^M-j\) for \(1\le j\le L\), and fix any prime \(q\nmid cL!\). Choose a prime \(t>M\) and substitute \(X=qT^t\) in every row. Every irreducible factor \(f(X)\) of degree \(d\) gives a **single irreducible factor** \(f(qT^t)\) of degree \(td\) over \(\mathbb Q\). Thus all relative degrees and the preceding degree sum are preserved. The exponents \(m_j\mid M\) still work, since \(c\) has been multiplied by the \(M\)-th power \(q^M\). Every new factor has degree at least \(t\).

For the proof, let \(\beta\) be any root of \(f(qT^t)\), let \(F=\mathbb Q(\beta)\), and write \(e=[F:\mathbb Q]\). The element \(q\beta^t\) has degree \(d\), so the tower law gives \(d\mid e\). Also \(\beta^{tM}=j/(c q^M)\). Take field norms to \(\mathbb Q\) and apply \(v_q\). This gives

\[
 tM\,v_q(N_{F/\mathbb Q}\beta)=-Me.
\]

Hence \(t\mid e\). Since \(d\le M<t\) and \(t\) is prime, \(dt\mid e\). The original polynomial \(f(qT^t)\) bounding this algebraic degree gives \(e\le dt\). Its irreducibility follows.

The substitution removes the specific degree-one counterexample to exponential failure estimates. A proof for all run lengths still requires estimates for actual carries at primes dividing the resulting higher-degree polynomial values, with enough control to pay every prime power in the window.

## Formal verification

The accompanying Lean files use Mathlib. They check the sharp 18-row inequality and its numerical consequence, the degree-weight sum, both pointwise Kummer conclusions, and irreducibility after the substitution. The theorem `irreducible_twist` only requires that the degree of the individual factor be coprime to the substitution exponent. The counting argument for density and the arbitrary-\(L\) sharp constant are given above as mathematical proofs.
