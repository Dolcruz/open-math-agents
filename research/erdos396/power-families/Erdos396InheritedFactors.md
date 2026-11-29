# Paying an entire prescribed window inside a polynomial family

Let \(c,D,L,b\) be positive integers and \(0<\epsilon<1\). Write

\[
 P(T)=cT^D,\qquad W(T)=\prod_{j=1}^{L}(P(T)-j).
\]

There exist a positive-leading integer polynomial \(g\) and a fixed arithmetic progression such that a set of parameters \(T\) of **lower relative density at least \(1-\epsilon\)** in that progression satisfies

\[
 W(T)^b\mid {2N(T)\choose N(T)},\qquad N(T)=c\,g(T)^D-1 .
\]

Each inherited factor \(P(T)-j\) divides the corresponding output shift \(N(T)+1-j\) in \(\mathbb Z[T]\). On the same set of parameters, every prime dividing \(W(T)\) pays even its full valuation in the output window raised to power \(b\). The finitely many parameters before all shifts are positive are understood to be omitted.

In particular, if the initial monomial family has Balog–Wooley power representations for all rows, the new parameter stays inside that family. Its new factors still require separate control for Erdős 396. The theorem gives positive density in the parameter \(T\); the endpoints \(N(T)\) can be sparse. [Balog and Wooley, *On strings of consecutive integers with no large prime factors*](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

## Simultaneous polynomial congruences

Fix an integer \(K\ge2\), to be specified below. There are \(A\ge1\) and \(U\in\mathbb Z[Z]\) having positive leading coefficient such that

\[
 ZU(Z)^D \equiv j-A(Z-j)\pmod{(Z-j)^K}\quad(1\le j\le L).
\]

To construct them, use an indeterminate \(B\). At \(Z=j+z\), prescribe for \(U\) the Taylor polynomial through degree \(K-1\) of

\[
 (1-Bz/(j+z))^{1/D}.
\]

This is a truncated formal binomial series with coefficients in \(\mathbb Q[B]\) and constant term one. Its \(D\)-th power agrees with \(1-Bz/(j+z)\) modulo \(z^K\). The ideals \((Z-j)^K\) are pairwise comaximal over \(\mathbb Q[B]\), so there is a unique simultaneous representative \(U_0(B,Z)\) of \(Z\)-degree less than \(KL\). At \(B=0\) all its jets are the constant one, hence \(U_0(0,Z)=1\). Add \(B\prod_j(Z-j)^K\) to \(U_0\). Specialize \(B\) to a positive integer at least two divisible by all coefficient denominators. Since every coefficient of \(U_0-1\) is divisible by \(B\) in \(\mathbb Q[B]\), the resulting \(U\) is integral and has positive leading coefficient. Set \(A=B-1\). Monic polynomial division by \((Z-j)^K\) gives the congruences over \(\mathbb Z\).

Define \(g(T)=T U(P(T))\). With \(w_j=P(T)-j\) the congruence is now

\[
 N(T)\equiv j-1-Aw_j\pmod {w_j^K}.
\]

It implies both \(w_j\mid N(T)+1-j\) and \(v_p(N(T)+1-j)=v_p(w_j)\) at every \(p\mid w_j\) with \(p\nmid A\). Differentiating the polynomial congruence in \(T\) also gives \(N'(T)\equiv-A P'(T)\pmod{w_j}\).

For example, exact polynomial division in the accompanying construction gives \(A=63\) and \(\deg U=6\) for \((L,D,K)=(2,2,3)\). For \((3,3,4)\) it gives \(A=69983\) and \(\deg U=12\). These examples check the algebra for the indicated orders. The density proof chooses its order in terms of the desired error.

A small instance illustrates the remaining cofactor. Take \(c=D=1\), \(L=K=2\), and \(U(Z)=4Z^4-30Z^3+80Z^2-90Z+37\). At \(T=5\) the endpoint is \(N=1684\). The inherited factors \(4\) and \(3\) have product dividing \(\binom{3368}{1684}\). The first output term is \(1684=4\cdot421\). Doubling \(1684\), whose base-\(421\) digits are \(4,0\), produces no carry. Thus the additional prime \(421\) prevents the full output window from dividing. This divisibility and failure are both checked in Lean.

## Large primes

Use a large positive integer \(s\), depending only on \(D,L,b,\epsilon\), and take \(K=sD+b+1\). For \(T\le X\) sufficiently large to make the shifts and debts positive, put \(v=Aw_j-(j-1)\). Then \(0<v\ll_{A,c,L} X^D\). If \(p^e\Vert w_j\) and \(p>X^{1/s}\), then for large \(X\)

\[
 p^{(K-b)e+1} \ge p^{K-b}>2v.
\]

Since \(p^{Ke}\mid N+v\), at each of the \(be\) cuts from \((K-b)e+1\) to \(Ke\) the base-\(p\) residue of \(N\) is \(p^a-v\ge p^a/2\). Kummer's theorem gives at least \(be\) carries. This pays the prime with its multiplicity. The inequality is uniform for all such \(p,e,T\).

## Fixed primes

Choose \(P_0>L\), including all prime divisors of \(AcD L!\), and increase it below as necessary. A fixed arithmetic progression can make every \(p\le P_0\) pay the full output window. To see this, choose an integer \(T_0\) at which \(N'(T_0)\), every \(w_j(T_0)\), and every \(N(T_0)+1-j\) are nonzero. For each \(p\), put \(d=v_p(N'(T_0))\). Take \(m>d\) larger than all the row valuations at \(T_0\). On \(T_0+p^m\mathbb Z_p\) the row valuations stay fixed. The polynomial

\[
 H(u)=(N(T_0+p^m u)-N(T_0))/p^{m+d}
\]

has integral \(p\)-adic coefficients, a unit linear coefficient, and all higher coefficients divisible by \(p\). It permutes residues modulo \(p^h\) for every \(h\), by induction one digit at a time. Thus sufficiently many successive high base-\(p\) digits of \(N(T)\) can be prescribed to equal \(p-1\), paying \(b\) times the fixed output-window valuation. This takes one congruence class of \(T\) per prime. Combine them by CRT into one fixed progression of modulus \(Q\) divisible only by primes at most \(P_0\).

## Small primes outside the fixed set

Ford and Konyagin use counts of base-\(p\) digits to estimate the small-prime exceptions for ordinary binomial endpoints. Here the derivative of the constructed endpoint makes the digit count work over the lifts of each prescribed polynomial root. [Ford and Konyagin, *Divisibility of the central binomial coefficient*](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf)

It remains to treat \(P_0<p\le X^{1/s}\) relative to that progression. Such a prime divides at most one row. Each polynomial \(P(T)-j\) has at most \(D\) roots modulo \(p\), all simple since \(p\nmid cDj\). Each root lifts uniquely to a root modulo \(p^2\). Thus the proportion lost to squares \(p^2\mid w_j\) has upper limit at most \(LD\sum_{p>P_0}1/p^2\). Indeed the error from the endpoint of the progression is \(O(LDQX^{1/s-1})\). Take \(P_0\) sufficiently large to make this loss less than \(\epsilon/2\).

For the remaining primes the required valuation is at most \(b\). At a residue \(r\) with \(P(r)=j\bmod p\), the derivative \(N'(r)\) is a unit modulo \(p\). Consequently \(N(T)\), on the lifts of \(r\bmod p\) to modulus \(p^h\), runs bijectively through the lifts of \(j-1\bmod p\). Indeed, changing a lift by \(tp^a\), \(a\ge1\), changes \(N\) modulo \(p^{a+1}\) by \(t p^a N'(r)\). Among the \(h-1\) free digits, any digit greater than \(p/2\) forces a carry at its position. They are independent under uniform counting of residues modulo \(p^h\). For \(p\ge3\) the fraction of low digit values is at most \(2/3\). The fraction having fewer than \(b\) high digits is at most \(C_b(h+1)^b(2/3)^{h-1}\), by summing the binomial counts.

Split the primes into bands \(X^{1/(2u)}<p\le X^{1/u}\) with \(u=2^a s\), \(a\ge0\), and set \(h=\lfloor u/2\rfloor\). Then \(p^h\le\sqrt X\). For sufficiently large \(X\) each residue modulo \(p^h\) occurs at most \(2X/(Qp^h)\) times on the progression. The sum of \(1/p\) in any such band is bounded by an absolute constant, uniformly in both its endpoints, by Mertens' reciprocal-prime formula. The assertion also holds when the lower endpoint is below two, since then the upper endpoint is below four. The total upper relative density of the remaining failures is bounded by

\[
 C_b' L D\sum_{a\ge0}(2^a s+1)^b
       (2/3)^{\lfloor 2^a s/2\rfloor-1}.
\]

This tends to zero with \(s\). Choose \(s\ge4\) large enough to make it less than \(\epsilon/2\), before constructing \(U\) and fixing the progression. No independence between different primes or rows is needed. [Mertens, *Ein Beitrag zur analytischen Zahlentheorie*](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0078?tify=%7B%22pages%22%3A%5B50%5D%7D)

Together the three prime ranges prove the claim. For \(p>P_0\) dividing \(W(T)\), the old and new row valuations agree at the unique affected row, and no other output shift is divisible by \(p\). The fixed primes were paid with their full output valuations. Hence any deficit in the final window comes from a prime outside the entire inherited window.

## Verification

The accompanying Lean file proves the prime-power transfer with all \(be\) Kummer cuts and the polynomial identity governing the next digit. The polynomial construction and the parameter-density theorem are proved above on paper. The estimate controls the primes of \(W(T)\); the other primes of \(\prod_{j=1}^L(cg(T)^D-j)\) remain the obstacle to a solution of the original problem.
