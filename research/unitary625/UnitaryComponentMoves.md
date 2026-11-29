# Changing prime-power components of a unitary perfect number

Let \(n=\prod p^{e_p}\) be unitary perfect, so that \(\prod (p^{e_p}+1)=2n\). Fix an exact component \(X=b^a\). Raise it to \(KX\), where \(K=b^t\) and \(t\ge1\), and adjoin \(r\ge1\) powers \(w_i>1\) of distinct primes absent from \(n\). All other components retain their exponents. The resulting integer is unitary perfect precisely when

\[
(KX+1)\prod_i(w_i+1)=K(X+1)\prod_i w_i .
\]

This follows by division of the two divisor-sum products. Every unitary perfect number is even. For odd \(n\), the valuation \(v_2(2n)=1\) would allow at most one prime-power component, and neither 1 nor any single prime power is unitary perfect.

## One new component

The equation becomes \((K-1)w=KX+1\). Its only possible jumps are \(b=2,t\in\{1,2\}\) and \(b=3,t=1\). Indeed \(b^t-1\) divides \(b^{a+t}+1\); reduction of the exponent modulo \(t\) gives \(b^t-1\le b^{t-1}+1\), hence \((b-1)b^{t-1}\le2\).

Every sequence of such expansions has length at most **four**. At most three moves raise the binary exponent. To see this, let \(m\) be the new binary exponent.

* A jump of one to an odd \(m\ge5\) would require \(2^m+1\) to be a power of 3. Its residue modulo 8 makes the exponent of 3 even. The two factors \(3^h-1,3^h+1\) would then be powers of 2 at distance two. The only pair is \(2,4\), giving \(m=3\).
* A jump of two requires \(m\) odd, since the new component is \((2^m+1)/3\). If \(3\mid m\) and \(m\ge9\), write \(x=2^{m/3}=3h-1\). Then \((2^m+1)/3=3h(3h(h-1)+1)\). The second factor exceeds one and is coprime to 3. The quotient cannot be a prime power.
* Starting at exponent at least three, three successive jumps of two would reach three consecutive odd integers in steps of two. One is a multiple of three at least nine. A jump of one from an odd exponent leads to an even exponent at least four, from which both jumps are impossible. This gives at most two jumps of two and one final jump of one.
* At exponent one, 3 already divides \(2^1+1\) and therefore \(n\). At exponent two, 3 must also divide \(n\). Indeed \(v_2(2n)=3\) allows at most three odd components. Without 3 their total abundance including the binary component is at most \((5/4)(6/5)(8/7)(12/11)=144/77<2\). From exponent one a jump directly to three would have to adjoin 3. From exponent two a jump to three would have to adjoin 9. In either case the prime 3 is already present.

A jump at 3 adjoins \((3^m+1)/2\). This is odd only when \(m\) is even. The next exponent at 3 would be odd, so at most one such move is possible, including when 3 first enters through a binary move.

There are at most three outgoing one-component moves at each vertex, since each permitted \((b,t)\) prescribes \(w\). Thus any vertex has at most \(1+3+9+27+81=121\) descendants, including itself. Reverse moves strictly decrease the integer. Consequently the full finiteness question is equivalent to finiteness of the unitary perfect numbers admitting no reverse one-component move.

### A Wagstaff prime gives a predecessor

Suppose \(a=v_2(n)\ge3\) is odd. If \(w=(2^a+1)/3\) is a prime different from 3 and \(v_w(n)=1\), then \(m=n/(4w)\) is unitary perfect, \(v_2(m)=a-2\), and every odd-prime valuation except \(v_w\) stays the same. This is the reverse binary jump of two. The Lean lemmas \(\mathtt{wagstaff\_predecessor}\) and \(\mathtt{wagstaff\_pure\_three}\) establish existence of the smaller unitary perfect integer from the factorization of \(n\) and preservation of its repeated odd component.

In particular, suppose the sole repeated odd component is \(3^{11}\). Both \(a\) and \(a-2\) must then be primes at least 53 whenever \(w\) is prime. Indeed \(a\) is prime by the [odd-exponent classification](UnitaryElevenPrimePower.md); \(w\) divides \(n\) by the component product and is simple because \(w>3\). The same classification applies to the predecessor. Consequently \(a\equiv1\bmod6\). If any such unitary perfect integer exists, the one with least odd binary exponent must instead have composite \(w\). That \(w\) is squarefree, since \(3\nmid w\) for prime \(a\ge53\), and the odd part of \(n\) is simple away from 3. Each prime divisor \(r\) of \(w\) gives 2 multiplicative order \(2a\) modulo \(r\), so \(r\equiv1\bmod{2a}\). Thus the least example would require at least two distinct primes in this progression dividing the same Wagstaff number.

## Two new components

Write \(y\le z\) for the new components and \(u=(KX+1)/(K-1)\). Then \(yz=u(y+z+1)\), whence \(y>u>X\). Since \(z\ge y\), we have \(y^2\le u(2y+1)\), which gives \(y<2u+1\). The inequality \(K\ge2\) gives \(u\le2X+1\), so \(X<y\le4X+2\).

Set \(D=K(y-X)-(y+1)\). The identity \(Dz=(KX+1)(y+1)\) makes \(D\) positive, and

\[
D\big((y-X)z-X(y+1)\big)=y(y+1)(X+1).
\]

For fixed \(y\) the right side bounds \(D\) and therefore \(K\). This gives an exhaustive search with no numerical search horizon. A second enumeration fixes \(K\) first and uses all positive factor pairs

\[
\big((K-1)y-(KX+1)\big)\big((K-1)z-(KX+1)\big)
=(KX+1)K(X+1).
\]

Here \(B=4X+2\) gives the valid range \(K\le B(B+1)(X+1)+B+1\). Both enumerations require prime-power components of distinct, previously absent bases. Their outputs agree.

## Any number of new components at an odd base

For \(b\) odd, taking 2-adic valuations of the first equation gives \(\sum_i v_2(w_i+1)=v_2(b^a+1)-v_2(b^{a+t}+1)>0\). The valuation for an even exponent is one and for an odd exponent is \(v_2(b+1)\), by factoring out \(b+1\). Hence \(a\) and \(t\) are odd, \(a+t\) is even and \(r\le v_2(b+1)-1\).

There is a finite enumeration for any fixed component \(X\) and any prescribed \(r\), including at the binary base. After choosing a prefix let \(P=\prod w_i\), \(Q=\prod(w_i+1)\), and put \(C=(X+1)P-XQ\). The required abundance for the remaining \(s>0\) components is \(K(X+1)P/((KX+1)Q)>1\), so \(KC>Q\). This function increases with \(K\). Take the least admissible power \(k=b^t\) with \(kC>Q\), respecting exponent parity when applicable. For the least remaining component \(y\), the remaining abundance is at most \((1+1/y)^s\le1+(2^s-1)/y\). It follows that

\[
y\le (2^s-1)(kX+1)Q/(kC-Q).
\]

For the last component \(z\), \((KC-Q)(Cz-XQ)=Q(X+1)P\) gives a finite range for \(K\), and \(z=(KX+1)Q/(KC-Q)\). The bound on \(r\) makes all odd-base expansions of a prescribed integer finite and effectively enumerable.

## The five known integers

With one or two new components, the complete edge list incident to the five known unitary perfect numbers is

| Source | Result | Changed component | Added components |
|---:|---:|---|---|
| 6 | 60 | \(2\to2^2\) | 5 |
| 6 | 90 | \(3\to3^2\) | 5 |
| 60 | 87,360 | \(2^2\to2^6\) | 7, 13 |

For the largest known integer \(W=146361946186458562560000\), the first two-component enumeration tested 59,734 first components and 2,222,402 positive denominators. Nine ordered integral pairs survived before the final prime-power and coprimality tests. None produced an edge.

With **arbitrarily many new components**, the only outgoing expansion at an **odd** base from any of the five is \(6\to90\). Independently, all incoming moves with any number of new components can be recovered by choosing a subset of the destination's components. For destination component \(V=b^m\), the other chosen components have products \(P,Q\) as above. The jump is prescribed by \(K=1+(V+1)(Q-P)/P\); it must be an integral power of \(b\) strictly between 1 and \(V\). This gives precisely two further incoming edges: \(6\to87360\), adding \(5,7,13\), and \(6\to W\), adding \(7,11,13,19,37,79,109,157,313,625\). Outgoing binary expansions with three or more added components remain open in general.

The [Lean source](UnitaryComponentMoves.lean) verifies equivalence for one prescribed move on the original unitary-perfect predicate, the classification of jumps, and the three integer divisor identities. The depth bound is proved above. The [exact Python replay](unitary_component_moves.py) performs both outward enumerations, checks the odd-base classification and all incoming moves, and verifies the unitary divisor sum of every result. It uses python-flint for primality and integer factorization. For the classical finiteness results and the fifth example, see [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4) and [Wall](https://doi.org/10.4153/CMB-1975-021-9).
