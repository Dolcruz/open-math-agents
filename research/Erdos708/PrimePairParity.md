# Cofactors selected by the parity of prime-factor counts

Fix any set \(P\) of primes. Write \(\Omega_P(k)=\sum_{p\in P}v_p(k)\). On every edge of a graph of distinct primes \(r,q>M^{1/3}\), choose a height \(H\le M/(rq)\). Independently choose to retain the cofactors \(1\le k\le H\) with **even** or **odd** \(\Omega_P(k)\), both parities, or neither. For the resulting \(n\) inputs \(rqk\), every interval of \(M\) consecutive integers has a product cover of size \((2+o_P(1))n\) as \(n\to\infty\), at every density. Taking \(P\) to be all primes permits an independent Liouville sign on every edge.

More generally, fix finitely many sets \(P_1,\ldots,P_d\). Suppose every nonempty symmetric difference of them has divergent reciprocal prime sum. On each edge one may choose any Boolean function of the \(d\) cofactor parities. The estimates are uniform in all the graph and edge choices for the fixed prime sets.

## A summed divisibility estimate

First assume \(\sum_{p\in P}1/p=\infty\). Set \(f(k)=(-1)^{\Omega_P(k)}\), \(F(x)=x^{-1}\sum_{k\le x}f(k)\) and \(D(x)=\sum_{p\le x,\ p\in P}1/p\). For absolute constants \(c,C>0\), Hall's real multiplicative mean-value estimate gives \(|F(x)|\le C\exp(-cD(x))\). Also
\[
       |F(x/w)-F(x)|\ll \big(\log(2w)/\log x\big)^{1/4}
       \quad(1\le w\le x/10).
\]
The first bound is Hall's theorem on the segment \([-1,1]\); the second is the signed real-valued slow-variation bound of Granville and Soundararajan. [Hall's estimate, equation (1.5)](https://doi.org/10.4153/CJM-2003-047-0) · [Granville and Soundararajan, equation (3.2)](https://dms.umontreal.ca/~andrew/PDF/BigL.pdf)

Let \(s\) run over prime powers. Then
\[
       \sum_{s\le H}\frac{|f(s)F(H/s)-F(H)|}{s}=o_P(1).
\]
To prove it fix \(0<\epsilon<1/2\). Up to \(H^\epsilon\), use slow variation and the extra term \(2|F(H)|\) only when \(f(s)=-1\). By partial summation and the prime-counting upper bound,
\(\sum_{p\le H^\epsilon}(\log(2p))^{1/4}/p\ll(\epsilon\log H)^{1/4}\).
The analogous sum over proper powers is bounded even without the cutoff. The contribution of slow variation is therefore \(O(\epsilon^{1/4})+o(1)\). The extra term costs \(O((1+D(H))\exp(-cD(H)))=o_P(1)\), since proper powers have bounded reciprocal sum. On \(H^\epsilon<s\le H^{1-\epsilon}\) the reciprocal mass is \(O_\epsilon(1)\) and \(H/s\ge H^\epsilon\), so both means tend uniformly to zero. The remaining powers contribute \(O(\epsilon)+o(1)\), by the prime reciprocal estimate on \((H^{1-\epsilon},H]\) and summability for proper powers. Sending \(\epsilon\) to zero proves the estimate.

If \(K\) indices are kept and \(L_s\) counts the retained multiples of \(s\), complete multiplicativity gives for a single sign \(\sigma\)
\[
   2 L_s=\lfloor H/s\rfloor+\sigma f(s)(H/s)F(H/s),
   \qquad 2K=H+\sigma H F(H).
\]
Thus \(\sum_{s\le H}|L_s-K/s|=o_P(H)\), allowing the \(o(H)\) integer endpoint errors. The same estimate holds for a full or empty prefix. For several parities expand the selected indicator in the characters of \(\{-1,1\}^d\). Each nonconstant character is the preceding multiplicative sign for a nonempty symmetric difference, so the conclusion holds uniformly over the finitely many possible indicators. Each nonempty pattern has positive limiting density (its uniform mean on the finite group). Omitting empty edges gives \(\sum H\ll n\), since on every occupied edge of bounded height one still has \(K\ge1\).

## Passing from one edge to the cover

At density bounded below, in the [head-slot theorem](PrimePairAllDensities.md) add the nonnegative edge errors \((L_s-K/s)_+\) only for \(s\le H\). Their sum is \(o(M)\): for arbitrarily large fixed \(Z\) the edges with \(H\le Z\) contribute \(O_Z(M/\log M)\) by the eligible-pair count, and the longer edges contribute \(o_{Z\to\infty}(1)\sum H\). Baseline quotas localize to edges with \(H\ge s\) as before. The additional errors are repaired after rounding.

At \(n/M\to0\), use the [noncyclic runs and small-prime valuation repair](PrimePairProgressions.md). Initially repair only primes above \(Z\). Edges of height at most \(Z\) have zero demand there. For a longer edge, replacing its real baseline by a floor adds at most one unit per eligible prime power, summing to \(o_{Z\to\infty}(1)H\) by the prime-power counting bound. Equivalently, use the ceiling of its positive real discrepancy when comparing demand with the floor of the row baseline. Together the high-prime edge costs are \(o_{Z\to\infty}(1)n\); duplicate replacement charges are \(O(n^2/M)\). Vertex deficits cost at most the \(n\) incoming slots. At any fixed prime \(p\le Z\), valuation demand is at most \(\sum H/(p-1)=O_P(n/(p-1))\); the high powers of \(p\) in the interval supply it in \(o_{P,Z}(n)\) fresh hosts. This proves the relative bound after sending \(Z\to\infty\). The unrestricted question includes patterns with much larger one-sided layer discrepancies.

## Prime sets of convergent reciprocal sum

Suppose now \(\sum_{p\in P}1/p<\infty\). The empty set of marked primes gives ordinary prefixes or empty edges. For nonempty \(P\) we prove the single-parity theorem using residue classes. Write \(f=\mathbf1*h\) for Dirichlet convolution. Then \(h(1)=1,\ h(p^j)=2(-1)^j\) for \(p\in P,\ j\ge1\), and \(h(p^j)=0\) elsewhere. Thus \(B=\sum_m|h(m)|/m=\prod_{p\in P}(1+2/(p-1))<\infty\). We also have
\[
                      \sum_{m\le x}|h(m)|\ll_P x/\log(2x).
\]
Indeed, expanding \(\log m\) over the exact prime powers of \(m\), the logarithmically weighted sum is at most \(\sum_{b\le x}|h(b)|\sum_{p^j\le x/b}2j\log p\ll Bx\) by Chebyshev's estimate (the terms \(j\ge2\) contribute \(O(\sqrt t\log^3(2t))=O(t)\) up to \(t=x/b\)). The part below \(\sqrt x\) in the unweighted sum is at most \(B\sqrt x\).

For fixed \(R\) and a unit \(u\bmod R\), let \(F_u(x)=R x^{-1}\sum_{m\le x,\ m\equiv u\bmod R}f(m)\). Expanding the convolution and counting multiples in the progression gives
\[
 F_u(x)=G_R(x)+O_{P,R}(1/\log(2x)),\qquad
 G_R(x)=\sum_{m\le x,\ (m,R)=1}h(m)/m .
\]
All unit classes have the same limiting mean. The elementary counting bound and partial summation give \(|G_R(x)-G_R(x/s)|\ll_P\log(2s)/\log x\) for \(1\le s\le\sqrt x\). In particular, uniformly in the unit \(u\),
\[
 \sum_{s\le x,\ (s,R)=1\atop s\ {\rm prime\ power}}
            \frac{|F_{u/s}(x/s)-F_u(x)|}{s}=o_{P,R}(1).
\]
Here \(u/s\) denotes modular division. Up to \(x^\epsilon\) use the preceding slow-variation bound and \(\sum_{s\le x^\epsilon}\log(2s)/s\ll 1+\epsilon\log x\) over prime powers. On \((x^\epsilon,x^{1-\epsilon}]\) use convergence to the common mean and bounded reciprocal mass. On the last range use boundedness of \(F_u\) for fixed \(R\) and reciprocal mass \(O(\epsilon)+o(1)\), then let \(\epsilon\to0\). For \(R=1\) the common limit is \(\prod_{p\in P}(p-1)/(p+1)\), strictly between zero and one. Thus both signs have positive density, and again \(\sum H\ll_P n\) on occupied edges.

Fix a modulus \(V\). Split the original inputs and hosts by residue as in [the residue-class argument](PrimePairResidues.md). On one edge in one class let \(g=\gcd(k,V),\ R=V/g,\ x=H/g\). The normalized indices \(m=k/g\) form one unit progression \(u\bmod R\), thinned by a choice of the sign of \(f(m)\), since \(f(g)\) is fixed. Its count \(K\) for a single sign is \((x/(2R))(1+\sigma F_u(x))+O(1)\). For \(s\) coprime to \(R\), the corresponding count of multiples is \((x/(2Rs))(1+\sigma f(s)F_{u/s}(x/s))+O(1)\); other normalized layers have zero demand. For fixed \(V\), the summed endpoint errors are \(o_V(H)\) per edge as \(H\to\infty\). By the preceding display, the only possible remaining discrepancy above \(K/s\), summed over layers in this class, is bounded by
\[
        O\left(\frac{H}{V}\sum_{p\in P,\ p\nmid R}\frac1{p-1}\right)
           +o_{P,V}(H).
\]
The implied main-term constant can be absolute for each fixed \(V\) and all sufficiently large \(H\), since \(|F_u(x)|\le1+R/x\); any bounded-height exceptions can be included separately. The identity \(f(p^j)=-1\) requires \(p\in P\). Empty or full sign choices satisfy the same upper estimate.

Take \(V=\prod_{p\in P,\ p\le Z}p^{\,b}\), with fixed \(Z,b\). Among the \(V\) possible cofactor residues, \(p^b\mid g\) occurs in exactly \(V/p^b\) of them for \(p\le Z,\ p\in P\), and it is precisely then that \(p\nmid R\). Thus the entire main-term discrepancy on an edge is
\[
   \ll H\left(\sum_{p\in P,\ p>Z}\frac1{p-1}
                +\sum_{p\in P,\ p\le Z}\frac{p^{-b}}{p-1}\right).
\]
At density bounded below, add these discrepancies to the residue-class construction before its final global repairs. The \(o_{P,V}(H)\) terms sum to \(o_{P,V}(M)\) by splitting at a large fixed height, since there are \(O(M/\log M)\) edges. First take \(M\to\infty\), then take \(Z,b\) large to make both reciprocal tails arbitrarily small.

At vanishing density use the single class \(R=1\) and initially repair only primes \(p>Z\). The bias term then contains only \(\sum_{p\in P,\ p>Z}1/(p-1)\), and only edges \(H>Z\) have demand there. Their centered errors are \(o_{Z\to\infty}(1)\sum H\) by the unmodulated estimate above. The high-power repair at the finitely many smaller primes finishes as before. This completes the assertion for arbitrary fixed \(P\).

[Finite signed-layer identity in Lean](CofactorSigns.lean) · [Exact progression and convolution checks](check_cofactor_parity.py)
