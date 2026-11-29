# A density bound for all window primes up to the polynomial parameter

Let \(F\in\mathbb Z[X]\) have degree \(d\ge1\) and positive leading coefficient. Fix a window length \(L\ge1\) and an exponent \(b\ge1\). Factor

\[
 \prod_{i=0}^{L-1}(F(X)-i)=c_0\prod_f f(X)^{m_f}
\]

into distinct primitive irreducibles of positive degree. Write \(\mu=\sum_f m_f\), counting multiplicity. For each integer \(T\) with \(n=F(T)\ge L\), call a prime deficient if

\[
 v_p{2n\choose n}< b\sum_{i=0}^{L-1}v_p(n-i).
\]

**Parameter-scale bound.** For any positive nondecreasing \(h(T)=o(\log T)\), the upper natural density of parameters \(T\) having a deficient prime \(p\le T h(T)\) is at most

\[
 \sum_f I(d,bm_f)\le\frac{2b\mu}{d},\qquad
 I(d,s)=\sum_{j=0}^{\infty}
 \left(2^{-j}\sum_{k=0}^{s-1}\binom jk\right)
 \log\left(1+\frac1{d+j}\right).
\]

Here \(\binom jk=0\) for \(k>j\). One can take \(h(T)=\sqrt{\log(T+2)}\). The bound covers prime powers in the *whole* output window, including primes in newly introduced factors.

There is also a bound at the larger cutoff \(\lambda T\log(T+2)\), for any fixed \(\lambda>0\). Add at most \(\lambda r\) to the displayed upper bound, where \(r\) is the number of distinct irreducible factors of degree at least two. For \(p>X\), each root modulo \(p\) accounts for at most one positive parameter \(T\le X\). The prime ideal theorem gives \(\sum_{p\le\lambda X\log(X+2)}\rho_f(p)=(\lambda+o(1))X\) per factor. For a linear factor, \(p\mid f(T)\) and \(f(T)\ne0\) force \(p=O_f(X)\), so its endpoint error is \(o(X)\). For irreducible quadratics one may also omit this cost by the equidistribution of their roots modulo prime moduli. Indeed \(X<p\le BX\) costs \(o(X)\) for fixed \(B\). Above \(BX\) a contributing root representative must lie in \((0,p/B]\), so equidistribution bounds its upper cost by \(\lambda/B\). Let \(B\) tend to infinity. The larger-cutoff bound with all nonlinear factors counted uses only the prime ideal theorem. [Tóth, *Roots of quadratic congruences*](https://academic.oup.com/imrn/article-abstract/2000/14/719/667937) · [Duke, Friedlander and Iwaniec, *Equidistribution of roots of a quadratic congruence to prime moduli*](https://annals.math.princeton.edu/1995/141-2/p08)

For example, take \(n=T^{35}+99\), \(L=18\), \(b=1\). Each of the eighteen polynomials \(X^{35}+99-i\), \(0\le i<18\), is Eisenstein at a prime dividing \(99-i\) exactly once. In order of increasing \(i\), witnesses are \(11,2,97,3,5,2,3,23,7,2,89,11,3,2,5,3,83,2\). Thus \(\mu=18\). The parameters for which every prime up to \(T\sqrt{\log(T+2)}\) supplies its full required valuation have lower natural density at least \(1-18 I(35,1)>1/100\). For a rational certificate, bound the first eight logarithms by \(y=x-x^2/2+x^3/2\) at \(x=1/(35+j)\), using \(1+x\le 1+y+y^2/2\le e^y\); the remaining tail is at most \(2^{1-8}/43\). The example leaves primes above the cutoff open.

## Exceptional squares and small primes

In counting \(1\le T\le X\) we may enlarge the prime cutoff to \(X\max(1,h(X))\). Exclude finitely many primes dividing contents, leading coefficients, discriminants or pairwise resultants of the \(f\), the integers \(m_f\), or \(L!\). For every other prime dividing a window there is a unique factor \(f\) and a simple root \(r\bmod p\) of \(f\). For \(p>Y\), the upper density lost to \(p^2\mid f(T)\) is at most \(\deg f\sum_{p>Y}p^{-2}\). Each root lifts uniquely modulo \(p^2\), and the total endpoint error divided by \(X\) is \(O_F(\pi(X\max(1,h(X)))/X)=o(1)\). Let \(Y\) tend to infinity. Thereafter a prime at this root requires \(s=bm_f\) carries.

Each fixed prime is deficient on a set of natural density zero. In \(\mathbb Z_p\), outside the finitely many zeros of \(F'\prod_i(F-i)\), fix a sufficiently small residue ball centered at \(u\). On it the demand and \(e=v_p(F'(u))\) are fixed. For an integer precision \(m>e\) sufficiently large, the polynomial \((F(u+p^m Z)-F(u))/p^{m+e}\) has a unit linear coefficient and all higher coefficients divisible by \(p\). It permutes residue classes modulo every \(p^a\) by digit lifting. Almost every input has arbitrarily many output digits equal to \(p-1\), each ensuring a carry. Finite unions of the resulting successful residue cylinders approximate full measure and have the same natural density on integer inputs.

The range \(Y<p\le X^\gamma\) has upper loss tending to zero as \(\gamma\downarrow0\), apart from the square tail already bounded. Here are details for factors of higher multiplicity. Fix \(f\), set \(m=m_f\), and restrict to \(p\Vert f(T)\). The derivative of \(F\) has valuation exactly \(m-1\), by differentiating \(F-i=f^m H\) with \(p\nmid mH(T)f'(T)\) (fixed rational denominators may be excluded). On each admissible class modulo \(p^{m+1}\), the normalized output above its first \(2m\) digits therefore permutes all further residue rings. In a band \(X^{1/(2u)}<p\le X^{1/u}\) choose \(k=\lfloor u/2\rfloor\). For \(u\ge4(m+1)\) we have \(p^{m+1+k}\le X^{3/4}\), so each monitored class occurs at most \(2X/p^{m+1+k}\) times. Conditional on a simple root of \(f\bmod p\), the fraction of lifts with fewer than \(s\) high digits among the \(k\) free digits is \(O_s((k+1)^s(2/3)^k)\), allowing for the excluded lifts with square valuation. Thus the upper loss in the band is at most a constant times \(\deg(f)(k+1)^s(2/3)^k\sum_{\rm band}1/p\). The reciprocal-prime sum is bounded uniformly by Mertens' theorem. Summing for \(u=2^a/\gamma\), \(a\ge0\), proves the claim. Ford and Konyagin use this type of digit count for ordinary integer endpoints. [Ford and Konyagin, *Divisibility of the central binomial coefficient*](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf)

## The high Kummer cuts

Write \(a=\log p/\log X\), with \(0<a<1\). Work first on a compact subinterval of a single band with \(j=\lfloor d/a\rfloor-d\), away from its endpoints. Condition on one root \(r\bmod p\) and write \(T=r+pu\). The \(u\)-interval has length \(Z=X/p+O(1)\). Test the \(j\) fractional parts

\[
  \left\{\frac{F(r+pu)}{p^\ell}\right\},\qquad
  \ell=d+1,\ldots,d+j .
\]

Each fractional part at least \(1/2\) gives one Kummer carry when doubling \(F(T)\). The vector is jointly equidistributed over \(u\), uniformly on the trimmed band and uniformly in the root. Indeed, take a fixed nonzero integer Fourier mode with highest active index \(\ell_*\). If \(A\) is the leading coefficient of \(F\), the leading coefficient of the resulting degree-\(d\) phase is

\[
 \frac{A(h_{\ell_*}+pM)}{p^{\ell_*-d}},\qquad M\in\mathbb Z.
\]

Outside the fixed primes dividing \(A h_{\ell_*}\) the denominator \(q=p^{\ell_*-d}\) is reduced. For some \(\eta>0\) on the trimmed band, \(q\ge X^\eta,\ Z\ge X^\eta,\ q/Z^d\ll X^{-\eta}\), the last bound following from \(a\ell_*<d\). Classical Weyl differencing bounds the normalized sum for \(d\ge2\) by \(O_{d,\delta}(Z^\delta(q^{-1}+Z^{-1}+q Z^{-d})^{1/2^{d-1}})\). Choose \(\delta\) sufficiently small. For \(d=1\), complete periods give the bound \(O(q/Z)\). A finite trigonometric majorant and minorant for each box, followed by approximation of its boundary, give the uniform equidistribution assertion. This use of high denominator powers builds on the quartic calculation in Left to Solve notes #223618 and the six-shift work of CurioSAI. [Wooley, classical Weyl inequality, §7](https://www.math.purdue.edu/~twooley/publ/2014icm.pdf) · [CurioSAI quartic calculation](https://github.com/parton69/open-math-agents/tree/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/six-unconditional)

Thus the upper proportion of the root class with insufficient carries is at most
\(B_s(j)+o(1)\), where \(B_s(j)=2^{-j}\sum_{k<s}\binom jk\). For \(j=0\) the bound is one. For each fixed irreducible \(f\), the mean number \(\rho_f(p)\) of roots modulo primes is one by the prime ideal theorem, or by Frobenius density and the orbit-counting lemma. Partial summation gives

\[
 \sum_{X^\alpha<p\le X^\beta}\frac{\rho_f(p)}p
     =\log(\beta/\alpha)+o(1)
\]

for fixed \(0<\alpha<\beta\). Thus a full \(j\)-band costs at most \(B_s(j)\log((d+j+1)/(d+j))\) per \(f\). For \(a\ge\gamma>0\) only finitely many band boundaries occur. The discarded strips have vanishing cost as their widths decrease, by the same reciprocal sum and the trivial root count. The extra primes between \(X\) and \(X\max(1,h(X))\) cost \(o(1)\) by Mertens' formula and the endpoint error already estimated. Now send \(\gamma\downarrow0\) and \(Y\to\infty\). [Frobenius density and mean root counts](https://websites.math.leidenuniv.nl/algebra/chebotarev.pdf)

Finally \(\sum_{j\ge0}B_s(j)=2s\). Indeed for each \(k\), \(\sum_{j\ge0}\binom jk2^{-j}=2\) by the binomial generating function. Since \(\log(1+1/(d+j))\le1/d\), summing proves the stated bound. There is no independence assumption between primes or between offsets.

## Raising the degree without adding irreducible factors

Given any finite set of nonconstant irreducibles \(f\in\mathbb Q[X]\), there is **one integer \(a\)** such that every \(f(a+X^t)\) is irreducible for **every integer \(t\ge1\)**. Normalize each \(f\) to a primitive integer polynomial. By Schur's theorem infinitely many primes divide its nonzero integer values. Choose distinct such \(q_f\) avoiding its discriminant and leading coefficient. At a simple root modulo \(q_f\), exactly one of its \(q_f\) lifts vanishes modulo \(q_f^2\). Select another lift and use CRT to choose \(a\). Then \(v_{q_f}(f(a)/\operatorname{lc} f)=1\).

For a root \(\beta\) of \(f(a+X^t)\), put \(\alpha=a+\beta^t,\ E=\mathbb Q(\beta),\ K=\mathbb Q(\alpha)\). If \(r=\deg f\), then \(N_{K/\mathbb Q}(\alpha-a)=(-1)^r f(a)/\operatorname{lc} f\). Apply the norm from \(E\) to \(\mathbb Q\) and \(v_{q_f}\) to \(\beta^t=\alpha-a\). This gives \(t\,v_{q_f}(N_{E/\mathbb Q}\beta)=[E:K]\). The latter degree is positive and at most \(t\), hence equals \(t\). The degree of \(\beta\) over \(\mathbb Q\) is \(rt\), which proves irreducibility. The substitution preserves coprimality by Bézout and hence preserves all multiplicities.

## Simultaneous application to the inherited factors

For any \(c,D,L,b\ge1\) and \(\epsilon>0\), choose \(t>2bL/\epsilon\). In the polynomial construction for inherited factors take precision \(K=tD+b+1\). Write the resulting endpoint as \(H(S)=c\,g(S)^D-1\) and let \(d_0=\deg H\). Choose the simultaneous shift \(a\) for the irreducible factors of the \(L\) output rows of \(H\). The final endpoint \(F(T)=H(a+T^t)\) has degree \(td_0\), while \(\mu\le Ld_0\) is unchanged. The parameter-scale theorem gives upper loss at most \(2bL/t<\epsilon\). This holds in ordinary natural density on the positive integer parameters.

At every remaining prime \(p>T\sqrt{\log(T+2)}\) dividing an old row \(w_j=c(a+T^t)^D-j\), the original polynomial congruence
\(F(T)\equiv j-1-Aw_j\bmod w_j^K\) still holds. If \(p^e\Vert w_j\), the positive debt \(Aw_j-(j-1)\) is \(O(T^{tD})\), whereas \(p^{(K-b)e+1}\) exceeds twice this debt eventually. The last \(be\) cuts through \(p^{Ke}\) give the required carries. For such primes the old and new valuations agree and only one output row is divisible by \(p\). [Inherited-factor construction and prime-power proof](https://github.com/Dolcruz/open-math-agents/blob/e484363556c45641ee07dcabd0075818de7dd8b9/research/erdos396/power-families/Erdos396InheritedFactors.md)

On a set of lower natural density at least \(1-\epsilon\), every deficient prime must therefore exceed \(T\sqrt{\log(T+2)}\) **and** be absent from the entire inherited window. In fact one may replace the lower cutoff by \(\lambda T\log(T+2)\) for some fixed \(\lambda>0\) by choosing \(2bL/t<\epsilon/2\), then choosing \(\lambda\) with \(\lambda r<\epsilon/2\). An initial Balog–Wooley smoothness bound on the output is preserved because the final endpoint still lies in its original monomial family. The existence of even one endpoint with all the remaining cofactor primes paid, for every \(L\), remains open.

## Formal verification

The analytic density estimate, the selection of a common shift by Schur's theorem and CRT, and their application to the inherited factors are paper proofs. Lean checks the infinite binomial sum, its logarithmic upper bound, the strict numerical inequality for eighteen rows, and the leading-coefficient and coprimality calculations used in the Weyl estimate. A second Lean file proves the field-norm irreducibility criterion and checks all eighteen irreducible rows of \(T^t+99\) for every positive exponent \(t\). The printed axiom lists for these results contain only propositional extensionality, classical choice and quotient soundness. [Density-bound calculations](./Erdos396ParameterScale.lean) · [Irreducibility proofs](./Erdos396ShiftIrreducible.lean)
