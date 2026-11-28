# Product covers with different cofactor residue classes on each edge

Fix an integer \(V\ge1\). Take any distinct prime pairs \(r<q\) with \(r>M^{1/3}\), and on each edge take any set of indices \(k\le M/(rq)\). Split its inputs \(rqk\) by their residue \(a\bmod V\). In residue \(a\), put \(g=\gcd(a,V)\), with \(\gcd(0,V)=V\). Assume the selected indices \(k/g\) on that edge and in that residue are a disjoint union of at most \(J\) finite arithmetic progressions, each with first term coprime to its step. For all sufficiently large \(M\), \(g\mid k\) automatically.

If \(J(1+\log\log M)=o(\log M)\), every interval \(I\) of \(M\) consecutive positive integers contains a set of at most \(2n+o_V(M)\) hosts whose product is divisible by the product of the \(n\) inputs. In particular this is \((2+o(1))n\) at every positive lower density. This allows arbitrary edge-dependent choices of residue classes of \(k\bmod V\), with separately chosen starting and stopping points in each class. For those choices the normalized progression has step \(V/g\) and is primitive. Edges can for example use only even indices, only odd indices, both, or neither.

## Source and head counts in a residue class

Use the orientation and head-slot construction of the [prime-pair theorem](PrimePairAllDensities.md). Fix one residue \(a\). Work with the input and host values divided by \(g\); their residue modulo \(R=V/g\) is the unit \(a/g\) (modulus one is allowed). Write \(X=M/V\). There are \(X+O(1)\) host positions in this progression. Every divisor \(d\) coprime to \(R\) occurs at \(X/d+O(1)\) positions, by the Chinese remainder theorem. Divisors with a prime factor in \(R\) have zero normalized demand. The same counts hold in the source interval \([1,M]\).

On one edge there are at most \(X/(rq)+1\) indices in the class. There are \(O(M/\log M)\) edges, and the number incident to a given vertex \(q\) is \(O(M/(q\log M))\). These follow by summing the prime-counting upper bound as in the [eligible-pair estimate](PrimePairCutoffs.md). Thus the density \(\delta=n_a/X\) in this class is at most
\[
 \int_{1/3}^{1/2}\log((1-x)/x)\,dx/x+o_V(1)<0.16.
\]
At a vertex the incident count divided by \(X/q\) is at most \(\log 2+o_V(1)\). In particular if \(L\) host multiples remain after the source run at \(q\), the head demand \(T_q\) satisfies \(T_q/L\le0.70\), and \(L\gg X/q\).

Choose independent uniform cyclic source runs among the normalized multiples of each source \(r\) in the class. For a demanded layer \(s\), necessarily coprime to \(R\), the expected initial row supply is at least \(N_r/s-O(1)\). Use the same nested stopped partitions with \(B=M/r^2,\ D=B^{1/2},\ y=B^{1/8}\), now on the normalized hosts. Refine every partition by the residue modulo \(\operatorname{lcm}(1,\ldots,B_0)\), with \(B_0\) sufficiently large depending on \(V\). Combining this residue with the host progression fixes one residue modulo the least common multiple of the two moduli, or an empty cell. The [sieve comparison in refined cells](PrimePairAllDensities.md) applies verbatim with this fixed modulus. It gives distinct replacements within the cell. When \(B<B_0\), all normalized cofactor layers are preserved.

## Loss at larger cutoffs

For \(B\ge B_0\) the probability of both source rows \(p<r\) selecting a specified common host is at most \((1+o_V(1))prN_pN_r/X^2\). For a prime \(s\le y\) count troublesome multiples of \(prs\) using the normalized quotient. These quotients run in one residue class modulo \(R\), with real length **in progression steps** \(L'=X/(prs)\ge B/(Vs)\). For each prime \(t\le s\) coprime to \(R\) and each \(j\), the count divisible by \(t^j\) is \(L'/t^j+O(1)\). For \(t\mid R\) it is zero. The truncated prime-log sum therefore has mean at most \(\log s+O(1)+O(\pi(s)\log D/L')\), the last error tending to zero as \(B\to\infty\) for fixed \(V\). The same stopping threshold \(\log D-2\log s\) gives the small-prime coefficient and its reciprocal-weighted sum at most \(1/2+o_V(1)\).

For primes \(s>y\) and all proper powers use \(X/(prs)+O(1)\). Keep the endpoint errors additive. Even charging one constant per earlier prime per layer costs only
\[
 O\left(\sum_{M^{1/3}<r\le\sqrt M\atop r\ {\rm prime}}\pi(r)\frac{M}{r^2}\right)
 =O(M/\log M)
\]
in this class, since the reciprocal sum of these \(r\) is bounded. The main term has pointwise coefficient \(1+o_V(1)\), large-prime reciprocal sum at most \(\log 8+o_V(1)\), and proper-power reciprocal sum at most one before the probability approximation. Thus, apart from nonnegative additive errors whose sum is \(O(M/\log M)\), loss at \(s\) is bounded by \(\eta_{rs}N_r/s\), where \(\eta_{rs}\le2.1\delta\) and \(\sum_s\eta_{rs}/s\le3.7\delta\). These inequalities include the zero coefficients at \(B<B_0\).

Let \(H_{rq}\) denote the maximum normalized index on the edge in this class. The primitive progression assumption bounds layer demand by \(1/s\) times the number of indices on eligible edges \(H_{rq}\ge s\), plus \(J\) per eligible edge. Summing the latter costs \(O(JM(1+\log\log M)/\log M)\). Localizing the multiplicative loss to these edges gives the same head-slot quotas as in the prime-pair theorem. After dividing normalized positions by \(q\), the available positions run in at most two pieces of a progression of step \(R\). All admissible labels are coprime to \(R\), so hits and pair intersections again have their usual main terms and bounded endpoint errors. Labels satisfy \(s\le B'=M^{2/3}/q\) and \((B')^2\ll_V L\). Consequently the same second-moment Hall bound and constants \(4.2(0.16)(0.70)<0.49\) and \(3.7(0.16)(0.70)<0.49\) apply. Every discarded auxiliary label costs at most one of the positions saved by overlap.

## Returning to the original interval

The class construction retains at least \(n_a\) hosts in each outcome. To compare an original layer \(\ell^j\), its class demand is covered by cardinality when \(j\le v_\ell(g)\). Above that threshold compare the normalized layer \(\ell^{j-v_\ell(g)}\). For each prime this correspondence uses each positive normalized layer at most once. The classes of original hosts are disjoint, so expected costs, discarded labels and layer deficits can be added across the \(V\) classes. Round the resulting global inclusion weights with the [finite rounding lemma](DenseCover.lean), preserving the original layer totals. The demanded original layers comprise at most the occupied vertices and the prime powers through \(M^{1/3}\), since every original cofactor is less than \(M^{1/3}\). The whole interval contains at least the original input count at each layer, so remaining deficiencies can be repaired there. Rounding and ceilings cost \(O(M^{2/3})\); the label repairs are paid by the saved positions. All other errors summed over the fixed number of classes are \(o_V(M)\), as claimed.

## Infinitely many forbidden divisors

Let \(\mathcal D\subset\{2,3,\ldots\}\) satisfy \(\sum_{d\in\mathcal D}1/d<\infty\). For each edge choose any subset \(\mathcal D_{rq}\subseteq\mathcal D\) and a height \(H_{rq}\le M/(rq)\). Retain precisely the indices \(k\le H_{rq}\) divisible by none of its chosen divisors. Then \(\tau\le2n+o(M)\) uniformly over the graph, heights, shifts and all these independent choices, for fixed \(\mathcal D\). Taking \(\mathcal D\) to be all prime squares allows a separate squarefreeness restriction at arbitrarily many primes on each edge.

Indeed, for a fixed \(Z\) keep only the forbidden divisors through \(Z\). The resulting superset is a union of independently selected cofactor residues on each edge for the fixed modulus \(V=\operatorname{lcm}(1,\ldots,Z)\). Restoring the omitted restrictions deletes at most
\[
 \sum_{rq}H_{rq}\sum_{d\in\mathcal D,\ d>Z}1/d
 \ \le\ M\sum_{d\in\mathcal D,\ d>Z}1/d
\]
inputs, since even the full prefixes on the distinct edges are disjoint. A product cover of the superset covers the original set. Take the limit superior of the excess over \(2n\) divided by \(M\), then let \(Z\) tend to infinity. No uniform asymptotic in the modulus is required. [Finite residue and truncation checks](check_cofactor_residues.py)
