# Unrelated arithmetic progressions on prime-pair edges

Fix a positive integer \(J\). Take any graph on primes greater than \(M^{1/3}\). For each edge \(r<q\), choose any union of at most \(J\) disjoint finite arithmetic progressions of positive cofactor indices \(k\le M/(rq)\), and include exactly those inputs \(rqk\). The starts, steps, common divisors and lengths may vary freely from edge to edge and with \(M\). Let \(H_{rq}\) denote the largest retained index on each occupied edge.

* Every interval of \(M\) consecutive positive integers has a product cover of size at most \(2n+o_J(M)\).
* If \(\sum_{rq}H_{rq}\le Cn\) for a fixed \(C\), the bound is \((2+o_{C,J}(1))n\) at every density as \(n\to\infty\).

Here \(n\) is the number of inputs. The second condition is on total span: individual progressions can still be extremely sparse. In particular arbitrary steps require no uniform coprimality condition. For intervals of arbitrary integers, one may select zero when it is present and reflect a wholly negative interval before applying the positive case.

## The cost of a common divisor

For a progression \(a+id,\ 0\le i<K\), put \(h=\gcd(a,d)\). At the prime \(\ell\), put \(e=v_\ell(h)\). After removing \(h\), the progression is primitive, so the number of multiples of \(\ell^j\) is at most \(K/\ell^j+1\). Before removing \(h\) the corresponding upper bounds are \(K\) for \(j\le e\) and \(K/\ell^{j-e}+1\) for \(j>e\). Compared with the baseline \(K/\ell^j\), the sum over all \(j\) of the *main-term* excesses is exactly \(Ke\), because
\[
 \sum_{j=1}^e(1-\ell^{-j})+
       (\ell^e-1)\sum_{j>e}\ell^{-j}=e .
\]
The endpoint errors of one need only be counted at powers at most the largest index. Thus the total extra main-term charge from \(h\) is \(K\Omega(h)\), where \(\Omega\) counts prime factors with multiplicity. [Finite shifted-layer identity and bias bound in Lean](CofactorBias.lean)

For a fixed \(Z\ge3\) choose \(V=\operatorname{lcm}(1,\ldots,Z)\). Intersect the progression with any cofactor residue modulo \(V\). Its new step is \(\operatorname{lcm}(d,V)\), and its first term is some original term \(b\). Divide by \(g=\gcd(b,V)\), as in the [residue-class construction](PrimePairResidues.md). The common divisor of the normalized progression is exactly \(h/\gcd(h,V)\): at a prime, writing \(A=v_\ell(b),D=v_\ell(d),U=v_\ell(V)\), the exponent is
\[
 \min(A,\max(D,U))-\min(A,U)=(\min(A,D)-U)_+ .
\]
This also applies to singleton intersections, using the same step to represent them. Multiplication by the edge primes permutes the residue classes and leaves \(g\) unchanged for large \(M\).

If \(h\le Z\), the normalized progression is primitive. Otherwise its additional main-term cost, **summed across all residues**, is at most \(K\Omega(h)\). Since every original term is a positive multiple of \(h\), \(K\le H_{rq}/h\). Hence the sum of all additional main-term costs is
\[
 \le J \left(\sum_{rq}H_{rq}\right)\sup_{h>Z}\frac{\log_2 h}{h}
 \ll J M\frac{\log Z}{Z}.
\]
The inequality \(\sum H_{rq}\le M\) follows from disjointness of the full prefixes on different edges. In the residue proof, keep these nonnegative deficits as additive errors and repair them after global rounding. The number of ordinary progression endpoints per edge per residue is still at most \(J\); the head-label quotas use only the original baseline at eligible edges. All other terms are \(o_{V,J}(M)\). Take \(M\to\infty\) at fixed \(Z\), then \(Z\to\infty\). This proves the first assertion, including at any fixed positive density.

## Vanishing density

Suppose \(n/M\to0\) and \(\sum H_{rq}\le Cn\). Choose the independent **noncyclic** runs of \(N_r\) consecutive multiples of \(r\), where \(N_r\) counts its outgoing inputs. Their quotients supply at least \(\lfloor N_r/s\rfloor\) at every cofactor layer \(s\). Use the [nested small-prime replacements](PrimePairDensity.md) to pad the union to \(n\) hosts while retaining every original distinct host. Their overlap-loss estimate applies to these actual row counts: it uses only \(N_r r/M\le\log2+o(1)\), the upper bound \(M/r^2\) for the cofactor, and the chosen source runs. It bounds the expected total number of per-prime charges by \(O(n^2/M)\). Each charge bounds a loss at every power of its prime simultaneously. Fix an outcome attaining this estimate.

We initially repair only primes \(\ell>Z\). For a layer \(s=\ell^j\), the sum of the progression baselines in a source row is \(N_r/s\); passing to its floor costs nothing beyond taking the integer ceiling of the error. More explicitly, one may bound the excess over \(\lfloor N_r/s\rfloor\) by one per eligible progression plus the ceilings of its main-term biases. Each ceiling above a positive nonintegral bias costs at most one further endpoint per eligible progression. Progressions with maximum below \(s\) have zero demand and can be omitted. Thus the total ordinary endpoint charges across all such layers are at most
\[
 2J\sum_{rq}\#\{s:\ Z<s\le H_{rq},\ s\ {\rm a\ prime\ power}\}
 \ \le\ 2JCn\,\sup_{H>Z}\frac{\#\{\text{prime powers}\le H\}}{H}
 =o_{Z\to\infty}(n).
\]
An eligible prime \(\ell>Z\) dividing a common divisor forces \(h>Z\). The total additional main-term bias across all these layers is at most \(JCn\sup_{h>Z}(\log_2h)/h\). For each vertex the outgoing demands remain supplied by the retained source run, and at most its incoming count is missing; these counts sum to \(n\). The [highest-deficient-layer repair](PartialMatching.lean) at primes above \(Z\) therefore uses at most \(n+O(n^2/M)+o_{Z\to\infty}(n)\) further hosts. Indeed for each prime at most its maximum layer deficit many additions suffice. An available multiple at the highest deficient layer also raises all its lower deficient layers. Summing the layer-wise progression errors bounds these per-prime maxima.

For the finitely many primes \(\ell\le Z\), all divisibility comes from cofactors for sufficiently large \(M\). Their entire valuation demand at \(\ell\) is at most \(\sum_{rq}H_{rq}/(\ell-1)\le Cn/(\ell-1)\), by summing the valuations in each full prefix. Set \(e_\ell=\lfloor\log(M/n)/(2\log\ell)\rfloor\), which tends to infinity for fixed \(Z\). The interval contains at least \(\lfloor M/\ell^{e_\ell}\rfloor\ge\lfloor\sqrt{Mn}\rfloor\) multiples. Only \(O_{C,J,Z}(n)\) hosts have been used; even after the preceding small primes there are enough fresh multiples to add \(\lceil Cn/((\ell-1)e_\ell)\rceil\) of them. Over these finitely many primes the additional cost is \(o_{C,J,Z}(n)\) as \(n\to\infty\). Take the limit superior at fixed \(Z\), then let \(Z\to\infty\). This proves the relative bound at vanishing density; the first assertion covers subsequences with density bounded below.

## Squarefree cofactors and other exclusions at all densities

For the [forbidden-divisor families](PrimePairResidues.md) with fixed \(\mathcal D\) and \(\sum_{d\in\mathcal D}1/d<\infty\), the relative \((2+o(1))n\) bound holds at **all** densities. To see this, the count of \(k\le H\) avoiding every divisor in \(\mathcal D\) is at least \(c_{\mathcal D}H\) for some \(c_{\mathcal D}>0\). For a finite subfamily, take a uniform residue modulo its least common multiple. The coordinate prime valuations, capped at their maximum exponents in the modulus, are independent. The events \(d\nmid k\) decrease in these coordinates and are positively correlated. This follows by induction on the number of coordinates: two decreasing functions of one variable have nonnegative covariance by the independent-copy identity, and conditioning on a coordinate preserves monotonicity. Applying this to successive intersections bounds the avoidance probability below by \(\prod_{d\in\mathcal D}(1-1/d)>0\). Finite subfamilies are periodic, and the upper density of the omitted divisibility events is at most their reciprocal tail by the prefix union bound. This gives a positive lower density; bounded \(H\) admit at least \(k=1\).

Consequently \(\sum H_{rq}\ll_{\mathcal D}n\) for every allowed choice of edge exclusions. Truncate \(\mathcal D\) at \(Z\); the expanded inputs form finitely many progressions per edge. Their span is bounded by the original chosen heights, and their size is at most \(n+O_{\mathcal D}(n\sum_{d>Z,\ d\in\mathcal D}1/d)\). Apply the relative progression result for each fixed truncation and then send \(Z\to\infty\). This includes independently prescribed squarefree restrictions on each edge. The full Erdős question also allows arbitrary cofactor index sets and inputs without two large prime factors.
