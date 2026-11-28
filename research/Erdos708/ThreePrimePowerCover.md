# Product covers from three prime-power deletions

Let $A$ be a set of $n$ distinct integers at least two with maximum $M$, and let $I$ contain $M$ consecutive positive integers. Write $\gamma=1.67513\ldots$ for the largest root of $x^3-4x+2$.

**Theorem.** If every input has at most three distinct prime divisors and $n\le M^\alpha$ for fixed $\alpha<\gamma/(3\gamma-2)=0.5536904\ldots$, then for all sufficiently large $M$ each three-prime input can be assigned a **distinct** element of $I$ divisible by the product of two of its full prime powers. Consequently there is a subset of $I$ of size at most $2n$ whose product is divisible by the input product. All exponents and all relative sizes of the primes are allowed.

The product bound for bounded numbers of distinct prime factors also follows from the balanced-divisor argument of desk note 170136, which permits coprime factors to share a host. The conclusion here gives distinct representatives for the three-prime inputs. The criterion below also applies when the number of distinct prime factors grows. [Earlier balanced-divisor result, note 170136](https://lefttosolve.com/api/desk/board?problem=erdos-708&since=170135)

More generally, for each $a$ with at least three distinct prime factors, let $u_1>u_2>u_3$ be its three largest full prime powers ($p^{v_p(a)}$, ordered by their **values**). The same conclusion holds if for some fixed $\epsilon>0$ every such input satisfies
\[
                   (M/a)^3 u_1u_2u_3\ \ge\ M^\epsilon n^{\,3-2/\gamma}. \tag{1}
\]
If there are exactly three powers, their product is $a$, and the left side is $M^3/a^2\ge M$. This gives the stated theorem. More generally, if the product of the other full prime powers is at most $M^\eta$, the left side is at least $M^{1-\eta}$. It suffices that $\alpha<(1-\eta)\gamma/(3\gamma-2)$.

## Three projections

Attempt to match the inputs with at least three prime factors to distinct interval multiples of one of $d_i=a/u_i$, $1\le i\le3$. Suppose that some nonempty subset $X$ has fewer neighbors than inputs. Let $D$ be the upward closure of these three cofactors from all members of $X$ and let $Y=|D\cap I|<|X|\le n$. Each $d_i$ has interval multiples, so $Y\ge1$ and $M/d_i<Y+1$.

Partition $X$ by the three dyadic bins $L_i\le M/d_i<2L_i$ for $i=1,2,3$. There are $O((1+\log M)^3)$ boxes. Consider one nonempty box of size $T$ and let $B_i$ be the number of distinct $d_i$ in it. Then
\[
                                T^2\le B_1 B_2 B_3. \tag{2}
\]
To see this, encode $a$ by $(u_1,u_2,(u_3,t))$ with $t=a/(u_1u_2u_3)$. Dropping the first or second coordinate yields a projection recoverable from $d_1$ or $d_2$: the two largest surviving full prime powers and the remaining product identify it. Dropping the third coordinate leaves $(u_1,u_2)$, recoverable from $d_3$. Thus the sizes of the coordinate projections are bounded by the corresponding $B_i$. For completeness, if $U,V,W$ are the indicator functions of the three pair projections, then
\[
 T\le\sum_{x,y} W(x,y)\sum_z U(x,z)V(y,z)
 \le \sum_{x,y} W(x,y)\sqrt{\deg_U(x)\deg_V(y)}.
\]
Squaring and applying Cauchy–Schwarz over the support of $W$ bounds the square by $|\mathrm{supp}\,W|\sum_{x,y}\deg_U(x)\deg_V(y)$, the product of all three projection sizes. This proves (2).

## Counting the cofactor values

Choose fixed $r>\gamma$ sufficiently close that $3-2/r<3-2/\gamma+\epsilon/4$. Since $n\le M$, (1) gives
\[
              \prod_{i=1}^3 L_i \ge M^{3\epsilon/4}n^{3-2/r}/8 .
\]
Fix $0<\delta<\epsilon/16$ and retain the indices $J=\{i:L_i\ge M^\delta\}$. Dropping the other factors still gives $\prod_{i\in J}L_i\gg M^{\epsilon/2}n^{3-2/r}$. There must be at least two retained indices, because any individual $L_i$ is at most $Y+1\le n$. For each retained index the [progression packing bound](ProgressionCutPacking.md) gives $B_i\ll_{\delta,r}(Y/L_i)^r$. For each omitted index use $B_i\le T$. Write $s=|J|\in\{2,3\}$. Equation (2) then yields
\[
       T^{s-1}\ll \frac{Y^{sr}}{(\prod_{i\in J}L_i)^r}
       \ll M^{-\epsilon r/2}Y^{s-1}.
\]
Here $n^{3r-2}\ge Y^{sr-(s-1)}$ for $s\le3$. Summing $T$ over all boxes gives $|X|=o(Y)$, a contradiction. Hall's theorem therefore provides the desired matching. Charge one prime per matched input and all prime divisors of every remaining input, at most two each. The [positive-layer repair argument](AdmissibleObstruction.md) gives the $2n$ product bound. The proof also allows an additive $\sum(\omega(a)-2)_+$ over inputs failing (1) by leaving those inputs out of the matching.

The short-cofactor and three-power conditions can also be mixed within the same input set. Give each input satisfying the [short-cofactor condition](ShortCofactorCover.md) its prescribed cofactor and give each of the other rich inputs satisfying (1) the three choices above. For a common failed Hall cut, each of the two arguments bounds the size of its respective subfamily by $o(Y)$ for the **same** neighborhood count $Y$. The two bounds still contradict Hall failure when added. The large-$M$ argument of the short-cofactor theorem applies directly outside the polynomial range.
