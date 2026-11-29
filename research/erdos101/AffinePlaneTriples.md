# Collinear triples on three real projective planes

Let $P_i$ be disjoint finite sets in distinct projective planes $H_i$ in real projective three-space. Write $n_i=|P_i|$ and assume each $P_i$ has at most four points on any line. Let $T$ count collinear triples with one point in each set.

**Three planes with independent equations.** If the three plane equations are linearly independent, then, with an absolute implied constant,

$$
T\ll (n_1n_2n_3)^{7/12}+n_1+n_2+n_3.
$$

In particular, three sets of size at most $N$ give $O(N^{7/4})$ triples. The distinction between planes meeting at one point and planes containing a common line matters for the exponent.

Choose coordinates so that the planes have equations $X=0,Y=0,Z=0$. Remove the points on pairwise intersection lines. There are at most eight such points per set. With one removed point fixed, a point in either of the other sets determines a line, and at most four points in the last set lie on it. Thus the removal costs $O(n_1+n_2+n_3)$ triples. Normalize the remaining points as

$$
(0,s,1,t),\qquad (b,0,1,d),\qquad (c,-1,0,v).
$$

Here $s,b,c$ are nonzero. The three points are collinear exactly when the difference of the second and first representatives equals $s$ times the third. This says $(sc,t+sv)=(b,d)$, the group law $(s,t)(c,v)=(b,d)$ for the maps $x\mapsto sx+t$. Each chart preserves lines. Inversion $(x,y)\mapsto(1/x,-y/x)$ preserves the four-point line cap as well, since the inverse image of $uX+vY=w$ has equation $wx+vy=u$ on $x\ne0$; if its linear part vanishes, that preimage is empty.

For finite sets $A,B,C$ in this group let $T(A,B,C)$ count solutions to $ab=c$. Write $r_{A^{-1}A}(g)$ for the number of representations of $g$ and $E_L(A)=\sum_g r_{A^{-1}A}(g)^2$. Counting two representations of $ab$ gives

$$
\sum_z r_{AB}(z)^2
=\sum_g r_{A^{-1}A}(g)r_{BB^{-1}}(g).
$$

Two applications of Cauchy–Schwarz yield

$$
T(A,B,C)^4\le |C|^2 E_L(A) E_L(B^{-1}).
$$

For any nonempty chart set with the four-point cap, the real case of Theorem 2.1 of Petridis, Roche-Newton, Rudnev and Warren bounds its left quotient energy by an absolute constant times its size to the power $5/2$. This applies also to the inverse chart sets. Consequently the powers of $(|A|,|B|,|C|)$ in the triple bound are $(5/8,5/8,1/2)$. Rewrite the same solutions as $cb^{-1}=a$ and $a^{-1}c=b$. Taking the geometric mean of the three bounds gives the stated symmetric exponent. Empty sets contribute zero. [An energy bound in the affine group, Theorem 2.1](https://arxiv.org/abs/1911.03401)

For equal-size bounds there is a shorter transfer. Put $D=A^{-1}\cup B$. It has at most eight points on any line, and $T^2\le |C|E_L(D)$ by Cauchy–Schwarz and inclusion. The accompanying Lean file proves this counting inequality for finite subsets of an arbitrary group and proves the line-preimage identity over the reals. The incidence estimate is invoked from the paper.

**Several supporting planes.** Partition $n$ points among $s$ distinct planes, with at most four points per line in each part. Sum over triples of planes with independent equations. Since $\sum_i n_i^{7/12}\le s^{5/12}n^{7/12}$, the number of lines containing a triple from three such parts is

$$
O(n^{7/4}s^{5/4}+ns^2).
$$

This is $o(n^2)$ for $s=o(n^{1/5})$. For application to a planar point set one needs a lift preserving the relevant collinear triples and the line caps.

**Three planes containing a common line.** In this case $T=o(N^2)$ uniformly for $n_i\le N$. Remove points on the common line at a cost $O(N)$. Choose a plane at infinity through that line which avoids all remaining points and differs from the three supporting planes. In the resulting affine chart the supports are parallel. After nonzero separate scalings of their two horizontal coordinates, the collinearity condition is $a+b=c$ for three four-point-capped sets in $\mathbb R^2$.

Suppose there are at least $\delta N^2$ solutions along an unbounded sequence, for fixed $\delta>0$. All three sizes are at least $\delta N$. Their restricted sum graph has at least $\delta N^2$ edges and at most $N$ distinct sums. The Balog–Szemerédi–Gowers theorem gives a subset of the first set of size $\gg_\delta N$ with doubling bounded in terms of $\delta$. Freiman's theorem contains it in a proper progression of rank $O_\delta(1)$ and size $O_\delta(N)$; the finite subgroup in the general theorem is trivial in $\mathbb R^2$. Slice the progression along its longest side of length $L$. Each slice has at most four members of the subset, so the subset has size at most four times the progression size divided by $L$. Thus $L=O_\delta(1)$, which bounds the size of the whole progression independently of $N$. This contradicts the subset's size. [Tao, Product set estimates for non-commutative groups](https://arxiv.org/abs/math/0601431) · [Green and Ruzsa, Freiman's theorem in an arbitrary abelian group](https://arxiv.org/abs/math/0505198)

**Four parallel planes can carry nearly quadratically many four-point lines.** For integer $d\ge2$, take $L=2^d$ and all pairs of integer vectors $x,y\in[1,L]^d$. Attach to each pair the three integers $(\|x\|^2,x\cdot y,\|y\|^2)$. One common value occurs on at least $L^{2d}/(dL^2)^3$ pairs. For that class, each layer $\{(i,x+iy)\}$, $i=0,1,2,3$, lies on a Euclidean sphere in its height plane and thus contains at most two points of any line. Distinct pairs give distinct lines, since the points at heights zero and one recover the pair.

Choose one linear map from $\mathbb R^d$ to $\mathbb R^2$ which is injective on the finite collection of horizontal points and preserves noncollinearity of all noncollinear triples within a layer. Such maps form a nonempty open dense set by the finite minor conditions. Keep height as a third coordinate. A line outside the four horizontal planes meets each at most once; a line in a plane still contains at most two points. Thus each counted line contains exactly four points and there is no five-point line. A further generic projection to the plane preserves all pair distinctions and all noncollinear triples in the finite configuration, so the same conclusions hold there. The total number $n$ of points is at most $4(4L)^d$. The point-pair bound gives $n^2\gg L^{2d}/(dL^2)^3$, hence $\log n=\Theta(d^2)$. The displayed lower bound for the number of four-point lines is therefore at least $n^2\exp(-O(\sqrt{\log n}))$ along this sequence. This is the known scale of the Solymosi–Stojaković construction. Here it shows explicitly why a power saving for independent triples of planes cannot hold uniformly over pencils. [Solymosi and Stojaković, Many collinear k-tuples with no k+1 collinear points](https://arxiv.org/abs/1107.0327)
