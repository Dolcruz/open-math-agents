# A harmonic four-point construction with an explicit exponential loss

Let $t_4(N)$ be the largest number of four-point lines determined by $N$ real planar points with no five collinear. For every sufficiently large $N$ there is such a configuration with at least

$$
N^2\,2^{-(2+o(1))\sqrt{\log_2 N}}
$$

four-point lines. Every line counted in the construction carries a harmonic quadruple, with cross-ratio $-1$ in the ordering given below. The bound is compatible with $t_4(N)=o(N^2)$. It makes the constant smaller than the explicit constant printed in Theorem 1 of Solymosi and Stojaković for $k=4$. Their construction already establishes the square-root logarithmic scale. [Many collinear k-tuples with no k+1 collinear points](https://arxiv.org/abs/1107.0327)

## Lattice points on the four layers

All logarithms below are natural. Take an even integer $d$ tending to infinity and a radius $R$ with $\log R=\Theta(d)$. Write $V_d$ for the volume of the Euclidean unit ball. One sphere of squared radius $m\le R^2$ contains a sign-invariant set $S\subset\mathbb Z^d$ with

$$
|S|\gg V_dR^{d-2},\qquad \max_i |x_i|\le R d^{-1/4}\quad (x\in S).
$$

Indeed cubes of side one centered at lattice points of the ball of radius $R$ cover the ball of radius $R-\sqrt d$. Removing the lattice points with a coordinate larger in absolute value than $R d^{-1/4}$ costs an $o(1)$ fraction of the ball volume. To see this, enclose their unit cubes in the ball of radius $R+\sqrt d$ and take a union bound over the coordinates. A cap there, of absolute coordinate at least $R d^{-1/4}-1$, has volume relative to the ball at most $O(\sqrt d)\exp(-c\sqrt d)$, by the $(d-1)$-dimensional cross sections. Both displaced ball volumes are $(1+o(1))V_dR^d$. The squared norm is an integer with at most $R^2+1$ possible values. Take the entire trimmed shell at the most common value.

Partition $S$ by the parities of its first $d/2$ coordinates. At least $2^{-d/2}|S|^2$ ordered pairs $(x,y)$ have the same class. Each class is invariant under independent sign changes. For a matched pair chosen uniformly, one may therefore change the signs of $y$ uniformly and independently without changing its law. Conditional on the original pair, the second moment of the resulting inner product is

$$
\sum_i x_i^2 y_i^2\le R^4 d^{-1/2}.
$$

Set $\epsilon=d^{-1/8}$. At most a fraction $d^{-1/4}$ of the pairs have $|x\cdot y|>\epsilon R^2$. Pigeonholing the remaining integer inner products gives one fixed $t$, with $|t|\le\epsilon R^2$, attained by at least

$$
M\gg |S|^2\,2^{-d/2}R^{-2}
$$

matched pairs. The two vectors $x+y,x-y$ belong to the rectangular lattice $\Lambda=(2\mathbb Z)^{d/2}\times\mathbb Z^{d/2}$ and have squared norms $2m+2t$ and $2m-2t$, respectively. Both radii are at most $\sqrt{2(1+\epsilon)}R$.

Each of these two shells in $\Lambda$ has size at most

$$
V_d R^{d-2}\exp\!\left(O(d^{7/8}+d/\log d+\log d)\right).
$$

In fact reserve the last two unrestricted coordinates. The other $d-2$ coordinates have at most

$$
2^{-d/2} V_{d-2}\big(\sqrt{2(1+\epsilon)}R+2\sqrt d\big)^{d-2}
$$

choices, by disjoint lattice cells of volume $2^{d/2}$. For each choice, the final two coordinates represent a nonnegative integer $h\ll R^2$ as a sum of two squares. There is one choice if $h=0$; for positive $h$ the number is bounded by $4\tau(h)=\exp(O(d/\log d))$ using the classical divisor bound. Now $V_{d-2}/V_d=d/(2\pi)$, and $2^{-d/2}(\sqrt2)^{d-2}=1/2$. The same estimate applies to $S$, using covolume one and radius $R$ for its first $d-2$ coordinates. The two-square bound used here also appears in the lattice-sphere estimates of [Solymosi and Stojaković](https://arxiv.org/abs/1107.0327).

## Lines and projection

In real projective $(d+1)$-space take all points $(1,0,x)$ and $(0,1,y)$ for $x,y\in S$. For the $M$ selected pairs include the points $(1,1,x+y)$ and $(1,-1,x-y)$, taking each point only once. In each of the four support hyperplanes the points lie in an affine chart on a sphere, so a line in that chart has at most two of them. The four hyperplanes belong to the pencil determined by the first two coordinates, and none of the selected points lies in its common intersection. A line lying in one support and outside their common intersection therefore contains selected points only from that support. Every other line meets each support at most once. This proves the five-point exclusion.

For each selected pair the displayed four representatives are $A,B,A+B,A-B$. They are four distinct points of a line, with parameters $0,\infty,1,-1$ and cross-ratio $-1$. Two such lines with the same endpoints in the first two supports come from the same ordered pair, and each line uniquely determines these two endpoints. Thus there are at least $M$ distinct harmonic four-point lines. A generic real projective linear projection to the plane preserves distinctions between the finitely many points and preserves every noncollinear triple: the finitely many required minors are nonzero polynomial conditions, each attainable by a linear map. Its restriction to each counted line is projective and preserves the cross-ratio. Choosing an affine chart avoiding the finite image yields real planar points.

## Choice of parameters for every $N$

Let $a=(\log 2)/2$. Choose the even integer $d$ nearest to $\sqrt{2\log N/a}$ and choose the positive real radius $R$ by

$$
V_dR^{d-2}=N\exp\!\big(-d/\sqrt{\log d}\big).
$$

Stirling's estimate $\log V_d=-(d/2)\log d+O(d)$ gives $\log R=(\log N)/d+O(\log d)=\Theta(d)$. The point count across all four layers is at most $N$ for sufficiently large $N$ because the slack $d/\sqrt{\log d}$ dominates the shell error. We have $|S|\ge N\exp(-o(d))$. Pad the finite planar set to exactly $N$ points by choosing each new point outside all lines spanned by previous pairs. The selected lines survive. Finally

$$
\log(N^2/M)\le ad+2\log R+o(d)
=(2\sqrt{\log 2}+o(1))\sqrt{\log N}.
$$

This is the stated base-two form.

The accompanying [Lean lemmas](HarmonicFourLines.lean) prove the two-root property for the quadratic restriction of a sphere, the two shell identities and the sign-average second moment. The asymptotic lattice estimate and projection argument are given above. The [exact example generator](harmonic_four_lines.py) tests six integral circles, verifies every collinear triple after projection, and checks all line multiplicities. At squared radius 325 it gives 80 points, 32 selected four-point lines and 2,968 two-point lines; these account for all $\binom{80}{2}$ pairs.
