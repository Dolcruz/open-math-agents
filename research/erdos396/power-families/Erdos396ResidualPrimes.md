# Large-prime residue classes for four consecutive binomial divisors

Let $B(n)=\binom{2n}{n}$, $W(n)=n(n-1)(n-2)(n-3)$ and
$$M=120\cdot240^3=1658880000,\qquad t=18269+Mk,\qquad
 x=(t^2-3961)/240,\qquad N=(x^3-61x+180)/120.$$
For some $\epsilon>0$, on a set of positive integers $k$ of lower natural density **greater than $0.03$**, one has
$$v_p(W(N))\le v_p(B(N))\qquad
   \text{for every prime }p\le N^{1/6+\epsilon}\ \text{or}\ p>N^{7/24}.$$
With upper exponent $3/10$ the lower density exceeds $0.19$. With upper exponent $1451/5000=0.2902$ it exceeds $0.001$. The value of $\epsilon$ may differ in these assertions. Each gives $\gg Y^{1/6}$ distinct endpoints up to $Y$. These estimates narrow the intermediate prime interval on the degree-six family. The remaining primes and the full arbitrary-length Erdős problem are open here. [Earlier construction and small-prime method](./Erdos396CubicFibres.md) · [Earlier complementary-divisor sieve](./Erdos396CofactorBands.md) · [Erdős 396 assignment](https://lefttosolve.com/p/Erdos396.erdos_396.R3.H2)

Above $t^{5/3+\eta}$, for any fixed $\eta>0$ and all sufficiently large $k$, six quadratic factors always satisfy their prime requirements. For each of the other five the possible failure classes occupy exactly one quarter of the units in a fixed modulus. Every one of the five can in fact be the **only** unpaid prime factor of the entire four-row product at an explicit endpoint. [Lean proofs of five isolated deficits](./Erdos396FiveDeficits.lean)

## Two exact carry tests

Set $P(t)=MN=(t^2-3961)^3-61\cdot240^2(t^2-3961)+180\cdot240^3$. The integer factors of $P-iM$ are the eleven monic quadratics $f=t^2+at+b$ in the table below and the two linear factors $t\pm61$ at $i=2$. For $j=2,3$ write $P=f^j Q_j+R_j$ by polynomial division. Here
$$Q_2=t^2-2at-3\cdot3961+3a^2-2b,\qquad Q_3=1.$$
The degrees of the remainders are at most three and five, respectively. Their leading coefficients are nonzero and have the signs shown. If $p\mid f(t)$, write $f(t)=ph$. Then
$$\frac{N}{p^j}=\frac{h^jQ_j(t)}{M}+\frac{R_j(t)}{Mp^j}.$$
At $p>t^{5/3+\eta}$, $2|R_j(t)|<p^j$ for both indices. The first summand modulo one is the listed rational phase $H_j$ multiplied by $p^{-j}$, using inversion in its reduced denominator. Indeed $t=18269\bmod M$ and $H_j=\{f(18269)^jQ_j(18269)/M\}$. For its resulting residue $z\in[0,1)$ a carry occurs exactly when $z>1/2$, when $z=1/2$ and $R_j>0$, or when $z=0$ and $R_j<0$. This boundary convention follows by adding the small signed correction. The general integer version, including zero correction, is verified in Lean. [Carry identity and residue table](./Erdos396ResidualPrimes.lean)

The first carry position fails because $N=i\bmod p$, $0\le i\le3$. All positions from four on fail because $p^4>2N$. Distinct quadratic and linear factors have bounded common divisors by their fixed nonzero resultants. Also $p^2>f(t)>0$. Thus the full demand at this prime is one and the two table tests determine its exact supply. These statements apply to actual prime divisors; the fractions in the last column count unit classes.

| Row $i$ | $f(t)$ | $H_2$, sign of $R_2$ | $H_3$, sign of $R_3$ | Both fail |
|---:|---|---|---|---:|
| 0 | $t^2-5161$ | $5/6,+$ | $1/3,+$ | 0 |
| 0 | $t^2-4921$ | $83/120,-$ | $71/120,+$ | 0 |
| 0 | $t^2-1801$ | $3/5,+$ | $1/5,-$ | $1/4$ |
| 1 | $t^2-4201$ | $23/30,-$ | $13/15,+$ | 0 |
| 3 | $t^2-6121$ | $9/10,+$ | $4/5,+$ | $1/4$ |
| 3 | $t^2-3001$ | $67/120,-$ | $79/120,-$ | $1/4$ |
| 3 | $t^2-2761$ | $2/3,+$ | $2/3,-$ | 0 |
| 1 | $t^2+120t+3359$ | $0,-$ | $0,-$ | 0 |
| 1 | $t^2-120t+3359$ | $103/120,+$ | $91/120,+$ | $1/4$ |
| 2 | $t^2+30t-3631$ | $2/3,-$ | $2/3,-$ | 0 |
| 2 | $t^2-30t-3631$ | $641/2560,+$ | $777/2560,+$ | $1/4$ |

For example, in $t^2-1801$ a large prime fails exactly when $p=2\bmod5$. For $t^2-6121$ it fails exactly when $p=3\bmod5$.

### Optimality within this sextic

For every residue $w\bmod M$ giving integral $x,N$, sum the eleven fractions of units with two failed cuts. The minimum is **$5/4$**. The possible sets of rows admitting any such formal class are exactly $\{0,2,3\}$ and $\{0,1,2,3\}$. This is an obstruction to removing the remaining prime conditions merely by selecting a different parameter residue. It does not give a lower bound for the asymptotic frequency of prime divisors in those classes.

Here is an exhaustive count small enough to reproduce. Factor $M=2^{15}3^45^4$. For each of the three prime powers $m$ enumerate all local $w$ satisfying the divisibility conditions for $x,N$. At a single factor let $d=\gcd(f(w),m)$. In counting units one may replace $f(w)$ by $d$, since there is a unit $u$ with $f(w)=du\bmod m$ and the unit variable $p^{-1}$ can be multiplied by $u$. This replacement may be performed separately at each factor since we are summing the eleven marginal weights. Keep the ordered pairs $(d^2Q_2(w),d^3)\bmod m$ for each of the eleven. The counts of admissible local residues are $5120,54,150$, and the counts of distinct lists are $160,6,6$. Combine the $5760$ possibilities by CRT, reduce the phase denominators and enumerate the units. Sixteen normalized lists attain $5/4$. The smallest possible number of factors admitting failures is four, a different criterion. [Exact enumeration and rational bounds](./Erdos396ResidualPrimes.py)

### Five isolated deficits

At each line of this table Lean proves $p$ prime, $p\parallel W(N)$, $p\nmid B(N)$ and $W(N)/p\mid B(N)$. The endpoints use the same formula and the same progression as the theorem. The certification uses explicit Lucas primality certificates, factorization of the quotient, and Kummer's formula independently at every required prime.

| Factor containing the unpaid prime | $k$ | $p$ |
|---|---:|---:|
| $t^2-1801$ | 95 | 410643990064736947 |
| $t^2-6121$ | 124 | 123983117338145383 |
| $t^2-3001$ | 1926 | 1149554450444516887747 |
| $t^2-120t+3359$ | 771799 | 145321297162199437135084373 |
| $t^2-30t-3631$ | 12 | 2201510321014587137 |

Substitution also gives $2|R_j(t)|<p^j$ at both cuts for each listed factor. This verifies the stabilization condition directly at these finite examples.

## A congruence refinement of the complementary-divisor sieve

Fix one of the table factors. With $d$ the full $2,3,5$-part of $f(18269)$, put $H(k)=f(18269+Mk)/d$ and let $q$ be the least common denominator of the two phases for this factor. The coefficients are integral. Moreover $H$ is constant and a unit modulo $q$, and has no fixed prime divisor. Indeed the linear and quadratic coefficients after division are multiples of $q$ and of 30, as checked in the arithmetic file. At every prime outside $2,3,5$, the leading coefficient is a unit and the prime is greater than the degree. The squarefree part of the discriminant of each factor contains a prime other than $2,3,5$. Thus its nonprincipal quadratic splitting character $\chi_\Delta$ is not induced by any character modulo $q$.

Suppose $k\asymp X$ on a proportional interval, $H(k)=ph$ with $p>X^\beta$ and $5/3<\beta<2$. A fixed multiplier of $X^\beta$ gives the same limits. The cofactor satisfies $h\ll X^{2-\beta}$ and $h$ is a unit modulo $q$. If the prime belongs to a set $U$ of unit classes modulo $q$, then $h\bmod q$ belongs to the set $H(0)U^{-1}$ of equal cardinality. For this fixed quadratic the upper density of such pairs, normalized by interval length, is at most
$$2\frac{|U|}{\varphi(q)}\log\frac1{\beta-1}.$$

To prove the residue refinement, use the positive cofactor sum in Martin's upper-bound sieve. With $\sigma$ the number of roots of $H$ modulo an integer, its harmonic weight is $A(h)/h$, where $A=G\sigma^*$, $G(h)=\prod_{\ell\mid h}(1-\sigma(\ell)/\ell)^{-1}$ and $\sigma^*(\ell^a)=\sigma(\ell^a)-\sigma(\ell^{a+1})/\ell$. At primes dividing $q$ all positive-exponent root counts are zero. The unrestricted sum through $Y$ is $C\log Y+O(1)$, with its constant cancelling the sieve product. [Martin, equations (51)–(56)](https://arxiv.org/pdf/math/9807102)

For a nonprincipal character $\psi\bmod q$, the series of $A(h)\psi(h)$ factors as $L(s,\psi)L(s,\psi\chi_\Delta)E(s)$ with the coefficients of $E$ absolutely summable against $n^{-\sigma}$ for every $\sigma>1/2$. Indeed at good primes $A(\ell)=1+\chi_\Delta(\ell)+O(1/\ell)$ and $A(\ell^j)=O(1)$ uniformly in $j$ by simple lifting. At each fixed bad prime the number of roots at every level stays bounded: completing the square embeds the quadratic congruence, with bounded multiplicity, into a square-root congruence for its fixed nonzero discriminant, and its number of roots is bounded independently of the level. Both characters in the two $L$-factors are nonprincipal, hence periodic with bounded partial sums. Dirichlet's hyperbola identity gives $O(\sqrt Y)$ for the summatory function of their convolution. Convolving with $E$ gives $O(Y^{3/4})$ and therefore a bounded twisted harmonic sum. Orthogonality now gives the proportion $|U|/\varphi(q)$ of the unrestricted logarithmic main term throughout fixed power bands.

On $X^a<h\le X^b$ choose sieve level $X^{1-b-\delta}$. The same upper linear sieve as in the existing complementary-divisor estimate then costs at most $2(|U|/\varphi(q))(b-a)/(1-b-\delta)+o(1)$, since the restriction on $h$ preserves the individual upper bound and the absolute remainder estimate. This includes the initial interval $1\le h\le X^b$ with $a=0$ by the same harmonic asymptotic. All cofactor exponents needed here are below $1/3$. Subdivide, let $\delta$ and the mesh tend to zero, and integrate $2\,du/(1-u)$ through $u=2-\beta$. Taking $U$ to be the bad units in each of the five rows of the table with nonzero weight gives total upper loss
$$\frac52\log\frac1{\beta-1}.$$
No independence of large factors is assumed. [Sieve levels and remainder estimates](./Erdos396CofactorBands.md)

## Joining the small-prime and large-prime ranges

The small-prime computation on this progression uses the degree-six Weyl and quadratic-slope estimates from the preceding construction, including prime-root averaging for the irrational slopes. Write $u=\log p/\log X$, $J=\{m\in\{1,\ldots,5\}:u<m/(m+1)\}$ and $h=\lfloor6/u\rfloor-6$. For $u<1$, the seven centered quadratics contribute a total bad weight at most $7/2^{h+|J\cup\{1,3,5\}|}$; the four translated ones contribute $4/2^{h+5}$. These weights multiply $du/u$. [Cubic-fibre estimate and small-prime details](./Erdos396CubicFibres.md) · [CurioSAI's quadratic-slope argument](https://github.com/parton69/open-math-agents/blob/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/four-consecutive-middle.md)

For each of the two linear roots $\pm61$, all five positive-order Taylor coefficients through order five are nonzero. Among the other $5-|J|$ positions the stabilized numerator for cut $j$ is
$$p^{-j}\sum_{\nu\ge j}D_\nu P(r)(18269-r)^\nu\bmod M,$$
with the sign of $D_{j-1}P(r)$ on a boundary. Counting the unit classes for which none of these cuts succeeds, then multiplying their fraction by $2^{-h-|J|}$, accounts for the root. The common reduced phase denominators are $50625$ and $7680$, respectively. Every nonempty Fourier mode among the free positions has a power saving on trimmed bands by the same Weyl estimate, also after fixing the unit class in these finite moduli. Summing the band lengths gives total upper loss less than $0.24977$. The exact computation includes the small tail $\lfloor6/u\rfloor\ge40$ with majorant $13/2^{38}$ and encloses all logarithms by rational numbers.

The lower-prime bound holds through any fixed multiple of $X$. For the extension from $X$ to $X^{1+\gamma}$ the upper-bound sieve for small roots of a prime-modulus quadratic costs $O(\gamma)+o(1)$, with a constant independent of sufficiently small $\gamma>0$. Apply it to the eleven fixed quadratics; the linear factors are smaller than a fixed multiple of $X$. [CurioSAI's upper-bound sieve using Ngo's quadratic-root estimate](https://github.com/parton69/open-math-agents/blob/05cdea168b2c137b7906e7980103daf930444787/research/erdos396/curiosai/four-consecutive-beyond.md)

It follows that before the small extension the lower density exceeds $1-0.24977-(5/2)\log(1/(\beta-1))$. For $\beta=7/4$ this exceeds $0.031$, for $\beta=9/5$ it exceeds $0.192$, and for $\beta=4353/2500$ it exceeds $0.0015$. Take $\gamma$ small enough to preserve the stated strict margins. Since $N\asymp X^6$, one can take $\epsilon=\gamma/12$ and the upper endpoint exponent is $\beta/6$. Fixed constants at the cofactor boundary are absorbed by continuity of the displayed sieve bound. Applying the result on each proportional interval and summing dyadically proves the claimed lower natural densities.

The sieve conclusions are on paper. The included arithmetic checks the finite bounds exactly. The Lean files verify the integer carry criterion, the modular table, a strict numerical sieve margin and the five complete isolated-deficit certificates. None of these results proves the arbitrary-length assertion.
