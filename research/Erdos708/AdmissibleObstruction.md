# Admissible tuples and partial matchings for interval product covers

Let $A\subseteq[1,M]$ consist of $n$ positive integers and let $I$ be an interval of $M$ consecutive positive integers. Write $\tau(A,I)$ for the minimum size of a subset of $I$ whose product is divisible by $\prod_{a\in A}a$. Call $b\in I$ eligible for $a$ when $a/\gcd(a,b)$ is $1$ or a prime power. Equivalently one can delete the full power of a single prime from $a$ and the remaining cofactor divides $b$, with the input $1$ eligible everywhere.

**Theorem 1.** Even with a free choice of the prime for each input, an injective assignment of eligible interval elements need not exist. Along arbitrarily large $M$ the deficiency can be at least $(\log 2-o(1))M/(\log M)^2$. There are concrete examples of lengths 23,521 and 46,433. For both of the specified intervals, nevertheless, $\tau(A,I)\le2|A|$ holds simultaneously for every $A\subseteq[1,M]$.

**Theorem 2.** For arbitrary $A,I$, put $\omega(a)=|\{p:p\text{ prime},\ p\mid a\}|$, with $\omega(1)=0$. Let $A_j=\{a\in A:\omega(a)\ge j\}$ and let $\delta_j$ be the deficiency of a maximum eligible matching from $A_j$ into $I$. Then
\[
       \tau(A,I)\le \sum_{a\in A}\min(2,\omega(a))+\sum_{j\ge3}\delta_j. \tag{1}
\]
In particular a matching on the inputs with at least three distinct prime divisors suffices for an exact $2n$ bound. A positive deficiency on lower-support inputs need incur no cost at all.

## Why the full matching fails

Take $A$ to consist of the numbers through $M$ with at least two distinct prime divisors. Then $|A|=M-1-\Pi_*(M)$, where $\Pi_*$ counts primes and proper prime powers. After deletion of any one prime power a nontrivial cofactor survives. Every prime dividing such an input is at most $M/2$. An eligible host for any of them must therefore have a prime divisor at most $M/2$.

Hensley and Richards proved that for every fixed $\varepsilon>0$ and all sufficiently large $M$ there is an admissible set of positions $H$ in an interval of $M$ integers with at least $\pi(M)+(\log2-\varepsilon)M/(\log M)^2$ elements, up to a harmless change of one in the interval endpoints. Admissibility means that $H$ misses a residue class at every prime. For every prime $p\le M/2$ choose a missing residue $r_p$. The Chinese remainder theorem gives a common positive shift $s$ with $s\equiv-r_p\pmod p$. All the positions $s+t$ for $t\in H$ then lack a prime divisor up to $M/2$. This argument only concerns divisibility by a finite set of primes. The theorem about admissible tuples is unconditional. [Hensley and Richards, *Primes in intervals*, Section 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa25/aa2548.pdf)

At most $M-|H|$ hosts are eligible. The deficiency is at least $|H|-1-\Pi_*(M)$, giving Theorem 1's asymptotic estimate since $\Pi_*(M)-\pi(M)=O(\sqrt M\log M)$. We may take $M$ through multiples of six to have $M=\max A$.

## Charging the uncovered prime powers

Choose any subset $S\subseteq A$ and assign it distinct hosts $f(a)$. Start with their image. For matched $a$, charge the primes dividing $a/\gcd(a,f(a))$. For unmatched $a$, charge all its prime divisors. At each positive layer $p^j$, inputs divisible by $p^j$ that do not charge $p$ already have distinct representatives divisible by $p^j$. The deficit at this layer is bounded by the total number of charges at $p$.

Each interval of length $M$ contains at least $\lfloor M/p^j\rfloor$ multiples of $p^j$, enough for the entire input prefix. Adding an unused element from the highest deficient layer reduces every positive deficit at this prime by one. Repairing the primes and taking the union gives the general estimate
\[
 \tau(A,I)\le |S|+\sum_{a\in S}\omega(a/\gcd(a,f(a)))+
                          \sum_{a\in A\setminus S}\omega(a). \tag{2}
\]
Only positive exponents matter in this calculation. The Lean theorem also allows a prescribed superset of the primes charged by each input. [PartialMatching.lean](PartialMatching.lean)

For eligible matchings on $A_3$ the cost of each matched input in (2) is at most two. Consider the inputs in descending order of $\omega$, adding an input whenever the retained set can still be matched. The matchable sets are the independent sets of a transversal matroid. Equivalently, the matching augmentation theorem shows that any maximal matchable subset of a given layer has maximum cardinality. Thus, for each $j\ge3$, the retained inputs in $A_j$ have cardinality $|A_j|-\delta_j$. The number of unmatched inputs in these layers, summed over $j$, is exactly the sum of the excesses $\omega(a)-2$ over unmatched $a\in A_3$. This gives (1).

## Finite certificates

The following data use admissible tuples by Thomas Engelsma and Andrew Sutherland in the MIT database. With $H$ indexed from zero, choose the least missing nonnegative residue for each prime $p\le M/2$ and take $s$ to be the least positive simultaneous solution. The interval is $[s,s+M-1]$.

| $M$ | Tuple size | Inputs with $\omega\ge2$ | Hosts divisible by a prime $\le M/2$ | Shortage | Inputs with $\omega\ge3$, all matched |
|---:|---:|---:|---:|---:|---:|
| 23,521 | 2,684 | 20,838 | 20,837 | 1 | 11,909 |
| 46,433 | 4,966 | 41,552 | 41,467 | 85 | 24,878 |

The verifier checks the tuple digest, tests the missed residues directly, reconstructs the Chinese-remainder shift and counts the eligible positions by an integer sieve. It then constructs the matching on all inputs with $\omega\ge3$, checks distinctness and independently divides every input by its gcd with its assigned host. Restrict that single matching to any input subset and apply (1) to get the asserted universal $2|A|$ bound on each of these two intervals. For the particular full obstruction families, all eligible positions together already cover the input product: they include every multiple in the interval of every prime occurring in the inputs. [Engelsma's tuple](https://math.mit.edu/~primegaps/tuples/admissible_2684_23520.txt) · [Sutherland's tuple](https://math.mit.edu/~primegaps/tuples/admissible_4966_46432.txt) · [Verification script](AdmissibleObstruction.py)

## Using the whole neighborhood of a failed match

There is a second option for handling unmatched inputs. Start with a maximum eligible matching on all of $A$ with deficiency $\delta$. Let $X$ be the input vertices reachable by alternating paths from the unmatched inputs, and let $Y$ be their full interval neighborhood. Then $|Y|=|X|-\delta$, and all the inputs outside $X$ are matched into $I\setminus Y$. Use every host in $Y$ together with these outside representatives.

For an integer $d\ge1$, put $X_d=\{a/d: a\in X,\ d\mid a\}$ and $I_d=\{b/d:b\in I,\ d\mid b\}$. Write $N_{I_d}(X_d)$ for the eligible neighborhood of these quotients. Multiplication by $d$ carries this neighborhood into the multiples of $d$ in $Y$, since
\[
                       du/\gcd(du,dv)=u/\gcd(u,v).
\]
Consequently the positive layer $d$ for $X$ has deficit at most $E_d=(|X_d|-|N_{I_d}(X_d)|)_+$. Allowing one repair per outside representative and using the preceding positive-layer procedure proves
\[
 \tau(A,I)\le 2n-|X|-\delta+
                   \sum_{p\le M}\max_{j\ge1,\ p^j\le M} E_{p^j}, \tag{3}
\]
where the sum is over primes. No compatible matching of the quotient neighborhoods is required.

In particular, if every multiple in $I$ of each prime $p$ in some set $P$ lies in $Y$, the $X$-layers at all these primes cost zero. One can replace the sum in (3) by $\sum_{a\in X}|\{p\mid a:p\notin P\}|$ as an upper bound on the actual repair cost, since each other layer deficit is at most its full input demand. Inequalities (1) and (3) give remaining sufficient targets for the unrestricted problem, which allows arbitrary inputs and shifts. [Erdős Problem 708](https://www.erdosproblems.com/708)
