# Unitary perfect numbers with at most twelve prime divisors

**Theorem.** For a positive integer \(n\) with at most twelve distinct prime divisors, the equation \(\sigma^*(n)=2n\) has exactly the five solutions

\[
       6,\quad 60,\quad 90,\quad 87360,\quad 146361946186458562560000.
\]

In particular any further unitary perfect number must have at least twelve distinct **odd** prime divisors. Wall's general exclusion gives at least nine odd prime divisors. The number of prime divisors here includes each base once, regardless of its exponent. [Wall's nine-component theorem](https://www.fq.math.ca/Scanned/26-4/wall.pdf) · [Exact enumeration](unitary_fixed_count.py)

## Bounds for the next component

Write the exact prime powers in \(n\) as \(x_i=p_i^{e_i}\), with distinct bases. The required product is \(\prod_i (1+1/x_i)=2\). A positive odd solution would have exactly one prime divisor because each successor \(x_i+1\) is even and \(v_2(2n)=1\). A single component would give \(x_1+1=2x_1\), and \(n=1\) also fails. Thus a solution has a binary component.

Choose components in increasing order until two remain. Suppose the product of the chosen abundancy factors is \(A/B\) in lowest terms. There are \(s\ge2\) remaining components and \(h=2B-A>0\). For their least value \(x\),

\[
                x>\frac{A}{h},\qquad x+1\leq\frac{2Bs}{h}.
\]

The first inequality follows from \((A/B)(1+1/x)<2\). For the second, the inverse of the remaining product is \(A/(2B)\), and \(\prod_i(1-1/(x_i+1))\ge1-\sum_i1/(x_i+1)\ge1-s/(x+1)\). These bounds give a finite interval at every nonterminal state, without any assumed upper limit on \(n\) or its prime powers.

## Required prime bases

For each prime \(p\) keep the integer

\[
      D_p=\sum_{\text{chosen }x_i}v_p(x_i+1)
          -v_p(2)-\sum_{\text{chosen }x_i}v_p(x_i).
\]

If \(D_p>0\), an unchosen component with base \(p\) and exponent at least \(D_p\) is required. If that base was already chosen the branch is impossible. If 2 is unchosen, its exponent is at least \(D_2+s-1\), since the other \(s-1\) remaining successors are even. If 2 is chosen, the remaining successors must supply exactly \(-D_2\) factors of 2. Reject a branch if there are too many required bases or too few available factors of 2.

At a proposed lower threshold \(t\), a required base contributes at most \(1+1/u\), where \(u\) is the smallest permitted power of this base at least \(t\). Each further component contributes at most \(1+1/t\). If the product of these upper estimates times \(A/B\) falls below two, every threshold at least \(t\) is excluded.

If every remaining base is required, enumerate just the powers of those bases in the interval. If only one base is free and the least component uses it, every prime divisor of \(x+1\) belongs to the chosen or required bases. The base of \(x\) cannot divide \(x+1\). A chosen prime \(p\) may occur in \(x+1\) with exponent at most \(-D_p\). For a chosen 2 reserve at least \(s-1\) more factors for the remaining successors. Enumerate every product satisfying those conditions in the interval for \(x+1\). In all other cases enumerate all prime powers in the interval. These cases include all powers of every possible free base.

## Completing the last two factors

Let \(x,y\) be the remaining values, in either order. Their identity becomes

\[
              (hx-A)(hy-A)=2AB,\qquad
              y=\frac{A(x+1)}{hx-A}.
\]

The factors on the left are positive integers, so \(x\le(2AB+A)/h\). At least one base is required. If the binary component is still missing, it is required. Otherwise, with \(1<A/B<2\), \(A/\gcd(A,2)>1\), and a prime divisor of that integer must be supplied by a remaining component. Select a required base, run through all its permitted powers up to the displayed bound, and test the expression for \(y\) for integrality, the prime-power condition and distinctness of bases. Every accepted tuple is also tested against the original product.

## Exact results

| Total number of distinct prime divisors | Solutions |
|---:|---|
| 0, 1 | None |
| 2 | 6 |
| 3 | 60, 90 |
| 4 | None |
| 5 | 87360 |
| 6 through 11 | None |
| 12 | 146361946186458562560000 |

For twelve prime divisors the search passes 11,687 states to the two-component routine. Its only solution has components \(2^{18},3,5^4,7,11,13,19,37,79,109,157,313\). The calculation uses integer inequalities and checks factorizations by multiplication and Lucas primality certificates. Run \(\texttt{python unitary_fixed_count.py 2 3 4 5 6 7 8 9 10 11 12}\) to reproduce the table.

## Independent one-component completion

The second calculation keeps the required abundance \(N/D\) of the unchosen components in lowest terms. An unchosen component must supply each prime power dividing \(D\). The condition \(\gcd(D,\prod x_{\rm chosen})=1\) therefore rejects impossible states. A separate list records the lower bound on each required prime power. The initial list contains 2. If the binary component is still missing, the \(s-1\) unchosen odd successors raise its minimum exponent to \(v_2(D)-v_2(N)+s-1\).

If two or more bases remain undetermined, enumerate the least component as before. Once there is at most one undetermined base, enumerate the **least component with a required base**. It can be the second smallest component overall. Put \(h=N-D\), and let \(L\) be the greater of the inherited lower bound for an undetermined prime power and \(\lfloor D/h\rfloor+1\). If the least required component is first overall, it is at most \(\lfloor sN/h\rfloor-1\). Otherwise let \(x\ge L\) be the one smaller component. Removing its abundance leaves the ratio \(Nx/[D(x+1)]\). The least of the remaining \(s-1\) components is therefore at most

\[
 \left\lfloor\frac{(s-1)Nx}{hx-D}\right\rfloor-1
 \ \le\ \left\lfloor\frac{(s-1)NL}{hL-D}\right\rfloor-1.
\]

The rational function decreases for \(x>D/h\). The larger of the two bounds covers every power of the least required base. Choosing it raises the lower bounds on the other already-required bases. An undetermined base keeps its previous lower bound. When one component remains, its unique possible value is \(D/(N-D)\). Check integrality, the required base, and coprimality with all chosen components.

This calculation reproduced the complete table. With only the elementary bound for the least component, 287 states reached the one-component check at twelve prime divisors. Using the upper estimate from the required bases before enumerating the least component reduces this to 245. Both runs returned Wall's number alone. [Independent enumeration](unitary_support_search.py)
