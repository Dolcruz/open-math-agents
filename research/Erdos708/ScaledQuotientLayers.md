# Scaled quotient layers in shifted interval products

Let $A$ be a set of $n$ distinct positive integers at most $M$. For each $a$ choose a divisor $d_a$ such that $a/d_a$ is one or a prime power, and a divisor $c_a$ of $d_a$. Put $k_a=d_a/c_a$. For each scale $c$ define
\[
 m_{ck}=\#\{a:(c_a,k_a)=(c,k)\},\qquad h_{ck}=\max_{\ell\ge k}m_{c\ell}.
\]
All sums below are over positive indices. If
\[
                 L=\sum_{c,k}c\,h_{ck}\le M ,
\]
then every interval $I$ of $M$ consecutive positive integers admits a product cover of size at most
\[
 \#\{a:d_a<a\}+\sum_{c,k}h_{ck}
  = n+\#\{a:d_a<a\}+\sum_{c,k}(h_{ck}-m_{ck}).                 \tag{1}
\]
In particular if the multiplicities at each scale are nonincreasing in $k$, the bound is at most $2n$. A total of $o(n)$ holes under the decreasing envelopes suffices for the asymptotic bound. Distinct scales need not be coprime.

## Proof

List the $a$ in each $(c,k)$ bucket in any order. Put its $j$th member into row $(c,j)$. This row uses distinct quotients $k$; write $K=\max\{k:m_{ck}\ge j\}$. Reserve a disjoint block of $cK$ consecutive elements of $I$ for it, and select the $K$ multiples of $c$ in this block. Their quotients by $c$ are $K$ consecutive positive integers. The total block length is $L$, by counting the columns under each decreasing envelope. The total number of selected hosts is $\sum h_{ck}$.

At every prime-power layer $p^t$ these hosts meet at least the demand from the designated divisors $d_a=ck$ in this row. If $p^t\mid c$, every host counts and there are at most $K$ entries. Otherwise put $q=p^{t-v_p(c)}$. Among the distinct indices $k\le K$ at most $\lfloor K/q\rfloor$ are multiples of $q$, and any $K$ consecutive quotients include at least that many. Summing over disjoint blocks preserves these inequalities. The layer deficit for a prime $p$ is therefore at most the number of inputs whose deleted part is a positive power of $p$. The full interval has enough multiples of every prime power because $A\subseteq[1,M]$. The [positive-layer repair lemma](PartialMatching.lean) supplies all missing factors with at most one extra host per deletion, giving (1).

At a single scale $c=1$, selecting one consecutive block of length $\sum_k h_{1k}$ also suffices for the designated divisors. The use of several scales allows different blocks to supply different input biases.

## Fractional assignment

One may specify allowed pairs $(c,k)$ separately for each input, requiring $ck\mid a$ and $a/(ck)$ to have at most one prime divisor. Send one unit of fractional flow from each input to its allowed pairs, and let $w_{ck}$ be the mass received at a pair. Set $b_{ck}=\lceil\max_{\ell\ge k}w_{c\ell}\rceil$. The bipartite flow with integer capacities $b_{ck}$ at the pairs has an integral solution assigning every input to one pair, by network-flow integrality. The resulting integer entries and their decreasing envelopes are at most $b_{ck}$. Consequently $\sum c b_{ck}\le M$ suffices for a cover of size at most $n+\sum b_{ck}$. The cost can be smaller if some assigned inputs require no deletion.

## A family with large excess at individual primes

Let $N\to\infty$, choose four distinct primes in $[N^{1/10},2N^{1/10}]$, and let $c_1,c_2$ be the products of the first and the last pair, respectively. Put $r_1=11$, $r_2=13$, and take the union of the two sets $\{r_ic_i k:1\le k\le N\}$. The maximum satisfies $M\asymp N^{6/5}$. A duplicate is a multiple of $r_1c_1r_2c_2$, so there are $O(N^{4/5})$ duplicates, and $n=2N-O(N^{4/5})$. Assign each duplicate to one side. Delete $r_i$ from side $i$ and use scale $c_i$. The block lengths sum to at most $(c_1+c_2)N\le M$, since $M\ge11N\max(c_1,c_2)$. The selected hosts cost at most $2N$ before repair, proving $\tau(A,I)\le 2n+O(N^{4/5})$ for every shift.

For each of the four moving primes $p$, at least $N$ inputs are multiples of $p$. A plain block of $n$ hosts guarantees only $\lfloor n/p\rfloor=o(N)$ at this layer. Hence the four individual positive excesses in the [single-block estimate](TypicalInputs.md) sum to at least $(4-o(1))N=(2-o(1))n$ before accounting for any other prime. The distinction persists strictly inside $M<n^2$. This example demonstrates a gain over that estimate; other structured-input theorems may also cover the family. The [finite check](check_quotient_layers.py) verifies the selected hosts, the repairs, and the product division directly.

The exact scaled layer comparison is formalized in [QuotientRows.lean](QuotientRows.lean).
