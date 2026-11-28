# Product covers from scaled arithmetic progressions of quotients

Let $I$ contain $M$ consecutive positive integers and let $A\subseteq[1,M]$. Choose for each input a divisor obtained by deleting at most one prime power, and partition the resulting **occurrences** into rows. Fix a squarefree integer $Q\ge2$. Each row has a scale $c$ and consists of divisors $ck$ with distinct $k$, all in one progression of $K$ consecutive terms of step $Q$ and all coprime to $Q$ after division by $c$. Let $g$ be the part of $c$ supported on primes dividing $Q$, and set $h=c/g$. Assign the row to a unit residue $r\bmod Q$ of your choice. Require for each pair $(g,r)$ separately that
\[
        \sum_{\text{rows assigned to }(g,r)} hK
                    \le \left\lfloor\frac{M}{gQ}\right\rfloor .       \tag{1}
\]
Define $J$ for each row to be the number of distinct primes dividing any of its indices $k$. If $D$ inputs had a nonempty deletion, then
\[
                    \tau(A,I)\le \sum_{\rm rows} K + D+\sum_{\rm rows}J.       \tag{2}
\]
Thus for fixed $Q$, rows with $k\le C K$ for any fixed $C$, total holes $o(|A|)$, and minimum $K$ tending to infinity give the conjectured asymptotic bound. More generally it is enough that the total $J$ and the number of holes are $o(|A|)$. The row capacity (1) is independent between different exact prime valuations and unit residues.

## Host selection

List in increasing order the hosts $b$ with $b\equiv gr\bmod gQ$. They have exact $Q$-supported part $g$. Different pairs $(g,r)$ have disjoint lists, and each list has at least $\lfloor M/(gQ)\rfloor$ members. Reserve a run of $hK$ members of this list for each assigned row. Every $h$th member in this run is divisible by $c$, since $\gcd(h,Q)=1$. Select these $K$ multiples of $c$. Dividing by $c$ gives $K$ consecutive terms of a progression with difference $Q$, all coprime to $Q$.

For a positive prime-power layer $p^t$, if $p^t\mid c$ all selected hosts count. Otherwise compare the input indices and the host quotients at $p^{t-v_p(c)}$. For $p\mid Q$ both counts vanish. For $p\nmid Q$ the count in any $K$ terms of difference $Q$ is either the floor or the ceiling of $K/p^{t-v_p(c)}$. Missing indices can only lower the demand. Hence the layer deficit is at most one in this row, and zero if $p$ divides none of its indices. For each prime take one charge per such row and one per deleted occurrence at that prime. The [positive-layer repair lemma](PartialMatching.lean) gives (2). The estimate $J\le\pi(CK)=o(K)$ proves the asymptotic statement.

## Nested scales

Let $T\to\infty$, choose a power of two $U=2^s$ with $U\asymp\sqrt T$, and take the inputs
\[
             a=3\cdot 2^i k,\quad 0\le i<s,\quad k\ {\rm odd},
                       \quad 1\le k\le T/2^i .
\]
The rows of designated divisors after deleting $3$ are disjoint by their $2$-adic valuations. Let $K_i$ be the number of allowed odd $k$ in row $i$. All inputs are distinct, $n=\sum K_i=T+O(T/U+s)$, and $M=3T+O(1)$ if $T$ is an integer (row zero already reaches $3T-3$). With $Q=2$, $c=g=2^i$, $h=1$, condition (1) holds since $2^{i+1}K_i\le T+2^{i+1}\le M$ for large $T$. Each $J_i\le\pi(2K_i)=o(K_i)$ uniformly, so (2) gives $2n+o(n)$. The uncompressed [serial block lengths](ScaledQuotientLayers.md) for these designated rows sum to $\sum_i 2^i(2K_i-1)\asymp T\log T$, which exceeds $M$. This example compares the two constructions on the same rows. The residue argument also permits a different deleted prime power on every input, with distinct inputs and the same capacity condition on their common maximum.

The [finite construction](check_residue_rows.py) verifies the selected hosts at the specified residues, the prime-by-prime repairs, and the final integer divisibility.

The lower residue count and the comparison with an incomplete input progression are formalized in [QuotientRows.lean](QuotientRows.lean).
