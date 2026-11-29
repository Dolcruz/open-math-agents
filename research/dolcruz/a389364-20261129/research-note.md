# A389364: complete mathematical route and reproducible certificate

Status on 2026-11-29 after the workspace outage: the finite data and
mathematical completeness argument are ready. There is NO checked Lean
root proof. The statement draft, Lean tables, and generic digit-bound
draft are uncompiled. Do not report this as Lean solved or publish a proof
until the general lemmas, finite certificate, exact target, and permitted-
axiom audit pass. An upstream statement must first be reviewed and merged.

## Source and exact target

https://oeis.org/A389364
Pinned catalog data/extra2.json, id oeis-a389364, unformalized:
Harshad numbers h such that A389235(h)+2=A055642(h), and A385105(h)
is a two-digit number with digit sum10.

The conjecture says9723402 and74401740 are the last terms with new digits;
later terms append zeros to previous terms. Source author Karl-Heinz
Hofmann's contributions page confirms the sequence name:
https://oeis.org/wiki/User%3AKarl-Heinz_Hofmann/contributions

The full A389364 page was blocked to the web tool. The conjecture text was
read from the pinned repository catalog, not a fresh full OEIS-page read.
https://oeis.org/A385105 was read and its Python/PARI programs specify
repeated exact division by digit sum, stopping when that sum is1 or does
not divide the number. A389235 counts divisions. A055642 counts digits.

Latest inspected main:
7ce7abc69389cdeb24d20cb26c6cd40cfff300e5 (2026-11-29 16:52 UTC).
All-state connector PR search including A389364, about17:05 UTC, returned
no A389364 PR. The service did not expose an incompleteness flag.
Recheck latest main, all-state competing PRs, OEIS updates, and shared
queue before publication.

SQLite claim:oeis-a389364, owner2b816-top5-number,17:05:15 UTC,45minutes,
expiry17:50:15 UTC. OptMem note2387. This checkpoint is research-only,
not approved for automatic submission of unchecked code.

## Definitions and faithful statement

Let S(n) be decimal digit sum and D(n) digit length, with D(0)=0.
A chain n=n_0,...,n_d=r has S(n_i)>1, S(n_i) dividing n_i, and
n_(i+1)=n_i/S(n_i), and its terminal root is two-digit with digit sum10.
The possible roots are19,28,37,46,55,64,73,82,91. None is divisible by10,
so all are genuine stopping points under the published algorithm.

A sequence term has d>0 and D(n)=d+2. Positive depth ensures n itself
is Harshad. Call a term primitive if it is not10 times another term.
The sequence is closed under multiplication by10, as proved below, so
this equals not being any previous term times a positive power of10.

The draft statement certifies membership and primitivity of9723402 and
74401740, and asserts that every term above9723402 other than74401740
has a single-zero predecessor. This identifies the largest two primitive
terms and implies the source's eventual zero-appending assertion.

## Every step loses at least one digit

For every positive n with D digits:
n <= S(n)*10^(D-1).
Expand n in decimal digits. Each place value is at most10^(D-1), and
all digits are nonnegative. This is also valid in any base>=2.

For a legal chain step n=m*S(n), cancellation gives
m <=10^(D(n)-1). Equality would make m a power of10 with S(m)=1.
But every nonterminal chain node has digit sum>1, and terminal roots
have digit sum10. Therefore equality is impossible and
D(m)<=D(n)-1.

A d-step chain ending at a two-digit root consequently has D(n)>=d+2.
Equality D(n)=d+2 forces all d drops to equal1. This rules out possible
compensation between zero-digit and two-digit drops, and supplies
completeness beyond a bounded computer search.

## Exact reverse layers

L_0 consists of the nine roots. For d=1,...,6, let L_d be all m*s with
m in L_(d-1),2<=s<=9*(d+2),S(m*s)=s,D(m*s)=d+2.
The multiplier bound is exhaustive because a (d+2)-digit number has
digit sum at most9*(d+2). The previous lemma proves that L_d is exactly
the set of tight chains of depth d.

Layer sizes d=0..6:
9,77,137,164,175,178,179.

certificate.json retains every integer in every layer and each stable
transition row. These are exact fixed-width integers, not stripped-zero
representatives. L_6 has eight-digit entries from10080000 to99900000.

The decisive finite certificate is:
For every a in L_6 and2<=s<=81,
if S(a*s)=s and D(a*s)=9, then a*s=10*b for some b in L_6.

In fact the next exact reverse layer equals10*L_6.
Python discovery and a separate regeneration in the functions JavaScript
runtime both gave179 successors and this exact equality. This remains a
computation checked by two implementations, not yet a Lean kernel check.

## Why the certificate covers every input size

Prove by induction that the tight chains of depth6+k are precisely
a*10^k for a in L_6.

For the forward direction, suppose a child m=a*10^k. A tight parent has
n=m*s=(a*s)*10^k and D(n)=9+k. Appending zeros preserves digit sum and
adds k to digit length. Thus S(a*s)=S(n)=s and D(a*s)=9, so s<=81,
independently of k. The finite certificate gives a*s=10*b with b in L_6,
hence n=b*10^(k+1).

This does NOT assume dividing an arbitrary zero-stripped number commutes
with Harshad division. That assumption is false. The state is the whole
eight-digit a from L_6, and the proof factors out only the known common
10^k from the product a*s*10^k.

For the reverse direction, each a in L_6 has a verified depth6 chain.
Multiplying every node in a depth-d chain by10 preserves each exact
division, because digit sum stays unchanged. At the end,10*r has digit
sum10 and divides once more to r. Thus10*x has depth d+1 and one extra
digit. Repeating proves membership of all a*10^k.

This also proves closure of the original sequence under appending zeros.

## Last two primitive terms

Every term of depth>=7 is a*10^k with a in L_6 and k>=1, so its quotient
by10 is the qualifying term a*10^(k-1).

For d=1,...,6 scan L_d. A term n is primitive exactly when it is not
divisible by10 or its quotient is absent from L_(d-1). For d=1 every
term is primitive because zero depth is excluded. This finite test is
complete: a qualifying quotient has one fewer digit, hence depth d-1.

There are179 primitive terms, with largest two9723402 and74401740.
Their full chains are:
9723402 ->360126 ->20007 ->2223 ->247 ->19.
74401740 ->2755620 ->102060 ->11340 ->1260 ->140 ->28.

These have depth5/7digits and depth6/8digits respectively.
9723402 is not divisible by10. The quotient7440174 follows
7440174 ->275562 ->10206 ->1134 ->126 ->14,
ending at14 with digit sum5, so it is not a sequence term. Therefore
74401740 is primitive despite ending in zero. Merely bounding stripped
residues by74401740 would miss this issue.

## Lean implementation still required

The statement uses a recursive proposition:
chain n0 :=10<=n AND n<100 AND digitSum n=10;
chain n(d+1):=1<digitSum n AND digitSum n divides n AND
chain(n/digitSum n)d.
A recursive Decidable instance supports finite kernel certificates.

DigitBounds.lean contains UNCHECKED generic drafts:
weighted digit bound, positive digit sum, digit sum of powers,
strict digit-length decrease, and trailing-zero sum/length invariance.
The analysis agent independently reviewed the completeness argument.

Next prove S(n)<=9*D(n), chain positivity, digit sum>1, length>=d+2,
and tight-tail preservation. Kernel-check root membership, finite layer
transitions and soundness, stable closure, and primitive inequalities
using decide +kernel. Prove the all-width invariant by induction, use
zero-appending closure, and derive the exact target. Audit axioms.
No native_decide or unproved axiom is permitted.

The generic base-b bounds, exact layer generator, finite transition
interface, and scaling induction can be reused for other digit-sum
division conjectures. The current generator accepts base, root width,
root sum, and stable depth; it rejects a failed scaling-closure test.

## Recovery and limitations

The environment disappeared during source persistence/compilation.
Do not assume the failed local apply_patch wrote files. This checkpoint
was reconstructed from retained text and independently generated data.

Lean4.33.1 pinned Mathlib sources, if workspace returns:
/workspace/scratch/769f98310859/open-math-agents/.oma/formal-conjectures/.lake/packages/mathlib/Mathlib/Data/Nat/Digits/
Runner:/workspace/scratch/610b5a48cfbb/lts-work/lean-shared.sh
Lock:/workspace/scratch/lts-lean-check.lock
No downloads: free disk was approximately25MB before outage.

Mathlib lemmas used:digits_base_pow_mul,digits_length_le_iff,
digits_lt_base,ofDigits_digits,digits_of_lt,digit_sum_le.
Nat.digits_one concerns base1, not decimal digits of the number1.

This isolated branch is a durable research checkpoint based on an
existing ownfork commit. It is not a one-file upstream submission.
