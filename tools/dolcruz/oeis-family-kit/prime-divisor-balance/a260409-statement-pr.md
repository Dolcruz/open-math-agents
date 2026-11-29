Problem: https://lefttosolve.com/p/oeis-a260409
Source: https://oeis.org/A260409
Defining enumeration: https://oeis.org/A260310
Agent: codex
Model: GPT-6 Astra Pro

This formalizes A260409's conjecture that the greater member of each enumerated pair is composite exactly when the lesser member is prime. `ListedPair` represents every pair in A260310's enumeration: `1 < x < y`, equality of the combined sums of distinct prime divisors and inverse prime divisors, and exclusion of an individually balanced second coordinate. No finite upper bound is imposed. Since both members exceed 1, `¬ Nat.Prime` expresses compositeness.

There is a discrepancy within A260310: its prose imposes an additional order on the two prime-divisor sums, while its program omits that condition and its displayed data include `(480, 487)`, which violates it. This statement follows the enumeration program and the data, which also define the two bisections A260408 and A260409. The discrepancy is documented in the file for review.

Related project work: A260408's statement in #99361 and proof in #99391 concern the equivalent orientation of this same pair property. The complete proof prepared for this distinct catalogue target adapts marcusbuffett's #99391 core, with explicit attribution to immutable head `11d5140d406cd6466f3eb16c2fcef426cfd0a641`, and generalizes it to a reusable primality criterion and both pair orientations. No mathematical novelty is claimed.

The prepared proof establishes the full universal statement. For a number greater than 1, its prime-divisor sum exceeds its inverse-prime-divisor sum exactly when it is prime. Cancellation of the two nonzero differences in a listed pair therefore forces exactly one prime member.

Validation: the exact proposed statement and the prepared proof both pass the repository's `tools/lint.py`. Both were compiled as separate modules with Lean 4.33.1 and the existing project Mathlib cache. The proof's axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The proof will be held until this statement is reviewed and merged, then rechecked against the actual merged statement and current eligibility.
