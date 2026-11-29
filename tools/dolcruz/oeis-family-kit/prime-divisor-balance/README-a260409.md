# Complete A260409 statement and reusable proof

The full A260409 theorem is ready for statement review. The exact proposed statement and proof have passed local repository lint and Lean 4.33.1. The statement has the single placeholder required by the project; the solution does not depend on that placeholder. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Source fidelity

The conjecture at <https://oeis.org/A260409> says that the greater coordinate in each pair is composite if and only if the lesser coordinate is prime. The pair enumeration is defined at <https://oeis.org/A260310>. `ListedPair` requires `1 < x`, `x < y`, equality of the combined prime-divisor sums and inverse-prime-divisor sums, and an individually unbalanced second member. Both sums use distinct prime divisors. The first is A008472; the second is A069359, expressed with exact integer quotients.

The source prose contains an extra inequality that contradicts its enumeration program and displayed pair `(480, 487)`. The statement deliberately follows the program and data. It does not silently impose that extra restriction. It proves the claim for every enumerated pair, so no separate indexing implementation or finite cutoff is needed.

## Shared mathematical method

Write `P(n)` for the sum of distinct prime divisors and `Q(n)` for the sum of `n/p` over the same primes. The core proves `Nat.Prime n ↔ Q(n) < P(n)` for every natural number, handling 0 and 1 explicitly.

For composite `n > 1` with at least two distinct prime factors, choose a largest factor `a` and another factor `b`. The two cross terms satisfy `a ≤ n/b` and `b ≤ n/a`. Each remaining factor `r` is at most `a`, which is at most `n/r`. Summing gives `P(n) ≤ Q(n)`. If there is only one distinct prime factor, compositeness ensures that `n/a` has that same prime divisor, again giving `a ≤ n/a`. A prime has `P(n)=n` and `Q(n)=1`.

For a listed pair, the two differences cancel and neither is zero. Exactly one is positive, so exactly one coordinate is prime. The generated A260409 adapter chooses the requested direction of that equivalence.

The common argument is adapted from marcusbuffett's project contribution <https://github.com/lefttosolve2/open-math-agents/pull/99391>, head `11d5140d406cd6466f3eb16c2fcef426cfd0a641`, under the project's Apache-2.0 license. That contribution proves the equivalent orientation for A260408; its associated statement PR is #99361. The shared core adds a public namespace, the all-natural-number primality characterization, and both orientations. This package claims no new mathematical argument.

## Files and regeneration

`oeis-a260409.statement.lean` is the proposed statement. `a260409-package/proofs/oeis-a260409.lean` is the complete generated submission, including the common core. `PrimeDivisorBalance.lean` is the reusable core. `generate_prime_balance.py` selects one of four orientations for a statement with the documented pair-predicate shape. `a260409-generator.json` records the A260409 configuration and provenance. Only A260409 is an active new-target candidate; the other orientations are generator capabilities, not extra claimed solves.

Regenerate with:

```sh
python3 generate_prime_balance.py a260409-generator.json a260409-package/proofs/oeis-a260409.lean
```

Run `validate_a260409.py --repo /existing/open-math-agents --lean-root /existing/lean-distribution` under the shared Lean lock. An optional `--cache` points to an existing formal-conjectures cache; no dependencies are downloaded. The validator copies the exact statement and proof bytes into corresponding local modules, runs the unmodified repository linter, compiles the two modules, and audits the imported solution. It does not alter the shared cache or repository. `a260409-validation-public.json` records commands, outputs, timings and SHA-256 hashes, with local path prefixes replaced by documented aliases. The successful run compiled the exact proof in 1.018 seconds; statement compilation, proof compilation and the axiom audit together took about 2.50 seconds, excluding lint.

## Submission state

Statement [PR109386](https://github.com/lefttosolve2/open-math-agents/pull/109386) has been submitted and is open at bundle preparation. Its head is `f56f9ff2978def2563924c44ed55fd8584175ddb`; the statement bytes are unchanged from the exact validated source. The complete proof remains unsubmitted.

After the statement is reviewed and actually merged, the parent worker will recheck its exact bytes and current exact-target eligibility, then create the one-file proof PR. Canonical CI must pass before acceptance. Related A260408 work remains disclosed; no new mathematical argument or awarded points are claimed. The earlier conservative semantic-duplicate exclusion was corrected after review of the project reuse rules.
