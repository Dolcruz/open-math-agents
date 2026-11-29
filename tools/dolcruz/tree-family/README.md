# Tree sequence certificate family

This package supports the complete OEIS A179831 candidate and reproduces the existing A179771 finite certificate. The source operation is implemented twice: numeric Word stacks and structural binary trees. A finite prefix is emitted as a kernel-checkable Lean equality. A separate symbolic four-step invariant proves the infinite tail.

Run:

    python tools/dolcruz/tree-family/generate_tree_certificate.py --target all --output generated-tree-certificates

Parameters include seed, row stride, row offset, bit offset, finite-prefix length, tree anchor, invariant shape and size constraints. The code uses only Python's standard library and performs no network operations.

For A179831, the faithful formula is testBit(rowStep^[4*n]56)(4*n+5), for n>=1. The prefix through164 contains119 zeros and ends in zero. At step660 the tree has the new T2 invariant with index165 and variable-subtree size sums323 and322. The symbolic step grows both sums by2 every four row operations, while a fixed bit of the surrounding tree forces all subsequent selected values to1.

## Provenance

The universal tree core and T1 baseline are borrowed with attribution from DanielZagaynov, public PR86804, head d7e44733b7b79bf8870dd5ebf72f10fe1b0f98fc, blob6b30e93314c5e339eb282a1b9a97b587796de289. That PR was open and unmerged when reviewed. The repository is Apache-2.0. The new T2 invariant and A179831 adaptation were developed in this session for Dolcruz.

## Verification status at recovery

Independent JavaScript replay compared724 seed42 rows and725 seed56 rows, reproduced all102 published entry bits for both A179771 and A179831, all21 published A179757 row values, and all102 A179830 column values. The Python generator is a direct port preserved after the workspace outage; its post-recovery invocation remains to be run.

Root completed the universal Lean core check with the three permitted axioms. The new T2 and full production Lean checks were interrupted by workspace unavailability, and are unconfirmed. The preserved prefix theorem is a check request, not a claim of successful compilation. See source-fidelity.json for exact scope and source indexing discrepancies.

No public proof PR is created by this package. Root handles the pending statement and any proof submission only after eligibility and verification.
