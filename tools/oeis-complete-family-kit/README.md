# Complete OEIS proof families

## Download the reproducible source kit

The complete 88-file source kit is in [oeis-complete-family-kit.zip](oeis-complete-family-kit.zip). Extract it and enter `oeis-complete-family-kit/` before running the commands below. The archive preserves every generated proof, Lean template, computational certificate, validation record, and source attribution. Its SHA256 is `ad0cb177ae14179eee7819133d18b1c549e945438757037c4f5612380b2def8c`; its size is 308651 bytes. [MANIFEST.json](MANIFEST.json) records the exact source-file hashes and the confirmed proof/queue commits. The README and manifest are also available here without extracting the archive.

```sh
unzip oeis-complete-family-kit.zip
cd oeis-complete-family-kit
```

This kit develops complete proofs, exact certificate generators, and a safe handoff into the existing persistent Left to Solve queue. The current application is **A320494**, the coordination sequence of a periodic triangle-packing graph based at its tetravalent vertex. Publication waits for the exact statement in [PR94070](https://github.com/lefttosolve2/open-math-agents/pull/94070) to merge and for fresh eligibility checks. A prepared file is not an accepted proof or credited points.

**Verified result:** the complete 93,179-byte A320494 proof passed a single-file Lean harness in 50.115 seconds, with an explicit canonical root-name type guard and only `propext`, `Classical.choice`, and `Quot.sound`. Its SHA256 is `40e1a1ac9fe1256800d8bc1cdbcd0fa1c8c1fb2bee517e6c7b9d5f9e0265d9a7`. The harness preserves all statement and proof declarations; it substitutes fourteen targeted imports for the unavailable full local Mathlib import chain. Official repository CI remains necessary for the unchanged submitted file. See `intake/A320494-single-file-final.json` and its log for the exact scope and measured resource use.

## Durable publication status

The complete proof is preserved in [commit c135178b](https://github.com/Dolcruz/open-math-agents/blob/c135178bda53e5c32b70fd552200b628c952de26/proofs/oeis-a320494.lean), reachable from `codex/oeis-a320494-prepared-20261129-1645`. Its remote bytes were fetched and checked against the SHA256 above.

The canonical shared queue registered the proof at [commit 1e63b95e](https://github.com/Dolcruz/open-math-agents/blob/1e63b95ecf85efd3df6858543c4f95ffef7d3c87/queue/records/2678522577f273cf168ff9ca8178ea1cf4313ecc0624de58424ad73264863281.json), with a confirmed readback. It is `waiting_dependency`, with `auto_submit:false`, `auto_submit_after_release:true`, and parent PR94070. The existing hourly watcher handles release; it must first verify the actual parent merge, the exact statement on upstream main, current eligibility, and competing submissions. The queue entry is already admitted; do not register a second copy. `intake/prepared-a320494.json` preserves its immutable intake payload.

The upstream statement SHA256 is `a15d45f3d5aa801f2ecc2fb8451e19990087b4f72a9025665efecb00f5718012`. The local harness source copy has one extra final newline, which changes the file hash but no declaration. `intake/A320494-statement-byte-audit.json` records this distinction; dependency checks use the exact upstream bytes.

## Reused methods and evidence

The [contributor board](https://lefttosolve.com/contributors), checked on 29 November 2026, placed marcusbuffett, jleguina, Genbox, ivillar, and xor2k in the first five positions. Public proof artifacts support the following methods; they do not reveal the contributors' private scheduling, compute budgets, or success rates.

| Contributor | Inspected public example | Method applied here |
| --- | --- | --- |
| jleguina | [A233107, PR24825](https://github.com/lefttosolve2/open-math-agents/pull/24825), [A312773, PR42929](https://github.com/lefttosolve2/open-math-agents/pull/42929), [A310988, PR38552](https://github.com/lefttosolve2/open-math-agents/pull/38552), [A313577, PR38756](https://github.com/lefttosolve2/open-math-agents/pull/38756) | Separate finite certificate discovery from kernel verification; establish an all-length or all-distance theorem before deriving the recurrence; pack exact integer tables efficiently. |
| marcusbuffett | [W(3,12), PR3574](https://github.com/lefttosolve2/open-math-agents/pull/3574), [mo-501760, PR58974](https://github.com/lefttosolve2/open-math-agents/pull/58974) | Reuse attributed proof checkers, then regenerate certificates for a distinct target. Check source comments and exact counterexamples before investing in a positive proof. |
| Genbox | [A309879, PR43883](https://github.com/lefttosolve2/open-math-agents/pull/43883), [Green40 helper, PR34026](https://github.com/lefttosolve2/open-math-agents/pull/34026) | Build reusable generating-function algebra; match existing theorem interfaces before constructing new machinery. |
| ivillar | [A121580, PR24305](https://github.com/lefttosolve2/open-math-agents/pull/24305), [A270085, PR56986](https://github.com/lefttosolve2/open-math-agents/pull/56986) | Generate exact recurrence-elimination identities, and verify the onset against the numerator degree. A320494 requires n>9, not n>8. |
| xor2k | [A361747, PR75316](https://github.com/lefttosolve2/open-math-agents/pull/75316), [A354409, PR75755](https://github.com/lefttosolve2/open-math-agents/pull/75755) | Prove a reusable structural invariant or block decomposition, then obtain all indices from it; keep counting bijections separate from algebraic consequences. |

The concrete periodic graph coordinates, gradient directions, and proof structure additionally adapt **CydeWeys' pending** [A320492 proof, PR98037](https://github.com/lefttosolve2/open-math-agents/pull/98037), source head `db63fcd5307ce822a5797cc2dbaba7105f89fdba`. Its pending status is preserved here. It is not counted as an accepted jleguina proof. Adapted code remains under Apache-2.0 with attribution.

## Reusable families

**Periodic graph coordination sequences.** Represent a graph as a finite quotient of a two-dimensional integer lattice. Generate affine potentials with exact shortest-path calculations on that quotient. Prove edge Lipschitz bounds and descent, so the potential equals graph distance. Partition a sphere by its first active facet, count integer intervals, and derive a quasipolynomial, recurrence, and rational generating function. Changing the root or periodic motif requires new certificates and an exact statement bridge. A root exception must be proved and handled explicitly.

**Finite-state row/word counting.** For a fixed finite alphabet and bounded memory, a transition identity can propagate a verified vector recurrence to every length. State compression and reachable-state closure are essential. Agreement of a finite scalar prefix alone is insufficient. The accepted A233107/A202456/A269778 examples supply this family architecture; the earlier shared `FiniteStateHelpers.lean` already implements its general induction interface.

**Quasipolynomial generating functions.** Given a residue table, start index, period, and increment, generate shift lemmas, the recurrence with its exact onset, and coefficient proofs for the rational generating function. `recurrences/generate_tiling_tails.py` implements this route and `verify_rational_identity.py` independently checks polynomial cross-products over exact integers. The combinatorial or geometric equality with the supplied closed form remains a separate proof obligation.

**Exact affine impossibility certificates.** `certificates/certificate_generator.py` searches for nonnegative rational multipliers, clears denominators, verifies cancellation over exact integers, and emits a Lean use of the general theorem in `ExactCertificate.lean`. The checker supports arbitrary finite dimension. Failure to find a certificate is not a feasibility result. The replay suite regenerates 100 bound/nonnegativity certificates from the accepted A310988 and A313577 potential tables.

## A320494 construction

The graph has 14 vertex classes and 72 directed quotient edges. The generated potential is the maximum of 12 integer affine forms. Positive-length quotient walks, excluding the empty walk, determine the offsets. The raw potential takes value one at the root, so the actual distance function sets only that vertex to zero.

The proof uses descent outside a finite region and checked witnesses inside it. For sphere counting, radius seven is the first uniform threshold certified by the reused facet multipliers. It verifies all 30 base counts from 7 through 36, proves a shift of 168 every 30 radii, and separately checks radii 0 through 6. The closed form has period 15 and increment 84 starting at radius two; radii zero and one are explicit exceptions.

The target generating-function numerator is `[1,4,11,14,18,16,13,6,3,-2]`, with denominator `(1-X^3)*(1-X^5)`. This equals the denominator factorization in the [official OEIS source](https://github.com/oeis/oeisdata/blob/main/seq/A320/A320494.seq). The recurrence is `a(n)=a(n-3)+a(n-5)-a(n-8)` for `n>9`.

All 18,151 vertices reached by breadth-first search through radius 80 agree with the candidate distance formula. This is a diagnostic, not an assumption of the Lean proof. Exact finite certificate checks and the full Lean argument are tracked separately in validation records.

The official OEIS text confirms the tetravalent B vertex, initial values, formula, and onset. Its linked drawing and PARI attachment were inaccessible in this environment. The proof preserves the pending statement's graph definitions exactly and depends on that statement's reviewed merge; the source review does not pretend that a drawing or unavailable program was independently inspected.

## Reproduction and publication

Run the exact-integer generators from their own directories or by path:

```bash
python certificates/periodic_distance_generator.py
python certificates/build_a320494_distance.py
python periodic/generate_shell.py
python recurrences/generate_tiling_tails.py
python recurrences/verify_rational_identity.py
python periodic/assemble_proof.py
```

The final submission is a single Lean file. Its first import is the exact statement module, and `OMA.solution` has the canonical target type. Local checking uses Lean 4.33.1 with the pinned Mathlib version and an explicit final axiom audit. The local environment needs narrow imports because its complete Mathlib cache is unavailable; any such scope limit is recorded rather than called canonical CI success. The submitted file retains canonical imports.

`intake/statement_proof_handoff.cjs` integrates with the existing shared queue; it does not create another watcher. It preserves exact parent and proof hashes, conditional release flags, ownership, and any publication intent. A statement written by another contributor remains a parent without being labelled our own PR. The adapter's 11 tests pass against the verified 107-test watcher snapshot. Future publication still requires the actual parent merge, exact statement blob on main, an open recursive target, and a complete rival search.

Exploratory failures are retained too. The corrected A379240 search found no counterexample among all integers through 50 million or among 4,573,071 smooth integers through 10^24. The reproducible programs and result record are in `intake/a379240`. These computations are not claimed as unbounded mathematical results.

No accepted result or earned points are inferred from local validation, an open PR, or a queued proof. See the exact artifact and queue records for the latest confirmed state.
