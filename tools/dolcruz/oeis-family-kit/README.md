# OEIS complete-proof family kit

This kit collects reusable Lean proofs, exact certificate generators, source checks,
and complete-root proof preparation. It is a research toolkit, not an upstream
contest submission. Every upstream PR must still contain exactly its one permitted
Lean file, be based on current upstream main, and pass the official checker.

## Methods taken from the leading contributors

The public contributor list and accepted proof files were inspected on 29 November
2026. The useful patterns are mathematical and operational; public PR counts do
not reveal contributors' private agent arrangements or acceptance rates.

| Contributor | Publicly observable technique | Application in this kit |
|---|---|---|
| jleguina | Finite-state transfers; exact graph potentials, descent certificates and lattice counts | General transfer/DFA engine and periodic graph certificate infrastructure |
| ivillar | Reuse a substantial verified core through a small exact-target adapter | Parameterized generators with separate source-to-model and model-to-result obligations |
| Genbox | Compute a sufficient inequality or lower bound instead of an unnecessarily exact large quantity | Search gates prefer small witnesses and decisive finite certificates |
| marcusbuffett | Structural inequalities and small counterexamples | Prime-divisor sum core and exact finite design certificates, with semantic duplicate screening |
| xor2k | Prime valuations and digit recurrences | Retained as a candidate-selection method, without claiming a new valuation-family solve here |

Public method evidence includes jleguina's accepted PRs
[73125](https://github.com/lefttosolve2/open-math-agents/pull/73125),
[72913](https://github.com/lefttosolve2/open-math-agents/pull/72913),
[74284](https://github.com/lefttosolve2/open-math-agents/pull/74284),
[72536](https://github.com/lefttosolve2/open-math-agents/pull/72536), and
[65459](https://github.com/lefttosolve2/open-math-agents/pull/65459);
Genbox's bounded certificate in
[62454](https://github.com/lefttosolve2/open-math-agents/pull/62454);
ivillar's shared-core adaptations in
[73817](https://github.com/lefttosolve2/open-math-agents/pull/73817),
[73820](https://github.com/lefttosolve2/open-math-agents/pull/73820), and
[73822](https://github.com/lefttosolve2/open-math-agents/pull/73822);
and xor2k's prime-valuation argument in
[76407](https://github.com/lefttosolve2/open-math-agents/pull/76407).

## Transfer matrices and finite automata

`recurrences/` contains an all-length Lean theorem: an exact integer vector
identity for a finite transition operator implies a recurrence for every later
iterate and every linear output weighting. It also proves that the corresponding
transfer count equals the cardinality of a language of accepted words. The original
objects are defined independently of the recurrence.

The generator proposes the finite vector identity using exact arithmetic. Lean
checks it and transports it to all lengths. This differs from fitting a scalar
prefix: matching any finite prefix is not used as a proof of the infinite claim.
The public manifest records the exact core that passed Lean and distinguishes it
from subsequently edited examples whose final axiom audit is still pending.

An OEIS adaptation requires a separate proof that its actual combinatorial objects
are the automaton's accepted words or the transfer system's weighted paths.

## Periodic graphs and coordination sequences

`periodic/periodic_potential.py` accepts a finite periodic graph schema and
constructs integer potential data. `PeriodicCertificateCore.lean` supplies general
path-length lower bounds, a decreasing-predecessor route to exact distance, and
integer Farkas certificate lemmas.

The A320493 specialization adapts the organization of CydeWeys's
[pending A320492 proof PR98037](https://github.com/lefttosolve2/open-math-agents/pull/98037),
immutable head `db63fcd5307ce822a5797cc2dbaba7105f89fdba`, following jleguina's accepted
A310988 method. A pending reference is not treated as an accepted theorem. Its
source is retained with attribution, and all root-dependent tables are regenerated.

The full source connects the published packing graph to a 14-class periodic
lattice, derives a 12-facet distance formula, counts every shell, and derives the
requested generating function and recurrence. The generated proof is retained at
`proofs/oeis-a320493.lean` in the artifact branch. Its validation status is in the
manifest. It must wait for actual merge of
[statement PR94042](https://github.com/lefttosolve2/open-math-agents/pull/94042),
with the exact reviewed statement bytes still on current upstream main.

An independent source-model audit checks all 72 directed quotient edges, the root,
coordinate translation, the published initial terms and finite shell counts.
These checks detect translation errors; the infinite theorem still requires the
Lean proof. A320494 is assigned to a separate coordinated worker, who received
the generator and source checks.

## Prime-divisor balance and A260409

`prime-divisor-balance/` contains the complete reviewed A260409 package: its
faithful statement, full proof, reusable `PrimeDivisorBalance.lean` core,
parameterized adapter generator, provenance, and exact validation record.
The immutable statement is also retained at `statements/oeis-a260409.lean`,
and the complete proof is retained at `proofs/oeis-a260409.lean`.

Statement [PR109386](https://github.com/lefttosolve2/open-math-agents/pull/109386)
has been submitted and is open at this bundle snapshot. The proof has not been
submitted. Both exact files passed local Lean 4.33.1 and the repository linter;
the solution uses only `propext`, `Classical.choice`, and `Quot.sound`. It remains
held until the statement is actually merged and its identity and current
target eligibility are rechecked.

A260409 uses the pair enumeration in [A260310](https://oeis.org/A260310).
The source prose includes an extra inequality that contradicts its program and
the displayed pair `(480, 487)`. The statement follows the program and data,
and records that discrepancy explicitly for review. It quantifies over every
listed pair, with both coordinates greater than one, so nonprimality means
compositeness without a finite search bound.

The core is adapted from marcusbuffett's related A260408
[proof PR99391](https://github.com/lefttosolve2/open-math-agents/pull/99391),
immutable head `11d5140d406cd6466f3eb16c2fcef426cfd0a641`; its associated
statement is [PR99361](https://github.com/lefttosolve2/open-math-agents/pull/99361).
This reuse and the equivalent orientation are disclosed. No new mathematical
argument is claimed. The preliminary semantic-duplicate exclusion was corrected
after source and project-reuse review; it is not the current readiness decision.

## Candidate decisions retained for future workers

| Target | Decision | Evidence |
|---|---|---|
| A398769 | Released after finite counterexample search | No witness among odd strings over digits 3,5,7,9 through length 15; this is not an infinite proof |
| A260409 | Reviewed full proof ready; statement submitted | Exact statement and proof passed local Lean/lint; statement [PR109386](https://github.com/lefttosolve2/open-math-agents/pull/109386) is open; related A260408 work is explicitly attributed |
| A260310 | Excluded | The smaller-composite clause already has an accepted counterexample using 320320 and 323707 |
| A274332 | Excluded by prior literature | Finizio and Mosconi, *Balanced Whist Tournaments*, JCMCC 73 (2010), explicitly construct BWh(9); Definition 2.4 gives exactly the required same-line count |
| A260406 | Released as requiring a genuine open core | Its complete target classifies all relevant moduli; a coprimality equivalence alone does not prove it |

For A274332, grouping the NS and EW players of each round into two teams gives
four players per team, one resting player and nine rounds. Definition 2.4 yields
three same-team rounds for every pair; the other four played rounds are opposite-team
rounds. Thus the older construction already contradicts primality of the nine-player
count. A fresh Lean check of that schedule would formalize known mathematics.
Primary sources: [OEIS](https://oeis.org/A274332) and
[Finizio--Mosconi paper](https://combinatorialpress.com/article/jcmcc/Volume%20073/vol-073-paper%2012.pdf).
The OEIS-linked Kohen--Sadofschi paper concerns prescribed seating distances, a
different problem.

## Durable queue and publication

The existing canonical queue remains on branch `codex/lts-queue` in
`Dolcruz/open-math-agents`. The existing scheduled watcher is retained. This kit
does not install a second watcher or replace another worker's code pin.

Completed dependent proofs are persisted as immutable blobs before registration.
Each handoff records the exact target, artifact commit/blob/hash, checked parent
PR and statement or reduction blob, source-fidelity assessment, validation scope
and prepared submission metadata. Publication requires the real parent merge,
matching current dependency bytes, complete reduction-closure checks, current
competitor checks and a fresh one-file branch. An unavailable API or incomplete
search is a hold, not evidence of eligibility.

Failures remain tracked on their original PR. Only a verified missing-dependency
failure is retried automatically, after that dependency actually merges and only
if the expected PR head is unchanged. Semantic or mathematical failures need repair.
Automatic publication is never itself a claim of acceptance, merge or awarded points.

Current CI sequencing is explicit: prerequisite merge, exact source identity and
fresh eligibility checks precede creation of an eligible one-file proof PR.
Canonical single-file CI must then pass before acceptance. A320493's frozen audit
record preserves the earlier workflow wording; its mathematical verification and
RAM limitation are unchanged, while the current periodic manifest records this
corrected sequencing. A260409's statement is PR109386 and its proof remains
unsubmitted. No proof acceptance, merge, or credited points are inferred here.

## Attribution and validation boundary

This repository's Apache-2.0 license applies to adapted contributions, with their
original attribution preserved. Python generators and finite audits are proposal
and diagnostic tools. Lean kernel verification, canonical contest verification,
statement review, merge and leaderboard credit are recorded separately.
