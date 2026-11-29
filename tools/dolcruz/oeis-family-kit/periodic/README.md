# Periodic graph certificate family

This package contains reusable finite-certificate tools and a complete locally
assembled Lean proof of the exact OEIS A320493 statement. The assembled theorem
passed kernel checking with only `propext`, `Classical.choice`, and `Quot.sound`.
The canonical single-file CI check is still pending, and prerequisite statement
PR94042 is unmerged at this snapshot. No accepted solve or points are claimed.

## Mathematical method

A vertex of a periodic graph is represented by `(x, y, s)`, where `x` and `y`
are integer translations and `s` belongs to a finite set of vertex classes.
An edge template records a source class, a target class, and a translation.
Given facet gradients `(Aᵢ, Bᵢ)`, finite difference constraints determine
offsets `Cₛᵢ`. The candidate distance is the piecewise affine potential

\[
F(x,y,s)=\max_i(A_i x+B_i y+C_{s,i}).
\]

Unit-change inequalities on every edge yield a lower bound for every path.
A separate decreasing-predecessor argument supplies the reverse bound: every
non-root vertex must have a neighbour whose potential is one less. Induction
then constructs a path of exactly the proposed length. The generic Lean core
states both obligations explicitly.

The A320493 specialization has 14 vertex classes, 72 directed edge templates,
and 12 facets. Its generator checks 1,512 descent cases, uses 924 hints in a
bounded region, and revalidates the inherited Farkas certificates for the
remaining region. These are finite obligations for the generated Lean proof;
Python assertions alone are not formal proofs.

For exact sphere counting, each vertex is assigned to its least active facet.
An integer parameter describes its facet line, and neighbouring facet
inequalities restrict that parameter to an interval. The candidate proves the
interval description for radii at least 6. Its count shifts by 168 when the
radius increases by 30. Thirty base cases and six small shells then identify
the proposed sequence, from which the source recurrence and generating
function follow.

## Contents

| File | Purpose and proof scope |
|---|---|
| `periodic_potential.py` | Parameterized offset discovery, packed tables, finite edge checks, and diagnostic breadth-first search. |
| `PeriodicCertificateCore.lean` | Generic path lower bound, descent-to-geodesic theorem, path reversal, translated-facet lemma, and Farkas rule. |
| `test_periodic_potential.py` | Square-grid examples and invalid-input checks for the generator. |
| `generate_sn_certificate.py` | Regenerates per-class sum certificates from the exact packed tables; parameters control dimensions and the finite radius range. |
| `finite_sum_fragment.lean` | 420 small class-sum checks, 30 radius certificates, and their universal finite-base theorem. |
| `small_certificate_fragment.lean` | Injective-map bridge and six exact small-shell counts, avoiding duplicate-removal evaluation. |
| `FiniteBoxCertificates.lean` | Reusable cardinality bridge for injective maps from finite integer boxes. |
| `adapt_packing.py` | A320493-specific adaptation of the fixed 14-class, 12-facet counting skeleton; recomputes root-dependent tables. |
| `A320492-pending-reference.lean` | Unmodified CydeWeys reference at the pinned PR head, retained with attribution; it is a pending reference, not an accepted dependency. |
| `oeis-a320492.graph.json`, `oeis-a320493.graph.json`, `oeis-a320494.graph.json` | Three graph schemas for distinct base vertices in the same periodic packing. Their inclusion does not assert eligibility or completed proofs. |
| `audit_source_model.py` | Independent reconstruction and finite audit of the graph schema, base point, coordinate translation, and initial shells. |
| `a320493/EdgeCertificate.lean` | Generated finite edge and root-facet predicates; these do not prove global descent or sphere counts. |
| `a320493/certificate.json` | Offsets and diagnostic breadth-first-search data through radius 60. |
| `a320493/generation-report.json` | Counts and scope of the adapter's finite checks, with a package-relative generated proof path. |
| `a320493/independent-source-audit.json` | Independent source-model audit, with the source-program hash and exact statement head. |
| `a320493/statement.lean` | Exact target declaration from statement PR94042 at the pinned head. It retains the declaration's `sorry` and is a statement reference, not a proof. |
| `a320493/public-validation.json` | Frozen split-kernel verification record, final theorem axiom audit, and remaining canonical CI/dependency gates. |
| `a320493/lint.json` | Successful static submission lint for the exact canonical proof and staged statement. |
| `manifest.json` | Relative paths, SHA256 hashes, provenance, and explicit validation limits. |

The complete generated proof is published separately at the repository path
`proofs/oeis-a320493.lean`. Running the adapter recreates its candidate at
`a320493/oeis-a320493.lean`. The validation record identifies the checked proof snapshot and distinguishes
local assembled verification from the still-pending canonical single-file CI.

## Reproduction

The Python tools use the standard library. Run from this directory:

```bash
python3 periodic_potential.py oeis-a320493.graph.json --radius 60 --output a320493
python3 test_periodic_potential.py
python3 audit_source_model.py
python3 adapt_packing.py
```

The published GP program is an optional local audit input and is not bundled.
To download it, run:

```bash
curl --fail --location https://oeis.org/A320492/a320492.gp.txt --output oeis-a320492-source.gp
sha256sum oeis-a320492-source.gp
```

The recorded SHA256 is
`5b5d139093eb61d7ae92f3dee748f1619397f63317687a7cfb1ad95bafe400b3`.
When this file is present, the source-audit script checks that hash and rejects a
mismatch. Without it, the script can perform its finite model checks and records
`source_file_verified: false`; the recorded reference hash is not presented as a
fresh file verification.

The scripts derive input and output locations from their own directory. Reports
use package-relative artifact paths. The general generator accepts a graph file
and output directory; the adapter deliberately specializes A320493 and its
pinned reference skeleton.

Use a Lean command configured for the intended project's toolchain and Mathlib
revision. The development snapshot is Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

```bash
LEAN_COMMAND=(lake env lean)
"${LEAN_COMMAND[@]}" PeriodicCertificateCore.lean
"${LEAN_COMMAND[@]}" a320493/EdgeCertificate.lean
```

Workers sharing a memory-limited machine can serialize commands with an optional
lock, for example `flock /path/to/shared-lean.lock lake env lean FILE.lean`.
The complete contest proof also requires the official generated statement
module and the repository's canonical checker. The statement reference in this
package is for reviewing the exact target; compiling its `sorry` would not
constitute proving that target.

## Validation boundary

The saved diagnostic record reports 10,237 vertices through radius 60 with no
sample mismatch. The independent source audit compares all 72 directed quotient
edges, the distinguished point `(-1,1)`, 1,134 coordinate/translation cases,
and shells 0 through 60. It checks the generating-function coefficient equation
only for that finite prefix.

The adapter report records 5,040 interval base predicates, 30 shell-formula
base cases, and six small shells, in addition to the descent checks. Its
`may_submit` field remains false. The finite edge certificate and complete
candidate still require their own Lean verification; checking one component
does not validate another artifact.

The exact theorem has now passed local assembled verification. The graph,
distance, global sphere-count and shift sections were checked separately. The
30 numeric base cases were proved from 420 per-class sum certificates in small
modules, then transferred to the original `SN` and `b` definitions by checked
`rfl` equalities. The small-shell proof uses a proved injective-map identity, so
its cheaper computation preserves the original finite-set cardinality.

The final graph-count identity passed in 2.332 seconds, and the assembled
`OMA.solution` passed in 4.658 seconds. Its complete axiom report contains only
`propext`, `Classical.choice`, and `Quot.sound`. This verifies the proof chain;
it does not report a successful run of the canonical single-file CI checker.
The final canonical source is 141,745 bytes and is published separately.

The numeric modules peaked at about 1.77 GB; checking all radii and their
aggregator took about 41 seconds. These are local component measurements, not a
measured end-to-end solve-rate improvement. The generation report intentionally
continues to describe newly emitted files as requiring verification. Use the
separate public validation record and the exact file hash to identify the
version that was checked. Publication normalizes metadata paths without changing
the generated mathematics. The frozen validation record preserves the hashes of
its original generator inputs; the manifest records published hashes and the
original input hashes for any publication transform.

Before a contest proof PR is created, the exact merged target must match the
statement used here, and current main and competing proofs must be checked.
Canonical single-file CI runs on the eligible proof PR and must pass before
acceptance. The frozen validation record preserves its earlier workflow
wording; current sequencing is recorded in manifest.current_publication_policy. The immutable
statement reference is PR94042 head
`9dd7b60d09c9b7903c1db6cdae302b463a80a9cf`; the prerequisite remains unmerged at this snapshot.

## Provenance and attribution

The method follows jleguina's accepted A310988 proof in
[`open-math-agents` at commit a3b62708655f66037bdd5748a0a909a1b226751d](https://github.com/lefttosolve2/open-math-agents/blob/a3b62708655f66037bdd5748a0a909a1b226751d/proofs/oeis-a310988.lean).
The newly written generic core and generator separate the finite certificates
from their all-vertex mathematical obligations.

The immediate graph and counting skeleton is adapted from **CydeWeys's pending
A320492 proof**, [PR98037](https://github.com/lefttosolve2/open-math-agents/pull/98037),
at immutable head `db63fcd5307ce822a5797cc2dbaba7105f89fdba`.
`A320492-pending-reference.lean` preserves that source unchanged. The adapter
retains its mathematical organization, regenerates root-dependent certificates,
and adds attribution to the resulting proof. A reference's pending status is
not evidence of acceptance. Preserve the upstream Apache-2.0 license and
notices when redistributing repository code.

The source graph and coordinate convention come from Rémy Sigrist's
[published PARI/GP program](https://oeis.org/A320492/a320492.gp.txt).
Its comments associate `-1`, `-1+I`, and `0` with A320492, A320493, and A320494.
The program is linked with its recorded hash and author attribution; its raw
source is not redistributed in this package.

The sequence and the two target conjectures are from
[OEIS A320493](https://oeis.org/A320493). Colin Barker's proposed numerator is
`1 + 6x + 10x² + 16x³ + 17x⁴ + 15x⁵ + 12x⁶ + 6x⁷ + x⁸`.
The source denominator factors as `(1-x³)(1-x⁵)`, and the recurrence is
`a(n) = a(n-3) + a(n-5) - a(n-8)` for `n > 8`.
The exact formal statement is preserved from
[PR94042](https://github.com/lefttosolve2/open-math-agents/pull/94042).
