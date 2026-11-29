# Proof intake v2, 29 November 2026

This data-only archive extends the verified v1 intake at commit `21c097a12e4a95e13bfcd2321fdce1fb64af4d20`. Read `queue/inbox/4170fc-ready-20261129.json` only after verifying SHA256 `cd795b99332867310c795c2f5c23b977d45703b86b4949c4a901511a57b3979a`. It preserves the original three records without changing their metadata and adds one prepared child. Newer live states always take precedence during reconciliation.

| Target | State | Own PR | Release setting |
| --- | --- | --- | --- |
| InverseGalois complex rational functions R1.H2 | submitted, CI pending | 105634 | auto_submit false |
| Erdos642 upper_bound_n_log_pow_eight R1.H2.R1.H1 | submitted, CI pending | 105682 | auto_submit false |
| PfisterPythagorasNumber eq_two_pow R1.H3 | waiting_competitor | none | auto_submit false; rival94735 |
| oeis-a036840.R1.H1 | waiting_dependency | none | auto_submit false; auto_submit_after_release true; release_after_prs [105395] |

Potential points recorded for the first three are 8, 4, and 12 respectively; no point value is asserted for the unregistered child. The fresh contributors observation at 16:28:35 UTC is in `contributors-latest.json`: the current top five and Dolcruz's 296 points / 20 solves are observed site totals, not credit for these submissions.

## A036840 conditional release

The complete child proof is immutable at own-fork commit `a344060405cb0c6391c24236eb0a7b0babab2308`, branch `codex/4170fc-a036840-r1h1-20261129`, path `proofs/oeis-a036840.R1.H1.lean`, blob `e983d4c6f3329436b06aa38a3af037a72e4ce86d`, SHA256 `4e7abfbce8ce79708294caaa3d919fd0378e5972c28e4731a859c0fa213d612b`. No child PR has been opened. Parent [PR105395](https://github.com/lefttosolve2/open-math-agents/pull/105395) remained open in the 16:30 observation.

Automatic publication is authorized only when parent105395 actually merges, the current main reduction `reductions/oeis-a036840.R1.lean` retains blob `43426b52cece5ef223e18f5b042ca7378b10a275`, and `statements/oeis-a036840.lean` retains blob `a2953189fff30b6481d1fb0f85d0a90e74a141fb`. The statement's actual merged PR16740 is a second normal dependency, confirmed directly by REST as merged on 28 November at 15:05:34 UTC. The current reviewed driver supports non-reduction dependencies without incorrectly requiring them to declare H1.

Immediately before publication, refresh the exact full-target PR search, exact proof absence on a current immutable main commit, complete recursive reduction closure, both dependency blobs and actual merge states, and immutable own artifact bytes. Unknown or conflicting evidence holds release. An existing own PR must be reconciled, never duplicated. Preserve the exact branch for publication and perform the existing final reservation/CAS checks.

The complete actual T/sigma definitions, exact H1, and entire final proof body passed standalone Lean4.33.1 in 8.193657 seconds with only propext, Classical.choice, and Quot.sound. The canonical proof body is byte-identical to that checked body. Repository lint and independent review passed. This is accurately recorded as standalone_kernel with standard_axioms_only true; full canonical module imports remain for official CI. Numeric generation is not trusted: every one of the 147 transition equalities is proved by ordinary decide and checked by Lean, and a generic even-period induction proves all later times.

The `a036840/` directory retains the complete standalone source, exact generator inputs, generator, proof copy, lint, concise kernel output, public metrics projection, current independent review, source PR confirmation, and prepared publication body. Run `assemble_child.py` in that directory to reconstruct the checked files; the archive includes its required sibling inputs and output directory. The independent review's old hash is explicitly superseded by the final 14,475-byte proof.

## Existing submitted and held work

Inverse PR105634 and Erdos642 PR105682 retain exact heads and pending canonical CI metadata. No complete local final-file kernel pass is claimed for those two. Pfister remains unsubmitted because rival94735 at head0b37bc81851044c06b80bd1904fc64f4ba25ae0b passed current-head canonical checks in run46269241978/job141366166688. Preserve that artifact; if the rival merges, reconcile it as superseded. The existing preflight files, source attributions, and published PR bodies remain in this archive.

## Canonical admission

Idempotently admit missing records or enrich claim-only placeholders. Preserve newer submitted or terminal states, actual PR/head, differing artifacts, canonical results, action locks, reservations, release flags, and other intakes. Keep auto_submit false for all four records; only the A036840 record has auto_submit_after_release true. Do not overwrite the live queue with this snapshot. Importing the first three records authorizes no new publication.

The live authority remains Dolcruz/open-math-agents branch codex/lts-queue. Preserve the current reviewed watcher pin, source hash, schedule, and all other intake sections. The 97-test driver at ba3c36b989971a9a3feea149708dadb37c9131fc has SHA256 fd2c1b58a772af5bd5c802f2a46d122bb1d717fed094cb49f1e427f271ababaa and supports these dependency semantics; preserve a newer reviewed successor if already deployed. Inherited code and queue files in this archive are historical and must not be deployed. This branch changes neither live authority nor automation.
