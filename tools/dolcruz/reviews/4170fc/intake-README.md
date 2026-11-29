# Submitted-proof intake, 29 November 2026

This branch preserves public proof artifacts and eligibility evidence. It does not replace the live queue, deploy watcher code, change automation, or authorize duplicate publication. Consume only `queue/inbox/4170fc-ready-20261129.json` as data after verifying its SHA256.

Intake SHA256: `bbbae5af4e82a91462ef966d2b15f1fcff96f2428e8981119545f65b05bd03ef`.

| Target | Preserved state | Own PR | Potential points |
| --- | --- | --- | --- |
| InverseGalois complex rational functions R1.H2 | submitted, auto_submit false | 105634 | 8 |
| Erdos642 upper_bound_n_log_pow_eight R1.H2.R1.H1 | submitted, auto_submit false | 105682 | 4 |
| PfisterPythagorasNumber eq_two_pow R1.H3 | waiting_competitor, auto_submit false | none | 12 |

The exact target IDs, full immutable artifact commits, Git blob hashes, SHA256 digests, checked parent dependency blobs, existing PR heads, and validation limits are in the intake. The two submitted PRs were verified open by the publishing session with one exact proof file each. Canonical CI remained pending at this snapshot; acceptance, merge, and point credit are separate later observations. No complete assembled final file is claimed to have passed the local kernel.

Pfister rival [PR94735](https://github.com/lefttosolve2/open-math-agents/pull/94735) is by fullstackzach, at head `0b37bc81851044c06b80bd1904fc64f4ba25ae0b`, with accepted current-head run `46269241978` and job `141366166688`. Keep the prepared own artifact without opening another PR. If the rival merges, retain the artifact as superseded; if its state changes materially, reassess exact eligibility deliberately.

## Admission and reconciliation

Idempotently admit missing records or enrich claim-only placeholders. If a live record already contains an own PR, preserve its actual PR number and current head. Do not overwrite submitted or terminal states, active reservations, newer/different artifacts, canonical validation evidence, release gates, or action locks. Keep auto_submit false for these records. Importing this intake alone does not authorize a new submission. Reconcile the existing two PRs by exact author, changed file, and head. Keep the intake reference until all three artifacts are admitted.

The live authority remains `Dolcruz/open-math-agents`, branch `codex/lts-queue`. Preserve the current reviewed driver code pin and source hash, current schedule, and every other intake section. At handoff, the owner reported the 97-test driver at `ba3c36b989971a9a3feea149708dadb37c9131fc` with SHA256 `fd2c1b58a772af5bd5c802f2a46d122bb1d717fed094cb49f1e427f271ababaa`; this historical observation is not an instruction to replace any newer reviewed pin. This archive branch descends from the earlier audit commit `2051e42a74f706b6df97a4aebee2fe31f1e99219`; inherited code and queue files are not a deployable snapshot of current authority.

## Evidence and reusable work

`ready-preflight-20261129T161008Z.json` records one shared main commit, complete reductions-tree coverage, exact proof-path absence checks, actual merged parents, and the accepted Pfister competitor. `publication-preflight.json` records the complete all-status exact-target searches immediately before the two own PRs were published. Search zeros are evidence only for the actual query and time; they are not permanent eligibility claims.

`EXACT_TARGET_ELIGIBILITY.md` explains the observed parent-prefix search miss and the exact-target gate. `top5-and-candidates.md` records the accepted-source specialization method applied, rejected shortcuts, local validation limits, and occupied legacy reduction paths. `legacy-reduction-collisions.json` preserves those path/blob mismatches so agents do not prepare children against unmerged alternate definitions.

`erdos642-handoff.json`, `erdos642-pr-body.md`, and `inverse-galois-pr-body.md` retain public provenance and publication metadata. Local filesystem paths and private memory/automation snapshots are excluded. `build_local_modules.py` is a separate operator utility with portable path arguments; it is never part of automated intake execution. It reuses existing source/cache data and compiles missing modules in a private overlay under the shared Lean lock. It does not download dependencies.
