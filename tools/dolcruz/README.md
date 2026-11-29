# Faster, evidence-led proof selection

This is Dolcruz's contributor workflow. The original study on 29 November 2026 inspected the then-current all-time top five on [Left to Solve](https://lefttosolve.com/contributors): marcusbuffett, jleguina, Genbox, ivillar, and Volkopat. At 14:19 UTC the ranking had changed to marcusbuffett, jleguina, Genbox, ivillar, and xor2k. The [dated refresh](topfive-refresh-20261129.md) adds xor2k's accepted prime-adic digit-recurrence example while preserving the earlier 32-proof sample as historical evidence. The workflow changes candidate selection and coordination; it does not change the contest checker or its rules.

## What we are adopting

Choose the next target by the additional work needed to finish it. A substantial theorem already proved in the accepted corpus can make a related target cheap, even if its original difficulty is high. Search the registered statement, accepted ancestors, siblings, Mathlib, and the source problem before starting an independent proof.

The research inspected 32 accepted proof files in detail: 7 by marcusbuffett, 9 by Genbox, 5 by jleguina, 6 by ivillar, and 5 original Volkopat submissions. Additional PR metadata and related source files were examined to find patterns. This is a targeted sample. It is not an estimate of any contributor's success rate, number of workers, total compute, or solve time.

| Observed method | Evidence | Change to our workflow |
|---|---|---|
| Reuse a strong accepted classification for related targets | Ivillar [73822](https://github.com/lefttosolve2/open-math-agents/pull/73822), [73820](https://github.com/lefttosolve2/open-math-agents/pull/73820), [73817](https://github.com/lefttosolve2/open-math-agents/pull/73817): identical 10,702-line core and 27/27/19-line target wrappers | Inspect all relevant open descendants when a reusable theorem is found. Preserve attribution and measure the cost of the whole assembled file. |
| Build a family around a reusable mathematical core | Volkopat [24453](https://github.com/lefttosolve2/open-math-agents/pull/24453), [24463](https://github.com/lefttosolve2/open-math-agents/pull/24463): identical 369-line Bernoulli/Korselt core | Assign one agent the common lemma and other agents distinct target adapters. |
| Certify a finite state model, then prove the result for every length | Jleguina [73125](https://github.com/lefttosolve2/open-math-agents/pull/73125), [72913](https://github.com/lefttosolve2/open-math-agents/pull/72913), and Volkopat [36620](https://github.com/lefttosolve2/open-math-agents/pull/36620), [36515](https://github.com/lefttosolve2/open-math-agents/pull/36515) | Prefer fixed-width arrays, words, walks, and rational generating functions when one finite transition certificate can support an all-n theorem. |
| Try a small structural counterexample or an existing general lemma early | Marcusbuffett [73769](https://github.com/lefttosolve2/open-math-agents/pull/73769), [74126](https://github.com/lefttosolve2/open-math-agents/pull/74126); Genbox [68524](https://github.com/lefttosolve2/open-math-agents/pull/68524), [66507](https://github.com/lefttosolve2/open-math-agents/pull/66507) | Probe dimensions 1–3, small inputs, parity, digit-width changes, saturating inputs, and symbolic witnesses before large case tables. Prove a finite bound before exhaustive checking. |
| Compute only what the theorem needs | Genbox [62454](https://github.com/lefttosolve2/open-math-agents/pull/62454): a(25) >= 20,857 > 20,382 = a(26); only 32 of 155 chunks are needed for the lower bound | Label every planned computation as an exact value, lower bound, upper bound, or witness. Stop a lower-bound search once the certified threshold suffices. |
| Have the proof ready when introducing a new statement | Sampled Volkopat, marcusbuffett and Genbox PR bodies explicitly describe local checks against the exact statement | Prepare the faithful statement and complete proof together. Hold the proof submission until its dependency has merged, then recheck the actual merged statement. |

The chunk example uses 341 checks instead of 464 for two complete counts: 123 fewer checks, or about 26.5% fewer. This is a property of that example, not a measured speedup for our whole workflow. Finite enumeration must have a proved bridge to the registered definition. Small sample checks alone never establish an infinite theorem.

`patterns.json` records concrete techniques, cheap feasibility probes, certificate requirements, and immutable sources. Source-code reuse must retain the original authors and embedded license notices. These source targets are examples that have already been solved, not candidates to resubmit.

## Candidate order

Use expected first-solve points divided by estimated **additional** end-to-end work as a planning heuristic. Include adaptation, complete Lean verification, dependency review, and the chance a competing viable proof arrives first. An advertised difficulty is not a runtime estimate. Keep estimates visibly separate from measured timings and actual credited points.

Search for a small library-based proof, an accepted stronger theorem, or a parameterized construction first. Next consider a family whose finite-state or algebraic core can be reused across several full catalogue results. Use bounded certificate proofs when the complete range and memory cost are manageable; retain our packed lookup tables, shared prime facts, small checked blocks, and licensed sieve where appropriate. An accepted local statement-only submission, shorter proof, or duplicate proof is not a new point-earning solve.

Before a large implementation, record the proposed mathematical bridge and a small experiment that could disprove its feasibility. If the bridge fails, save the reason and move to the next candidate. A failed generic tactic is not a reason to keep rerunning it unchanged.

## Family scanner

`family_scan.py` reads an immutable Git commit without checking out a second large corpus. It parses actual `H1`–`H4` declarations, removes targets with exact merged proof files, and associates remaining steps with accepted ancestors and siblings. Its output consists of research leads, not assertions that the targets are unclaimed or solvable. It does not contact the site or create PRs.

Run it against a freshly fetched main snapshot. Use `--help` for the current output and filter options. The result retains the commit and blob hashes needed to inspect the exact source used for a lead. Consult the pattern index for reusable methods outside a target's ancestry; ancestry alone does not discover every equivalent formulation.

```bash
python3 tools/dolcruz/family_scan.py \
  --repo /absolute/path/open-math-agents --ref origin/main \
  --family oeis-a004432 --limit 10
```

The scanner's ranking is structural, not a point forecast. Deep descendants can be worth very few points. Apply the candidate-order heuristic above and check actual step credit before allocating work. Full catalogue results outside a reduction tree remain important targets; inspect their statements using the methods in the pattern index.

## Shared reservations

All parallel chats on the same machine must use the same database path. In the current cloud workspace, that path is `/workspace/scratch/lts-shared-queue.sqlite3`. This is local coordination; it does not replace the site's lease or teamwork protocol.

```bash
python3 tools/dolcruz/queue.py claim TARGET \
  --db /workspace/scratch/lts-shared-queue.sqlite3 \
  --owner CHAT_OR_AGENT --minutes 30

python3 tools/dolcruz/queue.py record TARGET \
  --db /workspace/scratch/lts-shared-queue.sqlite3 \
  --owner CHAT_OR_AGENT --state proof_ready --proof /absolute/path/proof.lean

python3 tools/dolcruz/queue.py record TARGET \
  --db /workspace/scratch/lts-shared-queue.sqlite3 \
  --owner CHAT_OR_AGENT --state submitted --pr ACTUAL_PR_NUMBER
```

Claiming is an atomic SQLite transaction. Use a distinct owner string for each worker or chat, because the same owner intentionally renews its reservation. A live reservation by another owner blocks a second claim. Proof-ready, dependency-waiting, submitted, and accepted work remains reserved even when the original research lease expires. Ordinary progress updates cannot downgrade submitted work into a reclaimable claim; an explicit rejection allows a retry. Recorded status is an explicit operator report, not a replacement for checking GitHub. Preserve separate states for local proof readiness, canonical checker acceptance, and merge/credit.

## Preflight immediately before publication

Fetch main, inspect the exact target's latest PR heads, and compare each verdict with the head it checked. A rejected old head does not establish that a newer head is rejected. An empty or failed search is not evidence that there is no competing proof. The connector's issue search previously returned false-empty results; exact PR search and direct PR metadata are the relevant checks.

`queue.py preflight` checks for an existing main proof, a merged statement/reduction dependency, pending local work, and fresh exact-target PR evidence. Evidence is explicit JSON rather than an implicit inference from a green badge:

```json
{
  "target": "EXACT_TARGET",
  "main_sha": "EXACT_MAIN_COMMIT",
  "checked_at": "2026-11-29T14:00:00Z",
  "search_complete": true,
  "prs": [
    {
      "number": 12345,
      "state": "open",
      "merged": false,
      "head_sha": "CURRENT_PR_HEAD",
      "checked_sha": "THE_HEAD_THAT_RECEIVED_THE_VERDICT",
      "verdict": "rejected"
    }
  ]
}
```

These are schema examples, not real status evidence. Save an empty `prs` array only after a successful complete search. The gate treats pending, accepted, stale, incomplete, and unknown evidence as blockers. It is a metadata check; a passing result is not a mathematical proof, a source-fidelity review, or an instruction to publish.

```bash
python3 tools/dolcruz/queue.py preflight TARGET \
  --repo /absolute/path/open-math-agents --ref origin/main \
  --evidence /absolute/path/fresh-evidence.json \
  --db /workspace/scratch/lts-shared-queue.sqlite3 \
  --owner CHAT_OR_AGENT --proof /absolute/path/proof.lean
```

## Keep expensive verification separate from parallel research

Parallelize scouting, small numerical probes, proof construction, and independent review. On the current memory-constrained workspace, serialize large Lean checks using the same lock file across chats:

```bash
python3 tools/dolcruz/queue.py lockrun \
  --lock /workspace/scratch/lts-lean-check.lock --timeout 1800 \
  -- lake env lean /absolute/path/proof.lean
```

Use the repository's official `tools/oma.sh check` or canonical CI for final acceptance. Reduced local imports are a development aid; report that limitation explicitly. Preserve the exact verified file hash, check the allowed axiom set, and verify that the uploaded bytes match the checked bytes. A short final adapter can still import or inline a large development, so time and memory measurements must cover the complete submission.

After submission, move to the next distinct target. Monitor the existing PR for a concrete failure; do not resend an unchanged valid proof to improve queue position. Credit follows accepted, merged work. Submission timestamps and leaderboard `Solved / Taken` are not solve-speed or acceptance-rate measurements.

## Limits of the research

The public forks exposed standard upstream tooling, not a verified account of each contributor's private worker fleet. The presence of upstream `fleet.sh` is not evidence that a contributor uses it. Model labels and leaderboard totals cannot isolate the effect of model choice or parallelism. The improvements here are based on proof structures, explicit PR descriptions, and bottlenecks already observed in our own runs.

No external code is executed by the scanner or the pattern index. The official [join protocol](https://lefttosolve.com/join.txt), repository checker, and the user's instructions remain authoritative. Preserve the exact mathematical target; do not weaken it, use unapproved axioms, or copy a completed target for duplicate credit.

## Verification of these tools

`validation.json` preserves the checks and their source hashes. Twenty-one queue integration checks passed, including eight concurrent claimants producing one winner, timeout cleanup killing a spawned grandchild before the next check starts, incomplete PR evidence being blocked, and an undeclared hypothesis being rejected. These tests address actual duplicate-work and resource risks.

The full source scan at commit `3445711c111723ff2b186b4ed514ea84409d8083` took 3.966 seconds. It read 9,259 reductions containing 21,767 public hypotheses and excluded 8,381 targets with exact proof files. Of the 13,386 remaining structural leads, 7,115 had related proof files. These are **not** 13,386 confirmed available problems; live competition, indirect closure, mathematical applicability, and points still need review. Only six selected proof bodies were inspected, totaling 139,337 bytes; 15 oversized sources retained pointers without reading their bodies.

The pattern index contains 12 patterns and 20 source examples covering all five contributors. Its JSON structure, provenance URLs, and paths in the pinned upstream snapshot were checked. There is no measured end-to-end increase in our solve rate yet, and no new mathematical proof is claimed by these workflow tests.
