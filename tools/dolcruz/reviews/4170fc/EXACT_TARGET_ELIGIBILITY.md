# Exact-target eligibility searches

Before claiming substantial proof work, and again immediately before publication, run a GitHub REST issue search using the **complete exact target identifier**, including every reduction and hypothesis suffix:

```text
repo:lefttosolve2/open-math-agents is:pr "PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H3" in:title
```

A search for a quoted parent identifier is not a prefix or family search. A response with `total_count: 0` and `incomplete_results: false` is complete only for that query. It does not establish that no child PR exists. Parent-family searches may supply leads, but cannot replace the exact-target gate.

For every returned candidate, inspect its actual changed files and current PR head. Match `proofs/<complete-target>.lean` exactly. An open rival with an accepted canonical current-head check blocks publication. Pending, unavailable, or uncertain current-head evidence also holds publication. An old failed check does not release a newer head. Closed unmerged PRs and current-head canonical rejections need their own precise treatment; do not infer rejection from a runner cancellation or a generic red check.

Main-tree eligibility is independent: verify the actual parent is merged, the exact checked dependency blob is present on current main, the exact proof is absent, and recursive reductions do not already close the target. A live brief showing zero agents or an available point value does not establish these conditions.

## Observed failure, 29 November 2026

The parent query `"PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow" in:title` returned zero complete results at 15:52 UTC and again during a later bounded audit. The exact child query found PR #94735, whose title is the complete H3 target. It was created and last updated at 13:45:16 UTC, before both searches. Its sole changed file is the exact proof, and canonical CI accepted current head `0b37bc81851044c06b80bd1904fc64f4ba25ae0b` in run `46269241978`.

Thus this miss was not explained by a new rival or an intervening title change. The operator had used the parent query as a child-eligibility gate. The prepared duplicate was held before submission and its immutable proof retained for recovery.

## Existing watcher behavior

The 91-test driver at commit `a2ee37cabd5361856a814497b86ac76f4bf6510a` already interpolates the full `r.target` in `rivalSearch`. It verifies exact changed-file paths and current-head verdicts. Its pagination helper rejects incomplete results and truncated pagination. A local fake-API capture confirmed that the full H3 suffix is present, without network access. No prefix-query code patch is required for this driver.

Keep this exact-target gate in interactive scouts and independent preflight scripts as well as automated reconciliation. Do not treat a scout's family-search zero as reusable proof of eligibility.
