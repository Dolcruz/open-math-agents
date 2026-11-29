# Top-five technique application and candidate audit

29 November 2026. Root retrieved and verified the current all-time leaderboard at 16:28 UTC: marcusbuffett 80,909; jleguina 44,595; Genbox 43,849; ivillar 39,180; xor2k 28,154. The same five names appeared in the earlier 14:19 snapshot. The observed rows are retained in `contributors-latest.json`; the public source is https://lefttosolve.com/contributors. Dolcruz was shown at 296 points and 20 solves in that snapshot; these totals are not credit for the newly submitted proofs. These point totals do not establish acceptance rates or private compute.

Earlier shared source-linked audits already inspected the five contributors' accepted proof techniques. This report records the specific methods applied in the current session, with public proof sources below.

## Technique actually applied

ivillar's accepted-source specialization pattern, visible in [PR73822](https://github.com/lefttosolve2/open-math-agents/pull/73822), [PR73820](https://github.com/lefttosolve2/open-math-agents/pull/73820), and [PR74021](https://github.com/lefttosolve2/open-math-agents/pull/74021), motivated checking internal helper types in accepted ancestors against registered leaves. The useful test is the exact proposition and constants, not the theorem name or topic.

That produced `Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H2.R1.H1`. The ancestor [PR66908](https://github.com/lefttosolve2/open-math-agents/pull/66908) contains the required pointwise mixing error internally and then weakens it to endpoint bounds. The new file exposes the stronger internal estimate, translates recursive walk weights to actual matrix powers, converts Fin 2 colors to the target Bool parity condition, and proves connectedness from positive compatible-parity walk weights. Source attribution is retained. Parent [PR17209](https://github.com/lefttosolve2/open-math-agents/pull/17209) was merged on 28 November at 16:02:01 UTC.

This is a concrete reuse of a public proof method. It does not claim a new mathematical theorem or original ownership of the reused spectral/conductance argument.

## Candidate decisions

| Exact candidate | Decision and reason |
| --- | --- |
| `Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H2.R1.H1` | Submitted as [PR105682](https://github.com/lefttosolve2/open-math-agents/pull/105682), head `fa82e86d4d8c76150f3013a0b2e9fb09e71f19b3`. Positive proof, 72,261 bytes, exact registered target. The prior complete exact-family PR search found zero open PRs and the observed main tree had no exact proof or descendant reduction. Root refreshed eligibility before submission. Canonical CI is pending. |
| `Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H2.R1.H2` | Plausible future route through the finite random-walk bank construction in accepted PR66908. It requires a substantially larger adapter: its arbitrary mixing stride and degree/order hypotheses must supply the source's odd-stride sampling parameters. It is not yet a ready proof. |
| `Erdos787.erdos_787.variants.beker.R1.H1` | Rejected as a quick accepted-source reuse. The accepted Beker source has an exponential scale involving `k^d`, with `d > 68`, and a `k^300` density loss. The registered leaf asks for the stronger `exp(k)` scale and `k^181`. The apparent helper does not prove the target. |
| `Erdos787.erdos_787.variants.beker.R1.H2` | Rejected as a quick reuse. The source's cyclic density estimate assumes prime order; this leaf quantifies over all odd-order groups. The missing extension is substantive. |
| `mo-460794.R1.H2` | Rejected. The accepted root source is a 170-vertex counterexample, not a proof of the positive child. Using the root result as if it implied the child would be a polarity error. |

Only one new candidate reached proof-ready status. The audit does not inflate the lead count by describing the rejected shortcuts as viable.

## Verification and persistence

The current linter passes. A complete narrow-import elaboration checked the retained mathematical core and substantial adapter code, leaving only a Fin 2 parity lemma and a final `Matrix.of` simplification error. The two corrected steps then passed a small kernel check in 11.769 seconds without warnings. The final complete run was killed by shared memory pressure with signal 9 / exit 137, so no complete final local kernel pass is claimed. Canonical CI remains necessary.

The exact file is durable at [commit fa82e86d](https://github.com/Dolcruz/open-math-agents/commit/fa82e86d4d8c76150f3013a0b2e9fb09e71f19b3), branch `codex/4170fc-e642-mixing-h1-20261129`. Remote bytes match; comparison with its base reports exactly one added proof file. Root submitted [PR105682](https://github.com/lefttosolve2/open-math-agents/pull/105682) with that exact head and updated SQLite to `submitted`. At 16:16 UTC the current-head workflow lookup returned no runs, so canonical CI remains pending; neither acceptance nor point credit is claimed. Root also submitted the independent Inverse Galois proof as [PR105634](https://github.com/lefttosolve2/open-math-agents/pull/105634); its CI is likewise pending.

The local source builder `build_local_modules.py` is another throughput improvement. It traverses dependencies in the existing source tree, reuses cached modules, compiles only missing modules, and writes into an isolated symlink overlay. It makes no downloads and does not mutate shared caches. Root has already used it for algebraic dependencies. Run it under the shared Lean lock. The archived portable copy takes explicit paths: `python build_local_modules.py --shared-cache CACHE --packages PACKAGES --lean-home LEAN --cache ISOLATED_CACHE [--plan] Mathlib.Module ...`. Only machine-specific path configuration differs from the local script used in this session.

Public Erdos642 handoff metadata and the published PR body are preserved in `erdos642-handoff.json` and `erdos642-pr-body.md`. The immutable proof, validation limits, and PR references are also retained in `queue/inbox/4170fc-ready-20261129.json`. Compiler outcomes are summarized above.

## Bounded queue audit after submission

Three legacy own reduction PRs are occupied-path collisions, not valid future child dependencies. PR48717 has own blob `d9b8a90f52dc893391d78977548e9187565ad2e3`, whereas the same path on main contains `21d14a84283b8ec593ec36bfe94b347a299296aa`. PR48520 has `0b996f71d8aafd155b04be75522ae22b055f7f01` versus main `54d10123e2316a26b55cae9fd770e912243e8de1`. PR28125 has `64cfa1beb829739a2cf785d9c4d9739245067be6` versus main `04964ab787ad5cdf4a23314f14cdae52da2c6ac8`. All three are open, unmerged, and not mergeable. Their H1/H2 definitions differ substantively. Exact evidence is in `legacy-reduction-collisions.json`. Do not prepare children against those alternate definitions or rename their reductions without checking every occupied index.

All current SQLite rows marked `waiting_dependency` have proof artifacts. A stale SQLite claim for `arxiv-2606.27961.R1.H2` must not be reclaimed: the durable queue already tracks its submitted PR95325. The latest bounded pending-PR sample was dominated by E1052/E142/E396 reductions with existing companion child proofs. E642 H2 requires all-time mixing propagation, an odd stride, and the full sampling-parameter construction; it is not a cheap continuation.

The bounded audit produced a complete future child: `oeis-a036840.R1.H1`, dependent on [PR105395](https://github.com/lefttosolve2/open-math-agents/pull/105395). The entire proof with the actual T/sigma definitions and exact H1 passed Lean 4.33.1 in 8.194 seconds, with only propext, Classical.choice, and Quot.sound; current lint and independent review also pass. It proves that every seed 1 through 100 has equal states at times 10 and 22, then uses a generic even-period induction to cover every later index. The 147 distinct arithmetic transitions are kernel checked before rewriting the 101 finite seed cases. This avoids repeatedly recomputing nested totient/divisor-sum expressions and lowered the final run to 8.194 seconds. The harmless extra seed 0 simplifies the finite certificate. The 14,475-byte canonical proof is durable at [commit a3440604](https://github.com/Dolcruz/open-math-agents/commit/a344060405cb0c6391c24236eb0a7b0babab2308); exactly one added file and its bytes were verified. SQLite records `waiting_dependency`. Root confirmed the parent still open at 16:30 UTC. Hold until PR105395 actually merges with exact parent blob `43426b52cece5ef223e18f5b042ca7378b10a275`, then refresh child eligibility before publishing. No public child PR exists; canonical import verification remains for CI. Handoff and verification evidence are in `a036840/handoff.json` and `a036840/final2-metrics.json`.

### Exact-search lesson

A parent-prefix query returning zero does not establish that an exact child has no rival. Root's Pfister H3 preflight found canonically accepted rival PR94735 by searching the complete exact target, although the earlier quoted parent-prefix search returned zero. Use a complete exact-target search, current main proof/descendant checks, and current-head CI evidence before publication. The Pfister artifact was held and not duplicated.
