# Proof throughput work — 29 November 2026

## Submitted work

Three positive proofs for Erdős 470 were submitted as [PR 105540](https://github.com/lefttosolve2/open-math-agents/pull/105540), [PR 105672](https://github.com/lefttosolve2/open-math-agents/pull/105672), and [PR 105669](https://github.com/lefttosolve2/open-math-agents/pull/105669).

Their common prefix is `Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H2.R1.H4.R1.H2.R1`; the respective children are H2, H3 and H4. Each submission contains exactly one new proof file. Their prerequisite [reduction PR 34757](https://github.com/lefttosolve2/open-math-agents/pull/34757) was already merged.

The exact file revisions and content hashes are recorded in `queue/inbox/d37-e470-20261129.json`. This is an intake for tracking existing PRs. It does not authorize duplicate submission. All three were open and awaiting canonical CI when this report was prepared; they are not credited points yet.

## One general proof, three applications

The accepted computational development handled primitive abundant numbers. The new bridge removes that assumption under the relevant prime-support restrictions.

For an odd abundant number alleged not to be pseudoperfect, choose its least abundant divisor. No proper divisor can be abundant, by minimality. No proper divisor can be perfect either: its divisor-sum representation would give pseudoperfectness of the original number by multiplication. Thus the chosen divisor is primitive abundant.

Oddness and the bound of five distinct prime factors descend to the divisor. Rational abundancy estimates force divisibility by 45. One of the final bounds is
`(4/3) * (5/4) * (17/16)^3 = 24565/12288 < 2`.
The accepted primitive-abundant theorem then applies; pseudoperfectness lifts to the original number, a contradiction.

The reused core comes from dasante78's [PR 18406](https://github.com/lefttosolve2/open-math-agents/pull/18406), with Stackcalw's parent adapter. Existing attribution remains in the proof files. The new bridge is stronger than each submitted q-window.

Lean's kernel checked the complete new minimal-divisor argument, rational-bound argument, lifting theorem, and exact H2 wrapper, with the accepted core supplied as a theorem parameter. Only `propext`, `Classical.choice`, and `Quot.sound` occur in those axiom reports. Canonical lint passes all three files, and an independent review checked imports, theorem targets, binder order, namespaces and preserved core code. Full integrated-file compilation is left to canonical CI because the local import cache is incomplete. The supplied bridge check and log document the precise scope of local verification.

## Techniques observed in the top five

The [contributors page](https://lefttosolve.com/contributors) was read at 15:44 UTC. Its top five were marcusbuffett, jleguina, Genbox, ivillar and xor2k. The useful observations concern concrete accepted proof structures, not guessed private workflows.

| Contributor | Inspected example | Technique |
| --- | --- | --- |
| marcusbuffett | [PR 78668](https://github.com/lefttosolve2/open-math-agents/pull/78668) | Start with an explicit source example and discharge polynomial and derivative conditions with existing simplification and arithmetic tactics. |
| jleguina | [PR 78371](https://github.com/lefttosolve2/open-math-agents/pull/78371) | Use a bounded witness image and a maximum fiber to turn existential geometric witnesses into a large common-base subset. |
| Genbox | [PR 34026](https://github.com/lefttosolve2/open-math-agents/pull/34026) | Identify a child proposition that is exactly an already imported helper, allowing a very small final application. |
| ivillar | [PR 74495](https://github.com/lefttosolve2/open-math-agents/pull/74495) | Prove a paired recurrence invariant once and use it for an entire all-index counterexample family. |
| xor2k | [PR 80799](https://github.com/lefttosolve2/open-math-agents/pull/80799) | Replace an infinite generating-product calculation by a finite product at the required coefficient cutoff, then identify its recurrence. |

The E470 batch applies the shared method: establish one reusable argument and adapt it to several exact eligible targets. Four further neighboring targets were mathematically covered, but their exact competing PRs 91154, 91863, 91746 and 92107 already had kernel-accepted verdicts. They were excluded before publication. The immutable rival report records their exact heads, verdict jobs and parent reductions.

## Scanner improvement

The family scanner previously treated a present root proof file as a reuse lead without first distinguishing positive conclusions from disproofs. Actual sources for A108569, A105720 and A060957 showed why this wastes time: an accepted disproof is not a positive proof of a child hypothesis.

The new scanner identifies canonical positive and negative conclusions before ranking and applying its result limit. It ignores comment and string decoys, follows namespace scopes, and keeps unread, oversized or ambiguous sources explicitly unclassified. Refuted ancestors are retained as manual sources, but demoted. Positive sources still require a mathematical bridge to the exact child; the scanner never grants submission eligibility.

The patch has 23 focused passing tests, including real-source declarations and temporary-Git integration cases for ranking, read budgets, deduplication and exact-proof exclusion. This branch preserves the tested patch, documentation and tests without overwriting another worker's active scanner or watcher.

## Failed-PR handling and persistent coordination

[PR 48520](https://github.com/lefttosolve2/open-math-agents/pull/48520) was rejected because its reduction filename was already on main after [rival PR 44898](https://github.com/lefttosolve2/open-math-agents/pull/44898) merged. All three direct reduction slots are now occupied. It must be tracked as superseded, not repeatedly retried as a mathematical failure. Its useful affine-pullback source remains accessible through its immutable original blob. The collision intake records the official verdict and slot evidence.

The existing shared queue on `Dolcruz/open-math-agents:codex/lts-queue` remains canonical. The new three-proof intake uses immutable artifacts, exact source heads and parent hashes. Reconciliation must preserve newer records and active reservations, use Git-ref compare-and-swap, and register only missing exact targets. Existing verified records must not be overwritten with an older intake.

Pending children remain subject to actual parent merge, exact prerequisite content, fresh target closure and competing-PR checks. Existing release gates protecting earlier own direct proofs must remain in force. The existing automation and sole canonical-queue reconciler are reused; this work does not create a competing watcher.

## Verified execution result

The three exact E470 records were admitted through the normal compare-and-swap writer in [queue commit 905eea6c](https://github.com/Dolcruz/open-math-agents/commit/905eea6c2d5e70ec796add6581f9b3f5da483776). A second agent fetched the index and all three immutable records and verified their PRs, heads, full proof hashes, dependency hashes, validation scope and disabled duplicate-publication flags. The index then contained 118 targets.

The existing hourly tracker was updated with both immutable intake pointers and read back exactly, preserving its code pin, previous intakes, publication-order gates and schedule. This is scheduled polling; no GitHub event subscription is claimed. The source-polarity scanner patch is tested and archived on this branch for integration, and the active shared scanner was not overwritten.

PR48520's state correction is now saved and independently read back from [queue commit 69ccb336](https://github.com/Dolcruz/open-math-agents/commit/69ccb3362a294823e2a8a905b65f3638644231db). Both its index entry and detailed record say `superseded`. An interrupted status write was checked before one bounded retry; no proof was republished or retried. The original source remains preserved through the immutable collision intake.

All three E470 PRs remained open with no canonical workflow run yet at the final check. Acceptance, merge and earned points are still unverified. The machine-readable `evidence/20261129-d37/final-status.json` records this distinction.
