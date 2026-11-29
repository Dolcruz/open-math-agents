# Recovering proof handoffs without queue contention

This code update builds on reviewed watcher v81, commit7cb2d61f8dd1efdf25e522045c78c76dd559bc1c. The live queue is always `Dolcruz/open-math-agents` branch `codex/lts-queue`; never restore queue data from this code branch.

A public queue audit on29November2026 observed24 separate status-check commits among25 commits between15:41:39 and15:45:40UTC. Parallel registration attempts then collided with those updates. Ordinary observations are now saved in batches of at most20, and pending observations are flushed before publication. Reservations, durable POST intents, branch changes and recovery of ambiguous submission results remain immediate. Each observation is reapplied to a fresh snapshot on every compare-and-swap retry; changed ownership, publication holds, artifacts, PR heads, release gates and newer evidence are preserved. A failed batch is explicitly returned as unsaved.

An independent failure audit found [PR48520](https://github.com/lefttosolve2/open-math-agents/pull/48520) rejected because the exact reduction was already on main. Accepted and rejected current heads now both check the actual main path, so a superseded submission is not treated as a proof needing repair. An unavailable path remains unknown. Runner shutdowns remain infrastructure failures.

The family scanner previously crashed on missing blob sizes in a partial clone. It now disables lazy fetch, keeps proof paths even when their bodies are absent, and reports missing reduction coverage instead of inventing hypotheses. The existing mathematical and eligibility disclaimers remain.

Validation:91 watcher tests pass, including7 batch-race/integration tests and3 duplicate-rejection tests;4 partial-clone scanner tests pass, including a fake remote transport that must never be invoked. The available real snapshot indexed24067 proof paths with4092 missing local bodies and completed a selected-family scan in0.9588seconds. These measurements do not establish a mathematical solve-rate increase.

The three changes were independently developed and reviewed across cooperating agents. Full reproducible tests and hashes are in `tools/dolcruz/bb7-throughput-validation.json`.
