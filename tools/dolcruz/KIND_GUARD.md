# Preserve prepared proofs during PR discovery

A statement and its later proof share the same problem identifier. Discovery must retain the prepared proof's artifact, owner, authorization, dependencies, merge gates, and action reservation when a statement PR for that identifier is observed. Related PRs are recorded separately using a small public metadata projection. When a discovery-only statement is recorded first, a later actual proof becomes the primary tracked PR, including after the statement has merged. An active or prepared conflicting handoff remains fenced for deliberate reconciliation.

This version also preserves the direct-reduction dependency fix: only the exact direct reduction file must declare Hn. Every additional proof or statement dependency must still satisfy its merge and exact blob checks.

Validation: 107 passing tests (81 baseline, 7 batched observations, 3 duplicate rejections, 6 mixed dependencies, and 10 admission regressions). The prior version fails nine of the ten new admission regressions. The public serializer test rejects private bodies, paths, owner names, arbitrary URLs, invalid heads and states, and inherited kind names. Its private-looking values are fictional regression fixtures.

Run from tools/dolcruz:

```sh
node --test test_dependency_watcher.cjs test_observation_batch.cjs test_duplicate_rejection.cjs test_mixed_dependency_gate.cjs test_kind_preserving_admission.cjs
```

This code branch is a versioned toolkit. The live work queue remains the codex/lts-queue branch. Existing records corrupted before this guard need restoration from a verified immutable handoff; this change does not invent missing artifacts or claim to repair them automatically.
