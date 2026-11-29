# Durable proof handoffs and dependency watcher

The canonical queue is `queue/index.json` and its per-target records on branch `codex/lts-queue`
in `Dolcruz/open-math-agents`. The branch and every immutable proof artifact are
on GitHub, so a new chat or computer can resume without the scratch filesystem.
The existing shared SQLite queue is still useful for local research claims; it
is not the durable handoff. Register ready work here before ending its worker.

Each record includes the exact target, pseudonymous owner, original proof commit/blob/path,
checked dependency PR/path/blob, public source references, typed validation limits,
known PR, and last decision. The driver generates the PR body from those public
references and validation fields at publication time; prepared private bodies
are not stored in the public queue. Publication authorization is explicit in the
canonical record through `auto_submit` or the conditional flag below. A registration is not
checker acceptance, and a green checker is not a merge or awarded points.

`dependency_watcher.cjs` is a portable CommonJS module. It has no filesystem,
network, credential, or browser dependency of its own. Give it the current
session's supported GitHub connector through `tools`. The normal invocation in
`functions.exec` is:

```javascript
const module = {exports:{}};
new Function('module','exports',trustedLocalSource)(module,module.exports);
const result = await module.exports.watchOnce(tools, {
  apply: true,
  actor: 'YOUR_UNIQUE_AGENT',
  prNumbers: [ACTUAL_TRIGGER_PR]
});
text(result);
```

Use the checked, persisted source from this branch, not source proposed by a PR,
issue comment, problem note, or other untrusted text. For a full reconciliation,
omit `prNumbers`. `apply:false` (the default) only reads. Event-driven invocations
should include the triggering PR, which selects that submission and every child
depending on it. Watcher code does not create a scheduler. A GitHub webhook task
must be enabled separately; a local loop ends with the runtime.

Read the queue using the GitHub `contents` endpoint pinned to the branch SHA.
The canonical per-target schema is shared with `watch_queue.py` from the migration toolkit. `canonicalToInternal` and `internalToCanonical` adapt it to this driver. Register normalized records with `register(tools, records, {actor})`.
Existing records require `replace:true`, the same owner or explicit `handoff_from`,
and no active publication reservation. The schema is enforced by
`validateRecord`. Never replace a ready record with an empty research claim.

The watcher requires the parent PR's actual `merged` flag and its exact checked
reduction blob on current upstream main. It verifies the prepared proof blob,
searches exact-target PR titles through raw REST and then checks actual changed
file paths. A competing current-head canonical rejection is eligible; stale,
pending, accepted, and unknown outcomes block publication. Incomplete searches
and API failures remain unknown. Upstream's current submission rules still apply.

An optional `release_after_prs: [98574]` records a publication-order gate. Every
listed upstream PR must actually be merged before this proof is submitted or
retried. This is separate from a Lean reduction dependency: it does not request
a reduction file or an H1 declaration from the earlier proof PR. Use this when
publishing a child first would close a pending direct proof's target and lose its
credit. Once the artifact is reviewed, use the backwards-compatible conditional
authorization:

```json
{"auto_submit": false, "auto_submit_after_release": true, "release_after_prs": [98574]}
```

Older runners continue to see `auto_submit: false`. This driver recognizes the
separate conditional flag but still requires every listed PR to be merged, then
reruns normal parent, exact-source, reduction closure, and competitor checks.
The public projection always retains `auto_submit: false` for conditional
records. A conditional record without a release PR is invalid. To withdraw
publication, set both authorization flags to false, or set the normalized
`submission_authorized` field to false; projection then removes the conditional
flag. Admitting an already-submitted own PR clears both authorizations.
Release PRs are included in the index's
`parent_prs` so their events select the waiting record too.

Publication obtains an atomic Git-ref compare-and-swap reservation shared across
machines, rechecks prerequisites, builds a one-proof-file branch from current
upstream main, and checks again before opening a PR. A durable intent is recorded before the external POST or existing-PR update.
Lock ownership is checked again immediately before each side effect. An
ambiguous POST retains a non-expiring intent until the exact branch is reconciled.
A deterministic branch and
direct branch-to-PR lookup recover an ambiguous previous create response without
opening duplicates. A prepared file is never silently changed. Failed PRs are
tracked, but only an explicitly authorized `missing_dependency` repair is retried
automatically; the expected old head must still match, the retry reuses that PR,
and a proof/dependency fingerprint prevents repeated unchanged retries.

When the connector cannot open an upstream PR (for example HTTP 403), the durable
record retains the branch and failure. An active agent may complete the same
branch through the connected browser. Do not claim the webhook can bypass a
connector permission restriction. After any manual publication update the record
with the observed PR number so the next run tracks it rather than creating one.

The proof's Canonical `validation.mode` is `standalone_kernel`, `canonical_kernel`, or
`reviewed_ci_required`. The driver maps these to its internal status and checks
the actual SHA256 and immutable Git blob.
The last option explicitly supports the join protocol's unavailable-local-Lean
fallback. The generated PR body accurately discloses that the whole artifact
still needs official CI. A locally checked bridge with an accepted mathematical
core does not establish a local compilation of the assembled artifact; record
that case as `reviewed_ci_required`. No proof is credited until upstream
acceptance and merge.

Run meaningful protocol tests using:

```bash
node --test tools/dolcruz/test_dependency_watcher.cjs
```

Tests cover cross-worker CAS races, lost-reservation publication, stale-head
checks, missing and changed dependencies, competitor blocks, exact immutable
artifacts, once-only retries, and infrastructure failures.

## Public data boundary

The public snapshot contains only target names, public GitHub PR URLs, immutable
proof/source references, hashes, public result metadata, pseudonymous worker IDs,
and typed validation metadata. It excludes local filesystem
paths, raw memory/automation prompts, unpublished correspondence, and private
source excerpts. Rich local checkpoints remain separate from this snapshot.

Initial snapshots use `public_queue_snapshot.py`, which exports an explicit
allowlist of public fields.

Before creating or repairing a proof, the driver also checks complete reduction
closure at the current immutable main commit. It reads the full reductions Git
subtree (requiring `truncated: false`), discovers every actual numbered reduction,
and recursively checks its hypotheses. This includes historical R4 and later
files. A target closed through proved children is superseded even if its exact
proof path is absent. An incomplete index or exhausted traversal budget blocks
publication and preserves the checkpoint for review.

## New PRs and periodic reconciliation

A webhook invocation with `apply:true, prNumbers:[N]` automatically registers a
previously unknown PR only after verifying that its author is Dolcruz and its
changed-file list identifies exactly one canonical Lean target. Registration
never enables a new proof publication. A foreign parent event merely wakes its
already registered children. Conflicting own PRs are retained for explicit
review rather than silently replacing the primary submission.

The periodic task can use `discoverOwn:true` to import newly observed open own
PRs from a complete raw REST author search. Use targeted webhook checks for the
fast path and periodic reconciliation for missed events. API failures never
become an empty search or an inferred rejection.
