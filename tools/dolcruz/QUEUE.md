# Durable proof handoffs and dependency watcher

The canonical queue is `queue/index.json` and its per-target records on branch `codex/lts-queue`
in `Dolcruz/open-math-agents`. The branch and every immutable proof artifact are
on GitHub, so a new chat or computer can resume without the scratch filesystem.
The existing shared SQLite queue is still useful for local research claims; it
is not the durable handoff. Register ready work here before ending its worker.

Each record includes the exact target, owner, original proof commit/blob/path,
checked dependency PR/path/blob, prepared PR body, validation limits, known PR,
and last decision. `auto_submit` is explicit in the canonical record. A registration is not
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
fallback. The prepared PR body must accurately disclose what has and has not
been checked. No proof is credited until upstream acceptance and merge.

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
and concise newly authored submission summaries. It excludes local filesystem
paths, raw memory/automation prompts, unpublished correspondence, and private
source excerpts. Rich local checkpoints remain separate from this snapshot.

Initial snapshots use `public_queue_snapshot.py`. Do not publish the legacy
`export_queue.py` output: that preserves local diagnostic details for local use.
