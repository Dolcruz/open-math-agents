'use strict';
const assert = require('node:assert/strict');
const { test } = require('node:test');
const {
  admitOwnPr, canonicalToInternal, internalToCanonical, decide, GitQueue, sha256
} = require(process.env.WATCHER_UNDER_TEST || './dependency_watcher.cjs');

const target = 'mo-90024';
const proofHead = 'a'.repeat(40), proofBlob = 'b'.repeat(40), statementHead = 'c'.repeat(40);
const statementPr = 102589, proofPr = 104800;
const recordPath = `queue/records/${sha256(target)}.json`;

function stagedProof() {
  return canonicalToInternal({
    schema_version: 1, target, kind: 'proof', revision: 1,
    owner: 'sha256:' + sha256('prepared-proof-worker'), state: 'waiting_dependency',
    auto_submit: false, auto_submit_after_release: true, release_after_prs: [statementPr],
    artifact: { repository: 'Dolcruz/open-math-agents', commit: proofHead,
      git_blob_sha: proofBlob, sha256: 'd'.repeat(64), path: `proofs/${target}.lean` },
    validation: { mode: 'reviewed_ci_required', lint_passed: true,
      source_fidelity_passed: true, proof_sha256: 'd'.repeat(64) },
    dependencies: [{ parent_pr: statementPr, path: `statements/${target}.lean`,
      verified_blob_sha: statementHead }],
    submission: { pr: null, branch: 'codex/prepared-proof', head_sha: proofHead },
    attempts: [{ fingerprint: 'old-attempt' }],
    public_sources: ['https://github.com/lefttosolve2/open-math-agents/pull/102589']
  }, recordPath);
}

function publicPr(number, kind, { merged = false, head, branch } = {}) {
  const directory = { proof: 'proofs', statement: 'statements', reduction: 'reductions' }[kind];
  return {
    number, kind, file: `${directory}/${target}.lean`, user: { login: 'Dolcruz' },
    state: merged ? 'closed' : 'open', merged,
    head: { sha: head || (kind === 'proof' ? proofHead : statementHead),
      ref: branch || (kind === 'proof' ? 'codex/prepared-proof' : 'codex/statement') },
    html_url: `https://github.com/lefttosolve2/open-math-agents/pull/${number}`
  };
}

function fixture(r) {
  let data = { records: r ? { [target]: structuredClone(r) } : {} };
  const prs = new Map();
  const store = {
    async update(fn) {
      const next = fn(structuredClone(data));
      if (!next) return null;
      data = next;
      return { data: structuredClone(data) };
    }
  };
  const api = { async get(url) {
    const match = url.match(/\/pulls\/(\d+)(\/files)?(?:\?|$)/);
    assert.ok(match, 'Unexpected URL ' + url);
    const pr = prs.get(Number(match[1]));
    assert.ok(pr, 'Unexpected PR ' + match[1]);
    return match[2] ? [{ filename: pr.file }] : pr;
  } };
  return { api, store, prs, record: () => data.records[target] };
}

function withoutAssociations(r) {
  const copy = structuredClone(r);
  delete copy._raw.additional_own_prs;
  delete copy._raw.additional_own_pr_metadata;
  return copy;
}

test('statement admission preserves a prepared proof and conditional parent gate', async () => {
  for (const merged of [false, true]) {
    const before = stagedProof(), f = fixture(before);
    f.prs.set(statementPr, publicPr(statementPr, 'statement', { merged }));
    const result = await admitOwnPr(f.api, f.store, statementPr);
    assert.equal(result.action, 'associated_kind');
    assert.deepEqual(withoutAssociations(f.record()), before);
    assert.equal(f.record().existing_pr, undefined);
    assert.equal(f.record().state, 'waiting_dependency');
    assert.equal(decide(f.record(), { release_ready: false }).action, 'waiting_dependency');
    assert.deepEqual(f.record()._raw.additional_own_prs, [statementPr]);
    const metadata = f.record()._raw.additional_own_pr_metadata[0];
    assert.deepEqual(metadata, { pr: statementPr, kind: 'statement',
      path: `statements/${target}.lean`,
      url: `https://github.com/lefttosolve2/open-math-agents/pull/${statementPr}`,
      head: statementHead, state: merged ? 'closed' : 'open', merged });
    const durable = canonicalToInternal(internalToCanonical(f.record()), recordPath);
    assert.equal(durable.submission_authorized, true);
    assert.equal(durable.auto_submit_after_release, true);
    assert.deepEqual(durable.release_after_prs, [statementPr]);
    assert.equal(durable.proof.blob, proofBlob);
    assert.deepEqual(durable._raw.additional_own_pr_metadata, [metadata]);
  }
});

test('different-kind admission does not retire any active proof lock or intent', async () => {
  for (const stage of ['reserved', 'publishing', 'updating', 'ambiguous']) {
    const before = stagedProof();
    before.action_lock = { token: 'proof-owner-token', stage,
      intended_head: proofHead, expires_at: null };
    before.submission_intent = { branch: 'codex/prepared-proof', head: proofHead };
    before._raw.manual_publication_hold = { owner: before.owner, reason: 'active_agent_handoff' };
    const f = fixture(before);
    f.prs.set(statementPr, publicPr(statementPr, 'statement'));
    assert.equal((await admitOwnPr(f.api, f.store, statementPr)).action, 'associated_kind');
    assert.deepEqual(withoutAssociations(f.record()), before);
  }
});

test('statement-first discovery promotes the later proof, including after statement merge', async () => {
  for (const merged of [false, true]) {
    const f = fixture();
    f.prs.set(statementPr, publicPr(statementPr, 'statement', { merged }));
    f.prs.set(proofPr, publicPr(proofPr, 'proof'));
    assert.equal((await admitOwnPr(f.api, f.store, statementPr)).action, 'registered');
    assert.equal(f.record()._raw.kind, 'statement');
    const owner = f.record().owner;
    assert.equal((await admitOwnPr(f.api, f.store, proofPr)).action, 'registered');
    assert.equal(f.record()._raw.kind, 'proof');
    assert.equal(f.record().existing_pr, proofPr);
    assert.equal(f.record().expected_head, proofHead);
    assert.equal(f.record().state, 'submitted');
    assert.equal(f.record().owner, owner);
    assert.equal(f.record().submission_authorized, false);
    assert.deepEqual(f.record()._raw.additional_own_prs, [statementPr]);
    assert.equal(f.record()._raw.additional_own_pr_metadata[0].kind, 'statement');
    assert.equal(f.record()._raw.additional_own_pr_metadata[0].merged, merged);
    assert.equal(decide(f.record(), { existing: f.prs.get(proofPr), verdict: 'pending' }).action, 'pending');
  }
});

test('proof-first discovery remains primary when its statement is discovered later', async () => {
  const f = fixture();
  f.prs.set(proofPr, publicPr(proofPr, 'proof'));
  f.prs.set(statementPr, publicPr(statementPr, 'statement', { merged: true }));
  await admitOwnPr(f.api, f.store, proofPr);
  const before = structuredClone(f.record());
  assert.equal((await admitOwnPr(f.api, f.store, statementPr)).action, 'associated_kind');
  assert.deepEqual(withoutAssociations(f.record()), before);
  assert.equal(f.record().existing_pr, proofPr);
  assert.equal(f.record()._raw.additional_own_pr_metadata[0].merged, true);
});

test('same-kind proof remains discoverable after its statement was associated', async () => {
  const f = fixture(stagedProof());
  f.prs.set(statementPr, publicPr(statementPr, 'statement'));
  f.prs.set(proofPr, publicPr(proofPr, 'proof'));
  await admitOwnPr(f.api, f.store, statementPr);
  const artifact = structuredClone(f.record().proof), owner = f.record().owner;
  assert.equal((await admitOwnPr(f.api, f.store, proofPr)).action, 'registered');
  assert.equal(f.record().existing_pr, proofPr);
  assert.equal(f.record().submission_authorized, false);
  assert.equal(f.record().auto_submit_after_release, false);
  assert.equal(f.record().owner, owner);
  assert.deepEqual(f.record().proof, artifact);
  assert.deepEqual(f.record()._raw.additional_own_prs, [statementPr]);
});

test('different-kind prepared records and reservations block promotion without hiding the proof', async () => {
  for (const protect of ['artifact', 'lock', 'authorization', 'intent', 'manual_hold']) {
    const f = fixture();
    f.prs.set(statementPr, publicPr(statementPr, 'statement'));
    f.prs.set(proofPr, publicPr(proofPr, 'proof'));
    await admitOwnPr(f.api, f.store, statementPr);
    const r = f.record();
    if (protect === 'artifact') r.proof = { path: `statements/${target}.lean`, commit: statementHead };
    if (protect === 'lock') r.action_lock = { token: 'statement-owner', stage: 'publishing', intended_head: statementHead };
    if (protect === 'authorization') r.submission_authorized = true;
    if (protect === 'intent') r.submission_intent = { branch: 'codex/statement' };
    if (protect === 'manual_hold') r._raw.manual_publication_hold = { owner: r.owner };
    const before = structuredClone(r);
    assert.equal((await admitOwnPr(f.api, f.store, proofPr)).action, 'review_required');
    assert.deepEqual(f.record(), before);
    assert.ok(!(f.record()._raw.additional_own_prs || []).includes(proofPr));
    delete r.proof; delete r.action_lock; delete r.submission_intent;
    delete r._raw.manual_publication_hold; r.submission_authorized = false;
    assert.equal((await admitOwnPr(f.api, f.store, proofPr)).action, 'registered');
    assert.equal(f.record().existing_pr, proofPr);
  }
});

test('same-kind active intents still require matching head and branch before reconciliation', async () => {
  for (const matching of [true, false]) {
    const before = stagedProof();
    before.action_lock = { token: 'owner', stage: 'ambiguous', intended_head: proofHead };
    const f = fixture(before);
    f.prs.set(proofPr, publicPr(proofPr, 'proof', { head: matching ? proofHead : statementHead }));
    if (matching) {
      assert.equal((await admitOwnPr(f.api, f.store, proofPr)).action, 'registered');
      assert.equal(f.record().action_lock, undefined);
      assert.equal(f.record().existing_pr, proofPr);
    } else {
      await assert.rejects(admitOwnPr(f.api, f.store, proofPr), /publication intent/);
      assert.deepEqual(f.record(), before);
    }
  }
});

test('associated PR public metadata is whitelisted and duplicate observations are idempotent', async () => {
  const f = fixture(stagedProof());
  f.prs.set(statementPr, publicPr(statementPr, 'statement'));
  await admitOwnPr(f.api, f.store, statementPr);
  const first = structuredClone(f.record());
  await admitOwnPr(f.api, f.store, statementPr);
  assert.deepEqual(f.record(), first);
  const raw = f.record()._raw;
  raw.additional_own_prs.push(77, 78);
  raw.additional_own_pr_metadata.push({ pr: 77, kind: 'statement', head: '/workspace/private',
    body: 'SECRET', owner: 'private-owner', path: '/workspace/private',
    url: 'https://private.example/SECRET', state: 'SECRET', merged: 'SECRET' },
    { pr: 78, kind: 'toString', body: 'SECRET' });
  const projected = internalToCanonical(f.record());
  assert.equal(projected.additional_own_pr_metadata.length, 2);
  assert.deepEqual(projected.additional_own_pr_metadata[1], { pr: 77, kind: 'statement',
    path: `statements/${target}.lean`, url: 'https://github.com/lefttosolve2/open-math-agents/pull/77' });
  assert.doesNotMatch(JSON.stringify(projected), /SECRET|private-owner|\/workspace|private\.example/);
});

class MemoryGit {
  constructor() { this.head = '0'.repeat(40); this.n = 0; this.files = new Map([[this.head, { 'queue/index.json': { records: [] } }]]); this.pending = new Map(); }
  async ref() { return this.head; }
  async file(repo, path, ref) { const value = this.files.get(ref)[path]; return value ? { content: Buffer.from(JSON.stringify(value)).toString('base64') } : null; }
  async commit(repo, ref) { return { tree: { sha: ref } }; }
  async writeTree(repo, base, files) { const next = (++this.n).toString(16).padStart(40, '0'), copy = structuredClone(this.files.get(base)); for (const f of files) copy[f.path] = JSON.parse(f.content); this.pending.set(next, copy); return next; }
  async newCommit(repo, parent, tree) { this.files.set(tree, this.pending.get(tree)); return tree; }
  async move(repo, branch, next, expected) { assert.equal(this.head, expected); this.head = next; }
}

test('durable queue index selects the actual statement while preserving its staged proof', async () => {
  const git = new MemoryGit(), store = new GitQueue(git), before = stagedProof();
  await store.update(data => { data.records[target] = before; return data; });
  const f = fixture(); f.prs.set(statementPr, publicPr(statementPr, 'statement'));
  await admitOwnPr(f.api, store, statementPr);
  const index = git.files.get(git.head)['queue/index.json'];
  assert.equal(index.records[0].pr, null);
  assert.deepEqual(index.records[0].other_prs, [statementPr]);
  const snapshot = await store.load({ prNumbers: [statementPr] });
  const r = snapshot.data.records[target];
  assert.ok(r);
  assert.equal(r.proof.blob, proofBlob);
  assert.equal(r.submission_authorized, true);
  assert.equal(r._raw.additional_own_pr_metadata[0].path, `statements/${target}.lean`);
});

test('kind protection is re-evaluated against the fresh record on a CAS retry', async () => {
  const before = stagedProof(), fresh = { records: { [target]: structuredClone(before) } };
  const f = fixture(); f.prs.set(statementPr, publicPr(statementPr, 'statement'));
  const store = { async update(fn) {
    fn({ records: {} }); // First attempt discovered a statement before another worker registered the proof.
    const next = fn(fresh); // GitQueue reapplies its mutator after the CAS conflict.
    assert.equal(next, fresh); return { data: next };
  } };
  assert.equal((await admitOwnPr(f.api, store, statementPr)).action, 'associated_kind');
  assert.deepEqual(withoutAssociations(fresh.records[target]), before);
  assert.deepEqual(fresh.records[target]._raw.additional_own_prs, [statementPr]);
});
