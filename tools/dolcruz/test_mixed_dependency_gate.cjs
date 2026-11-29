'use strict';
const assert = require('node:assert/strict');
const { test } = require('node:test');
const { evidence, decide, sha256 } = require(process.env.WATCHER_UNDER_TEST || './dependency_watcher.cjs');

function fixture(options = {}) {
  const main = 'a'.repeat(40), source = 'b'.repeat(40);
  const reductionBlob = 'c'.repeat(40), parentProofBlob = 'd'.repeat(40);
  const artifactCommit = 'e'.repeat(40), reductionsTree = 'f'.repeat(40);
  const target = 'example.R1.H1.R1.H1';
  const reductionPath = 'reductions/example.R1.H1.R1.lean';
  const parentProofPath = 'proofs/example.R1.H1.lean';
  const reduction = options.reduction || 'def H1 : Prop := True\ndef H2 : Prop := True\n';
  const parentProof = 'theorem OMA.solution : True := by trivial\n';
  const proof = 'theorem OMA.solution : True := by trivial\n';
  const r = {
    target, owner: 'gate-regression', submission_authorized: true,
    auto_submit_after_release: true, release_after_prs: [options.releasePr || 2],
    proof: { repo: 'Dolcruz/open-math-agents', commit: artifactCommit,
      blob: source, path: `proofs/${target}.lean`, sha256: sha256(proof) },
    validation: { status: 'local_pass', scope: 'standalone', proof_blob: source },
    dependencies: [
      { pr: 1, path: reductionPath, blob: reductionBlob, sha256: sha256(reduction) },
      { pr: 2, path: parentProofPath, blob: parentProofBlob,
        sha256: options.expectedProofHash || sha256(parentProof) }
    ]
  };
  const api = {
    async ref() { return main; },
    async commit() { return { tree: { sha: main } }; },
    async file(repo, path) {
      if (repo === 'Dolcruz/open-math-agents')
        return { sha: source, content: Buffer.from(proof).toString('base64') };
      if (path === `proofs/${target}.lean`) return null;
      if (path === reductionPath)
        return { sha: reductionBlob, content: Buffer.from(reduction).toString('base64') };
      if (path === parentProofPath) {
        if (options.proofMissing) return null;
        return { sha: options.proofBlob || parentProofBlob,
          content: Buffer.from(parentProof).toString('base64') };
      }
      throw new Error('Unexpected mock file ' + repo + ':' + path);
    },
    async get(url) {
      if (url.endsWith('/pulls/1') || url.endsWith('/pulls/3'))
        return { merged: true, merge_commit_sha: main };
      if (url.endsWith('/pulls/2'))
        return { merged: options.proofMerged !== false, state: 'closed', merge_commit_sha: main };
      if (url.endsWith('/git/trees/' + main))
        return { truncated: false, tree: [{ type: 'tree', path: 'reductions', sha: reductionsTree }] };
      if (url.endsWith('/git/trees/' + reductionsTree))
        return { truncated: false, tree: [] };
      if (url.includes('/search/issues'))
        return { items: [], total_count: 0, incomplete_results: false };
      throw new Error('Unexpected mock URL ' + url);
    }
  };
  return { r, api };
}

test('mixed proof and reduction dependencies permit an exact eligible child', async () => {
  const { r, api } = fixture();
  const e = await evidence(api, r);
  assert.equal(e.release_ready, true);
  assert.equal(e.parents_ready, true);
  assert.equal(e.dependencies.length, 2);
  assert.equal(e.closure.state, 'open');
  assert.equal(e.search_complete, true);
  assert.equal(decide(r, e).action, 'submit');
});

test('mixed dependency gate still requires the exact direct H1 declaration', async () => {
  const { r, api } = fixture({ reduction: 'def H2 : Prop := True\n' });
  const e = await evidence(api, r);
  assert.equal(e.parents_ready, false);
  assert.equal(decide(r, e).action, 'waiting_dependency');
});

test('mixed dependency gate blocks a changed parent proof blob', async () => {
  const { r, api } = fixture({ proofBlob: '0'.repeat(40) });
  const e = await evidence(api, r);
  assert.equal(e.parents_ready, false);
  assert.equal(decide(r, e).action, 'waiting_dependency');
});

test('mixed dependency gate checks proof merge independently of the release PR', async () => {
  const { r, api } = fixture({ proofMerged: false, releasePr: 3 });
  const e = await evidence(api, r);
  assert.equal(e.release_ready, true);
  assert.equal(e.parents_ready, false);
  assert.equal(decide(r, e).action, 'waiting_dependency');
});

test('mixed dependency gate blocks a parent proof SHA256 mismatch', async () => {
  const { r, api } = fixture({ expectedProofHash: '0'.repeat(64) });
  const e = await evidence(api, r);
  assert.equal(e.parents_ready, false);
  assert.equal(decide(r, e).action, 'waiting_dependency');
});

test('mixed dependency gate blocks an absent parent proof file', async () => {
  const { r, api } = fixture({ proofMissing: true });
  const e = await evidence(api, r);
  assert.equal(e.parents_ready, false);
  assert.equal(decide(r, e).action, 'waiting_dependency');
});
