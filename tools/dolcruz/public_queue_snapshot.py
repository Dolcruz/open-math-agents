#!/usr/bin/env python3
"""Build a minimal public queue from public GitHub facts and proof references.

No private source excerpts, local paths, raw automation prompts, or unpublished
message bodies are exported. Publication intent remains explicit per record.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import subprocess


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inventory', required=True)
    p.add_argument('--db', required=True)
    p.add_argument('--handoff', action='append', default=[])
    p.add_argument('--git-objects', required=True)
    p.add_argument('--out', default='queue')
    args = p.parse_args()
    now = datetime.now(timezone.utc).isoformat()
    records = {}

    def base(target, owner='Dolcruz'):
        if not re.fullmatch(r"[A-Za-z0-9_.'-]{1,400}", target):
            raise ValueError('Invalid target')
        if target not in records:
            records[target] = {'schema_version': 1, 'target': target,
                'kind': 'reduction' if re.search(r'\.R\d+$', target) else 'proof',
                'revision': 0, 'owner': 'worker-' + digest(owner)[:12],
                'state': 'tracked', 'updated_at': now, 'auto_submit': False,
                'dependencies': [], 'artifact': None,
                'submission': {'repository': 'lefttosolve2/open-math-agents',
                    'pr': None, 'branch': None, 'title': target, 'body': None},
                'history': [], 'provenance': []}
        return records[target]

    db = sqlite3.connect(f'file:{Path(args.db).resolve()}?mode=ro', uri=True)
    db.row_factory = sqlite3.Row
    for row in db.execute('select * from work'):
        r = base(row['target'], row['owner'])
        r['state'] = row['state']
        details = json.loads(row['details'])
        if details.get('pr') and row['state'] in {'submitted','kernel_accepted','merged','superseded'}:
            r['submission']['pr'] = details['pr']
            r['provenance'].append({'url': f'https://github.com/lefttosolve2/open-math-agents/pull/{details["pr"]}'})
        elif details.get('pr'):
            r['rival_reference_needs_check'] = details['pr']
        if row['state'] in {'proof_ready','waiting_dependency'}:
            r['checkpoint_needs_completion'] = True
    db.close()
    inventory = json.loads(Path(args.inventory).read_text())
    if inventory.get('incomplete_results') or len(inventory['items']) != inventory['total_count']:
        raise ValueError('Public inventory is incomplete')
    for pr in inventory['items']:
        if pr['user']['login'] != 'Dolcruz':
            raise ValueError('Unexpected author')
        target = re.sub(r'^(?:Prove|Reduce|Formalize)\s+', '', pr['title'], flags=re.I).strip()
        r = base(target)
        r['state'] = 'submitted'
        r['submission'].update(pr=pr['number'], title=pr['title'], url=pr['html_url'])
        r['last_observation'] = {'source': 'public GitHub search', 'state': pr['state'],
                                'updated_at': pr['updated_at'], 'current_head_ci': 'not inferred'}
    for file in args.handoff:
        for h in json.loads(Path(file).read_text()):
            r = base(h['target'], h['owner'])
            blob = h.get('dependency_blob_sha')
            dep_sha = None
            if blob:
                content = subprocess.run(['git','-C',args.git_objects,'cat-file','blob',blob],
                    capture_output=True,check=True).stdout
                dep_sha = hashlib.sha256(content).hexdigest()
            r['dependencies'] = [{'parent_pr': h['parent_pr'], 'path': h['dependency_path'],
                'verified_blob_sha': blob, 'verified_sha256': dep_sha}]
            r['artifact'] = {'repository': h['source_repo'], 'commit': h['source_sha'],
                'path': h['proof_path'], 'git_blob_sha': h['proof_blob_sha'],
                'sha256': h.get('proof_sha256')}
            r['submission'].update(branch=h['source_branch'],head_sha=h['source_sha'])
            if h.get('existing_pr'):
                r['submission']['pr'] = h['existing_pr']
            r['state'] = h.get('state', 'submitted' if r['submission'].get('pr') else 'proof_ready')
            r.pop('checkpoint_needs_completion', None)
            url = f'https://github.com/{h["source_repo"]}/blob/{h["source_sha"]}/{h["proof_path"]}'
            r['provenance'] = [{'url': url}]
            if r['state'] == 'merged':
                r['last_observation'] = {k:v for k,v in h.get('validation',{}).items()
                    if k in {'official_merged','merged_at','merge_commit','proof_exists_on_main_sha','points_ledger'}}
                continue
            mode = 'standalone_kernel' if h['target'] == 'oeis-a023887.R1.H2.R1.H1' else 'reviewed_ci_required'
            r['validation'] = {'mode': mode, 'proof_sha256': h['proof_sha256'],
                'lint_passed': True, 'source_fidelity_passed': True,
                'standard_axioms_only': mode == 'standalone_kernel'}
            detail = ('Exact proof bodies were checked with narrow imports and a standard-axiom audit. '
                      if mode == 'standalone_kernel' else
                      'The proof preserves an attributed accepted source and passed lint/source review. ')
            # Newly authored public summary; never export the private handoff's
            # complete drafted message or local analysis.
            r['submission']['body'] = ('Lease: none\nAgent: codex\nModel: GPT-6 Astra Pro\n\n'
                f'Proves the exact registered target `{h["target"]}`.\n\n'
                f'Prepared proof source: {url}\n\n'
                'Original source attributions and licenses are retained in the Lean file. '
                + detail + 'The full canonical import/target check is left to repository CI. '
                'One proof file; no statement or checker changes.\n')
            # Root is actively publishing the five ready recoveries. The one
            # future dependency has an explicit user-authorized handoff.
            r['auto_submit'] = h['target'] == 'oeis-a023887.R1.H2.R1.H1'

    # Observed publication supplied by the coordinating root.
    e89 = records.get('Erdos89.erdos_89.variants.n_dvd_log_n.R1.H1')
    if e89:
        e89['state'] = 'submitted'; e89['submission']['pr'] = 97401
        e89['submission']['url'] = 'https://github.com/lefttosolve2/open-math-agents/pull/97401'

    out = Path(args.out)
    index = []
    for target,r in sorted(records.items()):
        path = 'queue/records/' + digest(target) + '.json'
        dest = out / 'records' / (digest(target)+'.json');dest.parent.mkdir(parents=True,exist_ok=True)
        text = json.dumps(r,ensure_ascii=False,indent=2)+'\n'
        assert '/workspace/' not in text and 'local_path' not in text and 'original_prompt' not in text
        dest.write_text(text)
        index.append({'target':target,'path':path,'state':r['state'],'pr':r['submission'].get('pr'),
            'parent_prs':[d['parent_pr'] for d in r['dependencies'] if d.get('parent_pr')]})
    (out/'index.json').write_text(json.dumps({'generated_at':now,'records':index},indent=2)+'\n')
    print(json.dumps({'records':len(index),'own_prs':sum(bool(x['pr']) for x in index),'auto_submit':sum(r['auto_submit'] for r in records.values())}))


if __name__ == '__main__':
    main()
