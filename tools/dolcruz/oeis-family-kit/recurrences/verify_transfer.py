#!/usr/bin/env python3
"""Check an immutable generated file and audit the actual theorem axioms.

Usage: verify_transfer.py Result.lean -- <Lean command, including shared lock>
The supplied command is invoked without a shell; the file path is appended.
The certificate metadata is updated only after the whole file has been checked.
"""
from __future__ import annotations
import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

ALLOWED_AXIOMS={'propext','Classical.choice','Quot.sound'}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',type=Path)
    p.add_argument('command',nargs=argparse.REMAINDER)
    args=p.parse_args()
    cmd=args.command
    if cmd and cmd[0]=='--':
        cmd=cmd[1:]
    if not cmd:
        p.error('a Lean command is required after --')
    artifact=args.file.resolve()
    metadata=artifact.with_suffix('.certificate.json')
    record=json.loads(metadata.read_text())
    digest=hashlib.sha256(artifact.read_bytes()).hexdigest()
    if digest!=record['lean_sha256']:
        raise SystemExit('artifact hash changed; regenerate before checking')
    started=time.monotonic()
    result=subprocess.run(cmd+[str(artifact)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=artifact.with_suffix('.check.log')
    log.write_text(result.stdout)
    checks={}
    for theorem in record['theorems']:
        pattern=re.escape("'"+theorem+"'")+r' depends on axioms: \[([^\]]*)\]'
        found=re.search(pattern,result.stdout)
        empty="'"+theorem+"' does not depend on any axioms" in result.stdout
        axioms={x.strip() for x in found.group(1).split(',') if x.strip()} if found else set()
        checks[theorem]={'axioms':sorted(axioms),'audit_present':bool(found) or empty,
                         'allowed':(bool(found) or empty) and axioms<=ALLOWED_AXIOMS}
    passed=result.returncode==0 and checks and all(x['allowed'] for x in checks.values())
    record['lean_check']={'checked_at':dt.datetime.now(dt.timezone.utc).isoformat(),
        'elapsed_seconds':round(time.monotonic()-started,3),'exit_code':result.returncode,
        'command':cmd,'artifact_sha256':digest,'axiom_audit':checks,'log':str(log),
        'scope':'complete standalone generated file; canonical contest checker not run'}
    record['lean_status']='kernel-checked; allowed axioms audited' if passed else 'not verified'
    metadata.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps({'file':str(artifact),'passed':bool(passed),'check':record['lean_check']}))
    raise SystemExit(0 if passed else 1)


if __name__=='__main__':
    main()
