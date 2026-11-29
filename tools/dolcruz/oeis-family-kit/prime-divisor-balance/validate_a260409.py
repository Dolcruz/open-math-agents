#!/usr/bin/env python3
"""Check the exact staged statement and proof, without modifying shared caches."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = ROOT / "a260409-package"
STATEMENT = ROOT / "oeis-a260409.statement.lean"
PROOF = PACKAGE / "proofs/oeis-a260409.lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True,
                        help="Existing open-math-agents checkout; never cloned or modified")
    parser.add_argument("--lean-root", type=Path, required=True,
                        help="Existing Lean distribution containing bin/lean and lib/lean")
    parser.add_argument("--cache", type=Path,
                        help="Existing formal-conjectures cache, default: REPO/.oma/formal-conjectures")
    args = parser.parse_args()
    repo = args.repo.resolve()
    lean_root = args.lean_root.resolve()
    for directory in ["statements", "OMAStatements", "OMAProofs"]:
        (PACKAGE / directory).mkdir(parents=True, exist_ok=True)
    staged_statement = PACKAGE / "statements/oeis-a260409.lean"
    module_statement = PACKAGE / "OMAStatements/S_oeis_a260409.lean"
    module_proof = PACKAGE / "OMAProofs/P_oeis_a260409.lean"
    for path in [staged_statement, module_statement]:
        shutil.copyfile(STATEMENT, path)
    shutil.copyfile(PROOF, module_proof)
    (PACKAGE / "Audit.lean").write_text(
        "import OMAProofs.P_oeis_a260409\n#print axioms OMA.solution\n"
        "#print axioms PrimeDivisorBalance.prime_iff\n"
        "#print axioms PrimeDivisorBalance.balancedPair\n")
    env = os.environ.copy()
    cache = args.cache.resolve() if args.cache else repo / ".oma/formal-conjectures"
    env["LEAN_PATH"] = ":".join(map(str, [
        PACKAGE, cache / ".lake/build/lib/lean",
        cache.parent / "shared-lean-compact", lean_root / "lib/lean"]))
    cmds = [
        [sys.executable, "-I", str(repo / "tools/lint.py"),
         "statements/oeis-a260409.lean", str(repo / "data/catalog.json")],
        [sys.executable, "-I", str(repo / "tools/lint.py"),
         "proofs/oeis-a260409.lean", str(repo / "data/catalog.json")],
        [str(lean_root / "bin/lean"), "-o", "OMAStatements/S_oeis_a260409.olean",
         "OMAStatements/S_oeis_a260409.lean"],
        [str(lean_root / "bin/lean"), "-o", "OMAProofs/P_oeis_a260409.olean",
         "OMAProofs/P_oeis_a260409.lean"],
        [str(lean_root / "bin/lean"), "Audit.lean"],
    ]
    runs = []
    for cmd in cmds:
        start = time.monotonic()
        result = subprocess.run(cmd, cwd=PACKAGE, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        record = {"command": cmd, "seconds": time.monotonic() - start,
                  "exit_code": result.returncode, "output": result.stdout}
        runs.append(record)
        print(json.dumps(record), flush=True)
        if result.returncode:
            break
    files = [STATEMENT, PROOF, ROOT / "PrimeDivisorBalance.lean",
             ROOT / "generate_prime_balance.py", ROOT / "a260409-generator.json"]
    report = {
        "schema": 1,
        "target": "oeis-a260409",
        "lean_version": "4.33.1",
        "ok": len(runs) == len(cmds) and all(r["exit_code"] == 0 for r in runs),
        "scope": "Exact staged source files; proposed statement is not merged yet",
        "runs": runs,
        "files": [{"path": str(p), "bytes": p.stat().st_size,
                   "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in files],
    }
    (ROOT / "a260409-validation.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
