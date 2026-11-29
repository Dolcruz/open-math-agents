#!/usr/bin/env python3
"""Coordinate proof work and check submission prerequisites. Never publishes.

Use one --db path across agents. Public evidence is supplied explicitly; an
unavailable or incomplete search is unknown, never evidence of an empty queue.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import sqlite3
import subprocess
import sys
import time

ID = re.compile(r"[A-Za-z0-9_.'-]{1,400}\Z")
STEP = re.compile(r"(.+)\.R\d{1,2}\.H([1-4])\Z")
STATES = ("claimed", "proof_ready", "waiting_dependency", "submitted",
          "kernel_accepted", "merged", "rejected", "released", "superseded")
PENDING = {"submitted", "kernel_accepted", "merged", "superseded"}
PRESERVE = PENDING | {"proof_ready", "waiting_dependency"}
COMMIT = re.compile(r"[0-9a-fA-F]{40}\Z")
TRANSITIONS = {
    "claimed": {"claimed", "proof_ready", "waiting_dependency", "submitted", "released", "superseded"},
    "proof_ready": {"proof_ready", "waiting_dependency", "submitted", "released", "superseded"},
    "waiting_dependency": {"waiting_dependency", "proof_ready", "submitted", "released", "superseded"},
    "submitted": {"submitted", "kernel_accepted", "merged", "rejected", "superseded"},
    "kernel_accepted": {"kernel_accepted", "merged", "rejected", "superseded"},
    "merged": {"merged"},
    "rejected": {"rejected", "claimed", "proof_ready", "waiting_dependency", "submitted", "released", "superseded"},
    "released": {"released", "claimed", "proof_ready", "waiting_dependency"},
    "superseded": {"superseded"},
}


def emit(value):
    print(json.dumps(value, ensure_ascii=False, indent=2))


def valid_id(value):
    if not ID.fullmatch(value):
        raise argparse.ArgumentTypeError("invalid target identifier")
    return value


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


@contextmanager
def database(path):
    path = Path(path).expanduser().resolve()
    path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(path, timeout=10, isolation_level=None)
    conn.row_factory = sqlite3.Row
    conn.execute("CREATE TABLE IF NOT EXISTS work (target TEXT PRIMARY KEY, "
                 "owner TEXT NOT NULL, state TEXT NOT NULL, expires REAL NOT NULL, "
                 "updated REAL NOT NULL, details TEXT NOT NULL)")
    try:
        conn.execute("BEGIN IMMEDIATE")
        yield conn
        conn.commit()
    except BaseException:
        conn.rollback()
        raise
    finally:
        conn.close()


def claim(args):
    now = time.time()
    with database(args.db) as conn:
        old = conn.execute("SELECT * FROM work WHERE target=?", (args.target,)).fetchone()
        if old and (old["state"] in PENDING or
                    (old["state"] in PRESERVE and old["owner"] != args.owner) or
                    (old["owner"] != args.owner and old["expires"] > now
                     and old["state"] not in {"released", "rejected"})):
            emit({"claimed": False, "reason": "already reserved or submitted", "existing": dict(old)})
            return 2
        # Renewing one's own live reservation retains its proof metadata/state.
        state = old["state"] if old and old["owner"] == args.owner and old["state"] not in {
            "released", "rejected"} else "claimed"
        details = old["details"] if old and old["owner"] == args.owner else "{}"
        if old and (old["owner"] != args.owner or old["state"] in {"released", "rejected"}):
            previous = json.loads(old["details"])
            prior_attempts = previous.pop("prior_attempts", [])
            if previous:
                prior_attempts.append({"owner": old["owner"], "state": old["state"],
                                       "updated": old["updated"], "archived_at": now,
                                       "details": previous})
            # Keep immutable recovery references even when a new owner starts
            # with an otherwise empty handoff. Renewals do not add snapshots.
            current = dict(previous) if old["owner"] == args.owner else {}
            if prior_attempts:
                current["prior_attempts"] = prior_attempts
            details = json.dumps(current)
        conn.execute("INSERT OR REPLACE INTO work VALUES (?,?,?,?,?,?)",
                     (args.target, args.owner, state, now + args.minutes * 60, now, details))
    emit({"claimed": True, "target": args.target, "owner": args.owner,
          "state": state, "expires_utc": datetime.fromtimestamp(now + args.minutes * 60,
                                                               timezone.utc).isoformat()})
    return 0


def record(args):
    with database(args.db) as conn:
        old = conn.execute("SELECT * FROM work WHERE target=?", (args.target,)).fetchone()
        if not old or old["owner"] != args.owner:
            raise ValueError("claim the target under this owner before recording progress")
        if args.state not in TRANSITIONS[old["state"]]:
            raise ValueError(f"invalid progress transition {old['state']} -> {args.state}; "
                             "submitted work can reopen only after an explicit rejection")
        details = json.loads(old["details"])
        if args.proof:
            proof = Path(args.proof).resolve()
            details.update(proof=str(proof), sha256=digest(proof))
        if args.pr:
            details["pr"] = args.pr
        if args.note:
            details["note"] = args.note
        if args.state == "proof_ready" and not details.get("sha256"):
            raise ValueError("proof_ready requires --proof; a claim alone is not a proof")
        if args.state in {"submitted", "kernel_accepted", "merged"} and not details.get("pr"):
            raise ValueError("this state requires an actual --pr number")
        conn.execute("UPDATE work SET state=?,updated=?,details=? WHERE target=?",
                     (args.state, time.time(), json.dumps(details), args.target))
    emit({"target": args.target, "state": args.state, "details": details,
          "status_basis": "explicit operator report; not independently checked by this command"})
    return 0


def git(repo, *arguments, required=True):
    p = subprocess.run(["git", "-C", str(repo), *arguments], capture_output=True)
    if required and p.returncode:
        raise ValueError(p.stderr.decode(errors="replace").strip())
    return p


def preflight(args):
    sha = git(args.repo, "rev-parse", "--verify", args.ref + "^{commit}").stdout.decode().strip()
    issues = []

    def exists(path):
        return git(args.repo, "cat-file", "-e", f"{sha}:{path}", required=False).returncode == 0

    if exists(f"proofs/{args.target}.lean"):
        issues.append("exact target already has a proof in the inspected main snapshot")
    step = STEP.fullmatch(args.target)
    dependency = args.target.rsplit(".H", 1)[0] if step else None
    if dependency:
        if not exists(f"reductions/{dependency}.lean"):
            issues.append("required reduction has not merged")
        else:
            from family_scan import extract_hypotheses
            src = git(args.repo, "show", f"{sha}:reductions/{dependency}.lean").stdout.decode()
            if "H" + step.group(2) not in extract_hypotheses(src):
                issues.append("requested hypothesis is not declared by the merged reduction")
    if not step and not exists(f"statements/{args.target}.lean"):
        catalog = json.loads(git(args.repo, "show", f"{sha}:data/catalog.json").stdout)
        if not any(p.get("id") == args.target and p.get("module")
                   and p.get("kind") != "unformalized" for p in catalog.get("problems", [])):
            issues.append("no merged statement or pinned formal-conjectures target found")

    evidence = json.loads(Path(args.evidence).read_text()) if args.evidence else {}
    if evidence.get("target") != args.target or evidence.get("search_complete") is not True:
        issues.append("exact-target competing-PR search is missing or incomplete")
    if evidence.get("main_sha") != sha:
        issues.append("search evidence is not pinned to the inspected main commit")
    try:
        checked = datetime.fromisoformat(evidence["checked_at"].replace("Z", "+00:00"))
        if checked.tzinfo is None:
            raise ValueError("timezone required")
        age = time.time() - checked.timestamp()
        if not -60 <= age <= args.max_age * 60:
            issues.append("competing-PR evidence is stale or future-dated")
    except (KeyError, ValueError, TypeError):
        issues.append("search evidence needs a valid checked_at timestamp with timezone")
    prs = evidence.get("prs")
    if not isinstance(prs, list):
        issues.append("search evidence needs an explicit prs array")
        prs = []
    for pr in prs:
        if not isinstance(pr, dict):
            issues.append("malformed PR evidence record")
            continue
        number = pr.get("number", "unknown")
        if pr.get("merged") is True:
            issues.append(f"PR {number} already merged for this exact target")
        elif pr.get("state") == "closed" and pr.get("merged") is False:
            continue
        elif (pr.get("state") == "open" and pr.get("merged") is False
              and pr.get("verdict") == "rejected"
              and COMMIT.fullmatch(str(pr.get("head_sha", "")))
              and COMMIT.fullmatch(str(pr.get("checked_sha", "")))
              and pr.get("head_sha") == pr.get("checked_sha")):
            continue
        else:
            issues.append(f"PR {number} is pending/accepted/unknown at its current head")

    if args.db:
        with database(args.db) as conn:
            row = conn.execute("SELECT * FROM work WHERE target=?", (args.target,)).fetchone()
            if row:
                if row["state"] in PENDING:
                    issues.append(f"shared queue records this target as {row['state']}")
                elif row["owner"] != args.owner and (row["state"] in PRESERVE or
                        (row["expires"] > time.time() and row["state"] not in {"released", "rejected"})):
                    issues.append(f"shared queue reserves this target for {row['owner']}")
                details = json.loads(row["details"])
                if args.proof and details.get("sha256") and digest(args.proof) != details["sha256"]:
                    issues.append("proof changed since its recorded checkpoint; verify the new bytes")
    emit({"target": args.target, "main_sha": sha, "dependency": dependency,
          "no_known_blocker": not issues, "issues": issues,
          "scope": "metadata gate only; still require source fidelity, Lean kernel/axiom check and current site rules"})
    return 2 if issues else 0


def lockrun(args):
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        raise ValueError("provide a command after --")
    lock = Path(args.lock).resolve()
    lock.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    with lock.open("a+") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        acquired = time.monotonic()
        process = subprocess.Popen(command, start_new_session=True)
        def terminate_group():
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
        try:
            code = process.wait(timeout=args.timeout)
        except subprocess.TimeoutExpired:
            terminate_group()
            code = 124
        except BaseException:
            terminate_group()
            raise
        elapsed = time.monotonic() - acquired
    # The command's output remains untouched. Timing goes to stderr.
    print(json.dumps({"exit_code": code, "wait_seconds": round(acquired - started, 3),
                      "run_seconds": round(elapsed, 3)}), file=sys.stderr)
    return code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command_name", required=True)
    p = subs.add_parser("claim")
    p.add_argument("target", type=valid_id)
    p.add_argument("--db", required=True)
    p.add_argument("--owner", required=True)
    p.add_argument("--minutes", type=int, default=30)
    p.set_defaults(func=claim)
    p = subs.add_parser("record")
    p.add_argument("target", type=valid_id)
    p.add_argument("--db", required=True)
    p.add_argument("--owner", required=True)
    p.add_argument("--state", choices=STATES, required=True)
    p.add_argument("--proof")
    p.add_argument("--pr", type=int)
    p.add_argument("--note")
    p.set_defaults(func=record)
    p = subs.add_parser("list")
    p.add_argument("--db", required=True)
    def listing(args):
        with database(args.db) as conn:
            emit([dict(r) for r in conn.execute("SELECT * FROM work ORDER BY updated DESC")])
        return 0
    p.set_defaults(func=listing)
    p = subs.add_parser("preflight")
    p.add_argument("target", type=valid_id)
    p.add_argument("--repo", default=".")
    p.add_argument("--ref", default="origin/main")
    p.add_argument("--evidence")
    p.add_argument("--max-age", type=int, default=15, help="maximum evidence age in minutes")
    p.add_argument("--db")
    p.add_argument("--owner")
    p.add_argument("--proof")
    p.set_defaults(func=preflight)
    p = subs.add_parser("lockrun")
    p.add_argument("--lock", required=True)
    p.add_argument("--timeout", type=int, default=1800)
    p.add_argument("command", nargs=argparse.REMAINDER)
    p.set_defaults(func=lockrun)
    args = parser.parse_args()
    if getattr(args, "minutes", 1) <= 0 or getattr(args, "max_age", 1) <= 0 or getattr(args, "timeout", 1) <= 0:
        parser.error("time limits must be positive")
    if getattr(args, "pr", None) is not None and args.pr <= 0:
        parser.error("PR number must be positive")
    try:
        return args.func(args)
    except (OSError, ValueError, sqlite3.Error) as error:
        emit({"error": str(error)})
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
