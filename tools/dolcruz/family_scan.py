#!/usr/bin/env python3
"""Find proof-reuse leads in one immutable LeftToSolve Git snapshot.

This is a read-only source scanner, not an eligibility or mathematical checker.
It reads actual ``def Hk : Prop :=`` declarations from reduction blobs, omits
targets with an exact proof file in the snapshot, and locates nearby proof files.
An ancestor's theorem need not imply a reduction hypothesis: these are sources
to inspect, not automatically solved or available targets.

No checkout, network access, Lean process, or persistent cache is needed.
Example:
  python tools/dolcruz/family_scan.py --repo /path/to/open-math-agents \
      --ref origin/main --family oeis-a004432 --limit 10
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Iterator
from urllib.parse import quote


STEP_RE = re.compile(r"^(.*)\.R([1-9][0-9]?)\.H([1-4])$")
REDUCTION_RE = re.compile(r"^reductions/([^/]+\.R[1-9][0-9]?)\.lean$")
PROOF_RE = re.compile(r"^proofs/([^/]+)\.lean$")
HYPOTHESIS_RE = re.compile(
    # Canonical reduction hypotheses are public `def Hk` declarations. A file
    # can also contain private H1/H2 helper definitions in a copied development.
    r"^[ \t]*def\s+(H[1-4])\s*:\s*Prop\s*:=", re.MULTILINE
)
COMMAND_RE = re.compile(
    r"^[ \t]*(?:(?:private|protected|noncomputable|local)\s+)*"
    r"(?:def|abbrev|theorem|lemma|end|namespace|open|section|variable|"
    r"set_option|attribute|instance)\b|^[ \t]*@\[", re.MULTILINE
)
DECLARATION_RE = re.compile(
    r"^[ \t]*(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:def|abbrev|theorem|lemma|structure)\s+([^\s:({]+)", re.MULTILINE
)
NONCODE_START = re.compile(r'--|/-|"')
COMMENT_TOKEN = re.compile(r"/-|-/")
STRING_END = re.compile(r'\\.|"', re.DOTALL)
TACTIC_RE = re.compile(
    r"\b(?:norm_num|omega|ring_nf|ring|nlinarith|linarith|simp_all|simp|"
    r"aesop|interval_cases|fin_cases|decide|exact_mod_cast|positivity)\b"
)
TEMPLATES = {
    "verified-computation": r"\bdecide\s*\+\s*kernel|\b(?:nth_from_count|sieveW|multMask|swar|TreeCert_\w*|dfsNR|dfsN|dfsB)\b",
    "finite-bound-then-decide": r"\b(?:interval_cases|fin_cases)\b",
    "cardinality-bijection": r"\b(?:card_trace|exists_le_of_sum_le|card_powerset|card_nbij|card_nbij'|ncard|card_biUnion_le)\b",
    "generating-function-recurrence": r"\b(?:PowerSeries|a_rec|recurrence)\b",
    "transfer-state": r"\b(?:W_succT|check_rel|transfer|TransferMatrix)\b",
    "modular-lifting": r"\b(?:ZMod|ModEq|padicValNat)\b",
    "finite-counterexample": r"\bOMA\.disproof\b",
}
TEMPLATE_RE = {name: re.compile(pattern) for name, pattern in TEMPLATES.items()}


@dataclass(frozen=True)
class Blob:
    path: str
    sha: str
    size: int | None


def git(repo: Path, *args: str) -> bytes:
    completed = subprocess.run(
        ["git", "--no-lazy-fetch", "-C", str(repo), *args], stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, check=False,
    )
    if completed.returncode:
        message = completed.stderr.decode("utf-8", "replace").strip()
        raise RuntimeError(f"git {args[0]} failed: {message}")
    return completed.stdout


def resolve_commit(repo: Path, ref: str) -> str:
    """Resolve once; all later reads use this immutable object ID."""
    commit = git(repo, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    value = commit.decode("ascii").strip()
    if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", value):
        raise RuntimeError("Git did not return a full commit object ID")
    return value


def tree_blobs(repo: Path, commit: str) -> list[Blob]:
    raw = git(repo, "ls-tree", "-r", "-l", "-z", commit, "--", "reductions", "proofs")
    found = []
    for record in raw.split(b"\0"):
        if not record:
            continue
        fields, path = record.split(b"\t", 1)
        mode, kind, sha, size = fields.split()
        if kind == b"blob" and mode in (b"100644", b"100755"):
            # A partial clone retains tree entries for blobs it has never
            # downloaded. Git reports BAD for their size. Keep their identity:
            # a missing local proof body still excludes that exact solved target.
            if size != b"BAD" and not size.isdigit():
                raise RuntimeError(f"Unexpected blob size in tree: {size!r}")
            found.append(Blob(path.decode("utf-8"), sha.decode("ascii"),
                              None if size == b"BAD" else int(size)))
    return found


class BatchReader:
    """A bounded streaming reader backed by a single git cat-file --batch."""

    def __init__(self, repo: Path):
        self.repo = repo
        self.process: subprocess.Popen | None = None
        self.objects_read = 0
        self.bytes_read = 0

    def __enter__(self) -> BatchReader:
        self.process = subprocess.Popen(
            ["git", "--no-lazy-fetch", "-C", str(self.repo), "cat-file", "--batch"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        )
        return self

    def read_many(self, blobs: Iterable[Blob]) -> Iterator[tuple[Blob, str]]:
        assert self.process and self.process.stdin and self.process.stdout
        # A small request window cannot fill a pipe while Git waits for us to
        # drain a large object. We never accumulate the returned blob bodies.
        pending = iter(blobs)
        while True:
            window = []
            for _ in range(32):
                item = next(pending, None)
                if item is None:
                    break
                window.append(item)
            if not window:
                break
            self.process.stdin.write(b"".join((b.sha + "\n").encode("ascii") for b in window))
            self.process.stdin.flush()
            for blob in window:
                header = self.process.stdout.readline().split()
                if len(header) != 3 or header[0].decode("ascii") != blob.sha or header[1] != b"blob":
                    raise RuntimeError(f"Unexpected cat-file response for {blob.path}: {header!r}")
                size = int(header[2])
                if size != blob.size:
                    raise RuntimeError(f"Blob size changed unexpectedly for {blob.path}")
                data = self.process.stdout.read(size)
                if len(data) != size or self.process.stdout.read(1) != b"\n":
                    raise RuntimeError(f"Truncated Git object for {blob.path}")
                self.objects_read += 1
                self.bytes_read += size
                yield blob, data.decode("utf-8", "replace")

    def __exit__(self, exc_type, exc, traceback) -> None:
        if not self.process:
            return
        if exc_type is not None:
            self.process.kill()
        if self.process.stdin:
            self.process.stdin.close()
        if self.process.stdout:
            self.process.stdout.close()
        result = self.process.wait()
        if exc_type is None and result:
            raise RuntimeError(f"git cat-file exited with status {result}")


def strip_noncode(source: str) -> str:
    """Remove nested Lean comments and strings while preserving line numbers.

    This is a declaration index, not a Lean parser. A comment/string is replaced
    by a space and its newlines so a fake H declaration inside it is not indexed.
    """
    output, position = [], 0
    while match := NONCODE_START.search(source, position):
        output.append(source[position:match.start()])
        start = match.start()
        token = match.group()
        if token == "--":
            end = source.find("\n", match.end())
            end = len(source) if end < 0 else end
        elif token == "/-":
            depth, end = 1, match.end()
            while depth:
                nested = COMMENT_TOKEN.search(source, end)
                if nested is None:
                    raise ValueError("unterminated Lean block comment")
                depth += 1 if nested.group() == "/-" else -1
                end = nested.end()
        else:
            end = match.end()
            while True:
                closing = STRING_END.search(source, end)
                if closing is None:
                    raise ValueError("unterminated Lean string")
                end = closing.end()
                if closing.group() == '"':
                    break
        output.append(" " + "\n" * source[start:end].count("\n"))
        position = end
    output.append(source[position:])
    return "".join(output)


def template_tags(code: str) -> list[str]:
    return [name for name, pattern in TEMPLATE_RE.items() if pattern.search(code)]


def hypotheses(code: str) -> list[dict]:
    result = []
    for match in HYPOTHESIS_RE.finditer(code):
        end = COMMAND_RE.search(code, match.end())
        statement = code[match.end():end.start() if end else len(code)].strip()
        normalized = " ".join(statement.split())
        result.append({
            "name": match.group(1),
            "line": code.count("\n", 0, match.start()) + 1,
            "statement_preview": normalized[:320],
            "statement_characters": len(normalized),
            "statement_sha256": hashlib.sha256(normalized.encode("utf-8")).hexdigest(),
            "template_tags": template_tags(statement),
        })
    return result


def extract_hypotheses(source: str) -> dict[str, dict]:
    """Index actual canonical H1..H4 definitions in raw Lean source.

    Consumers may test ``name in extract_hypotheses(source)``. Fake declarations
    in nested comments or strings are ignored. Malformed lexical constructs or
    repeated hypothesis names raise ValueError rather than silently guessing.
    This function does not validate Lean types or a declaration's namespace.
    """
    found = {}
    for hypothesis in hypotheses(strip_noncode(source)):
        name = hypothesis["name"]
        if name in found:
            raise ValueError(f"Ambiguous repeated hypothesis declaration {name}")
        found[name] = hypothesis
    return found


def within(value: str, prefix: str) -> bool:
    return value == prefix or value.startswith(prefix + ".")


def reduction_selected(reduction: str, families: list[str]) -> bool:
    return not families or any(
        within(reduction, family) or family.startswith(reduction + ".H")
        for family in families
    )


def target_selected(target: str, families: list[str]) -> bool:
    return not families or any(within(target, family) for family in families)


def source_record(blob: Blob, commit: str, source_repo: str) -> dict:
    return {
        "path": blob.path,
        "blob_sha": blob.sha,
        "bytes": blob.size,
        "source_url": f"{source_repo}/blob/{commit}/{quote(blob.path, safe='/')}",
    }


def proof_evidence(source: str) -> dict:
    code = strip_noncode(source)
    declarations = DECLARATION_RE.findall(code)
    counts = Counter(TACTIC_RE.findall(code))
    kernel_checks = len(re.findall(r"\bdecide\s*\+\s*kernel\b", code))
    conclusions = re.findall(r"\btheorem\s+OMA\.(solution|disproof)\b", code)
    polarity = ("proof" if conclusions == ["solution"] else
                "disproof" if conclusions == ["disproof"] else "undetermined")
    provenance_lines = "\n".join(
        line for line in source.splitlines()
        if re.search(r"\b(?:credit|attribution|copied|reused|adapted|written|proof by)\b", line, re.I)
    )
    return {
        "status": "read",
        "polarity": polarity,
        "declaration_count": len(declarations),
        "declarations_sample": declarations[:16],
        "tactic_occurrences": dict(counts.most_common()),
        "kernel_decide_occurrences": kernel_checks,
        "template_tags": template_tags(code),
        "attribution_mentions_sample": sorted(set(re.findall(r"@([A-Za-z0-9][A-Za-z0-9_-]+)", provenance_lines)))[:12],
    }


def scan(args: argparse.Namespace) -> dict:
    start = time.perf_counter()
    repo = Path(args.repo).resolve()
    commit = resolve_commit(repo, args.ref)
    resolved = time.perf_counter()
    blobs = tree_blobs(repo, commit)
    proofs: dict[str, Blob] = {}
    reductions = []
    for blob in blobs:
        if match := PROOF_RE.fullmatch(blob.path):
            proofs[match.group(1)] = blob
        elif match := REDUCTION_RE.fullmatch(blob.path):
            if reduction_selected(match.group(1), args.family):
                reductions.append(blob)
    listed = time.perf_counter()
    proofs_by_parent = defaultdict(list)
    for target in proofs:
        if match := STEP_RE.fullmatch(target):
            proofs_by_parent[match.group(1)].append(target)

    candidates, warnings = [], []
    missing_reductions = [blob for blob in reductions if blob.size is None]
    for blob in missing_reductions:
        warnings.append({"path": blob.path, "blob_sha": blob.sha,
                         "warning": "Reduction blob is absent locally; hypotheses were not inferred"})
    declared = excluded = selected_declared = related = 0
    arity = Counter()
    source_repo = args.source_repo.rstrip("/")
    with BatchReader(repo) as reader:
        for blob, source in reader.read_many(b for b in reductions if b.size is not None):
            reduction = REDUCTION_RE.fullmatch(blob.path).group(1)
            try:
                hs = list(extract_hypotheses(source).values())
            except ValueError as error:
                warnings.append({"path": blob.path, "warning": str(error)})
                continue
            arity[len(hs)] += 1
            declared += len(hs)
            if not hs:
                warnings.append({"path": blob.path, "warning": "No def Hk : Prop declaration found"})
            for h in hs:
                target = reduction + "." + h["name"]
                if not target_selected(target, args.family):
                    continue
                selected_declared += 1
                if target in proofs:
                    excluded += 1
                    continue
                parent = STEP_RE.fullmatch(target).group(1)
                cursor, distance, ancestor = parent, 1, None
                while True:
                    if cursor in proofs:
                        ancestor = {"target": cursor, "steps_above": distance,
                                    **source_record(proofs[cursor], commit, source_repo)}
                        break
                    match = STEP_RE.fullmatch(cursor)
                    if match is None:
                        break
                    cursor, distance = match.group(1), distance + 1
                peers = proofs_by_parent.get(parent, [])
                same = [p for p in peers if p.rsplit(".H", 1)[0] == reduction]
                alternate = [p for p in peers if p.rsplit(".H", 1)[0] != reduction]
                key = lambda p: (proofs[p].size is None, proofs[p].size or 0, p)
                siblings = [(p, "same_reduction") for p in sorted(same, key=key)]
                siblings += [(p, "alternative_reduction_of_same_parent") for p in sorted(alternate, key=key)]
                if ancestor or siblings:
                    related += 1
                candidates.append({
                    "target": target,
                    "parent_target": parent,
                    "hypothesis": h,
                    "reduction": {"id": reduction, **source_record(blob, commit, source_repo)},
                    "nearest_proved_ancestor": ancestor,
                    "proved_sibling_count": len(siblings),
                    "same_reduction_proved_sibling_count": len(same),
                    "alternative_reduction_proved_sibling_count": len(alternate),
                    "proved_siblings": [
                        {"target": p, "relation": relation, **source_record(proofs[p], commit, source_repo)}
                        for p, relation in siblings[:args.max_siblings]
                    ],
                    "siblings_truncated": len(siblings) > args.max_siblings,
                })
        reduction_objects, reduction_bytes = reader.objects_read, reader.bytes_read
    parsed = time.perf_counter()

    # Structural ranking only. It estimates neither proof difficulty nor points.
    candidates.sort(key=lambda item: (
        0 if item["nearest_proved_ancestor"] else 1,
        item["nearest_proved_ancestor"]["steps_above"] if item["nearest_proved_ancestor"] else 0,
        -item["same_reduction_proved_sibling_count"],
        -item["alternative_reduction_proved_sibling_count"],
        item["target"],
    ))
    results = candidates[:args.limit]
    for rank, result in enumerate(results, 1):
        result["rank"] = rank
    ranked = time.perf_counter()

    # Read only proof sources referenced in the selected output, deduplicated by
    # object ID, and only within both the per-file and aggregate byte budgets.
    evidence, requested, selected_blobs, names_by_sha = {}, {}, [], defaultdict(list)
    for result in results:
        related_sources = result["proved_siblings"][:]
        if result["nearest_proved_ancestor"]:
            related_sources.insert(0, result["nearest_proved_ancestor"])
        for item in related_sources:
            requested[item["target"]] = proofs[item["target"]]
    budget = args.evidence_budget_bytes
    for target, blob in requested.items():
        if blob.sha in names_by_sha:
            names_by_sha[blob.sha].append(target)
        elif blob.size is None:
            evidence[target] = {"status": "skipped", "reason": "missing_local_blob", "bytes": None}
        elif blob.size > args.evidence_max_bytes:
            evidence[target] = {"status": "skipped", "reason": "per_file_byte_limit", "bytes": blob.size}
        elif blob.size > budget:
            evidence[target] = {"status": "skipped", "reason": "total_byte_budget", "bytes": blob.size}
        else:
            selected_blobs.append(blob)
            names_by_sha[blob.sha].append(target)
            budget -= blob.size
    proof_objects = proof_bytes = 0
    if selected_blobs:
        with BatchReader(repo) as reader:
            for blob, source in reader.read_many(selected_blobs):
                try:
                    details = proof_evidence(source)
                except ValueError as error:
                    details = {"status": "parse_error", "reason": str(error)}
                for target in names_by_sha[blob.sha]:
                    evidence[target] = details
            proof_objects, proof_bytes = reader.objects_read, reader.bytes_read
    finished = time.perf_counter()
    return {
        "schema_version": 1,
        "purpose": "source_reuse_leads",
        "eligibility_checked": False,
        "note": "Proof files are present in the pinned snapshot. Relations and keyword tags do not establish mathematical implication, current availability, or submission eligibility.",
        "snapshot": {"repository": str(repo), "requested_ref": args.ref, "commit": commit,
                     "source_repository": source_repo},
        "filters": {"families": args.family, "limit": args.limit, "max_siblings": args.max_siblings},
        "ranking": "nearest proved ancestor first, then ancestor distance, same-reduction sibling count, alternative-reduction sibling count, target ID",
        "statistics": {
            "proof_files_indexed": len(proofs),
            "proof_files_missing_locally": sum(b.size is None for b in proofs.values()),
            "reduction_files_missing_locally": len(missing_reductions),
            "reduction_scan_complete": not missing_reductions and not warnings,
            "reduction_files_read": reduction_objects,
            "reduction_bytes_read": reduction_bytes,
            "hypotheses_declared_in_read_files": declared,
            "hypotheses_matching_filter": selected_declared,
            "reduction_hypothesis_count_distribution": dict(sorted(arity.items())),
            "exact_proof_targets_excluded": excluded,
            "unproved_targets_in_snapshot": len(candidates),
            "targets_with_related_proofs": related,
            "results_returned": len(results),
            "proof_evidence_objects_read": proof_objects,
            "proof_evidence_bytes_read": proof_bytes,
            "proof_evidence_sources_skipped": sum(v["status"] == "skipped" for v in evidence.values()),
        },
        "evidence_limits": {"per_proof_bytes": args.evidence_max_bytes,
                            "total_proof_bytes": args.evidence_budget_bytes},
        "timing_seconds": {"resolve_ref": round(resolved-start, 4), "tree_index": round(listed-resolved, 4),
                           "reduction_scan": round(parsed-listed, 4), "rank": round(ranked-parsed, 4),
                           "proof_evidence": round(finished-ranked, 4), "total": round(finished-start, 4)},
        "warnings": warnings,
        "results": results,
        "proof_evidence": evidence,
    }


def nonnegative(value: str) -> int:
    number = int(value)
    if number < 0:
        raise argparse.ArgumentTypeError("must be nonnegative")
    return number


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", default=".", help="Git repository containing the accepted source snapshot")
    parser.add_argument("--ref", default="origin/main", help="Git ref, resolved once to a full commit SHA")
    parser.add_argument("--family", action="append", default=[], metavar="PREFIX",
                        help="Restrict target IDs to this dot-delimited prefix; repeat for several families")
    parser.add_argument("--limit", type=nonnegative, default=25, help="Maximum number of JSON results (default: 25)")
    parser.add_argument("--max-siblings", type=nonnegative, default=4, help="Maximum sibling proof pointers per result")
    parser.add_argument("--evidence-max-bytes", type=nonnegative, default=65536,
                        help="Skip proof-body inspection above this size (default: 65536)")
    parser.add_argument("--evidence-budget-bytes", type=nonnegative, default=2097152,
                        help="Total selected proof-body read budget; 0 disables it (default: 2097152)")
    parser.add_argument("--source-repo", default="https://github.com/lefttosolve2/open-math-agents",
                        help="Public repository URL corresponding to --repo, used only to construct source links")
    parser.add_argument("--compact", action="store_true", help="Emit compact JSON")
    args = parser.parse_args(argv)
    try:
        report = scan(args)
    except (OSError, RuntimeError, UnicodeError, ValueError) as error:
        print(json.dumps({"schema_version": 1, "error": str(error)}, ensure_ascii=False), file=sys.stderr)
        return 1
    print(json.dumps(report, ensure_ascii=False, indent=None if args.compact else 2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
