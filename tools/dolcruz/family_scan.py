#!/usr/bin/env python3
"""Find proof-reuse leads in one immutable LeftToSolve Git snapshot.

This is a read-only source scanner, not an eligibility or mathematical checker.
It reads actual ``def Hk : Prop :=`` declarations from reduction blobs, omits
targets with an exact proof file in the snapshot, and locates nearby proof files.
An ancestor's theorem need not imply a reduction hypothesis: these are sources
to inspect, not automatically solved or available targets.
Inspected positive conclusions are ranked separately from refutations. An
unread, ambiguous, or unrecognized source is never presumed to be positive.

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
POLARITY_COMMAND_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable[ \t]+)?"
    r"(?P<scope>namespace|section|mutual|end)\b"
    r"(?:[ \t]+(?P<scope_name>[^\s:;]+))?|"
    r"(?P<modifiers>(?:(?:private|protected|noncomputable)[ \t]+)*)"
    r"(?:theorem|lemma)\s+(?P<name>[^\s:({]+))", re.MULTILINE
)
NONCODE_START = re.compile(r'--|/-|r#+"|"')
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
    size: int


def git(repo: Path, *args: str) -> bytes:
    completed = subprocess.run(
        ["git", "-C", str(repo), *args], stdout=subprocess.PIPE,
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
            found.append(Blob(path.decode("utf-8"), sha.decode("ascii"), int(size)))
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
            ["git", "-C", str(self.repo), "cat-file", "--batch"],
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
        elif token.startswith("r"):
            delimiter = '"' + token[1:-1]
            end = source.find(delimiter, match.end())
            if end < 0:
                raise ValueError("unterminated Lean raw string")
            end += len(delimiter)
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


def conclusion_polarity(code: str) -> dict:
    """Index canonical conclusion names in already stripped Lean source.

    This is deliberately a conservative command index, not a Lean parser or
    type checker. Track namespaces and sections so `namespace OMA; theorem
    solution` is recognized, while `namespace Helper; theorem OMA.solution`
    cannot masquerade as the root conclusion. Unrecognized conclusions stay
    undetermined. A positive conclusion still needs a mathematical bridge to
    the candidate hypothesis; a refutation may contain useful manual lemmas.
    """
    namespace: tuple[str, ...] = ()
    scopes: list[tuple[str, ...]] = []
    conclusions = []
    scope_error = False

    def parts(name: str) -> tuple[str, ...]:
        return tuple(part.removeprefix("«").removesuffix("»")
                     for part in re.findall(r"«[^»]*»|[^.]+", name))

    for match in POLARITY_COMMAND_RE.finditer(code):
        scope = match.group("scope")
        if scope == "end":
            if not scopes:
                scope_error = True
            else:
                namespace = scopes.pop()
        elif scope:
            scopes.append(namespace)
            if scope == "namespace":
                name = match.group("scope_name")
                if not name:
                    scope_error = True
                else:
                    path = parts(name)
                    namespace = path[1:] if path[:1] == ("_root_",) else namespace + path
        else:
            if "private" in match.group("modifiers").split():
                continue
            path = parts(match.group("name"))
            full_name = path[1:] if path[:1] == ("_root_",) else namespace + path
            if full_name in (("OMA", "solution"), ("OMA", "disproof")):
                conclusions.append(".".join(full_name))

    if scopes or scope_error:
        polarity, reason = "undetermined", "unbalanced_scope"
    elif len(conclusions) != 1:
        polarity, reason = "undetermined", (
            "multiple_canonical_conclusions" if conclusions else "no_canonical_conclusion")
    elif conclusions[0] == "OMA.solution":
        polarity, reason = "proof", "canonical_solution"
    else:
        polarity, reason = "disproof", "canonical_disproof"
    return {"polarity": polarity, "polarity_reason": reason,
            "conclusion_declarations": conclusions}


def proof_evidence(source: str) -> dict:
    code = strip_noncode(source)
    declarations = DECLARATION_RE.findall(code)
    counts = Counter(TACTIC_RE.findall(code))
    kernel_checks = len(re.findall(r"\bdecide\s*\+\s*kernel\b", code))
    provenance_lines = "\n".join(
        line for line in source.splitlines()
        if re.search(r"\b(?:credit|attribution|copied|reused|adapted|written|proof by)\b", line, re.I)
    )
    return {
        "status": "read",
        **conclusion_polarity(code),
        "declaration_count": len(declarations),
        "declarations_sample": declarations[:16],
        "tactic_occurrences": dict(counts.most_common()),
        "kernel_decide_occurrences": kernel_checks,
        "template_tags": template_tags(code),
        "attribution_mentions_sample": sorted(set(re.findall(r"@([A-Za-z0-9][A-Za-z0-9_-]+)", provenance_lines)))[:12],
    }


def annotate_source(item: dict, evidence: dict[str, dict]) -> None:
    details = evidence[item["target"]]
    polarity = details.get("polarity", "undetermined")
    item.update({
        "polarity": polarity,
        "polarity_status": details["status"],
        "polarity_reason": details.get("polarity_reason", details.get("reason")),
        "reuse_role": {
            "proof": "positive_source_requires_bridge",
            "disproof": "refutation_manual_only",
        }.get(polarity, "unclassified_source"),
    })


def candidate_rank(item: dict) -> tuple:
    """Rank inspected positive sources without inferring any implication."""
    ancestor = item["nearest_proved_ancestor"]
    siblings = item["proved_siblings"]
    same = sum(s["polarity"] == "proof" and s["relation"] == "same_reduction" for s in siblings)
    alternate = sum(s["polarity"] == "proof" and s["relation"] != "same_reduction" for s in siblings)
    sources = ([ancestor] if ancestor else []) + siblings
    if ancestor and ancestor["polarity"] == "disproof":
        # This does not show that every child is false. Keep all sources, but
        # require manual review instead of advertising a positive ancestor.
        bucket, role = 4, "refuted_ancestor_manual_only"
    elif ancestor and ancestor["polarity"] == "proof":
        bucket, role = 0, "positive_ancestor_requires_bridge"
    elif same + alternate:
        bucket, role = 1, "positive_sibling_requires_bridge"
    elif any(s["polarity"] == "undetermined" for s in sources):
        bucket, role = 2, "source_unclassified"
    elif sources:
        bucket, role = 4, "refutation_manual_only"
    else:
        bucket, role = 3, "no_inspected_source"
    item["reuse_class"] = role
    return (bucket, ancestor["steps_above"] if bucket == 0 else 0, -same, -alternate, item["target"])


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
    declared = excluded = selected_declared = related = 0
    arity = Counter()
    source_repo = args.source_repo.rstrip("/")
    with BatchReader(repo) as reader:
        for blob, source in reader.read_many(reductions):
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
                key = lambda p: (proofs[p].size, p)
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

    # Inspect sources before truncating results, so a refutation cannot consume
    # a top slot intended for a positive adapter lead. Both existing byte limits
    # still apply; every skipped source stays explicitly unclassified. Ancestors
    # precede siblings, and smaller sources first improve coverage of the budget.
    evidence, requested, selected_blobs, names_by_sha = {}, {}, [], defaultdict(list)
    ancestor_targets = set()
    for result in candidates if args.limit else []:
        related_sources = result["proved_siblings"][:]
        if result["nearest_proved_ancestor"]:
            related_sources.insert(0, result["nearest_proved_ancestor"])
            ancestor_targets.add(result["nearest_proved_ancestor"]["target"])
        for item in related_sources:
            requested[item["target"]] = proofs[item["target"]]
    budget = args.evidence_budget_bytes
    for target, blob in sorted(requested.items(), key=lambda pair: (
            pair[0] not in ancestor_targets, pair[1].size, pair[0])):
        if blob.sha in names_by_sha:
            names_by_sha[blob.sha].append(target)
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
    inspected = time.perf_counter()
    if args.limit:
        for candidate in candidates:
            sources = candidate["proved_siblings"][:]
            if candidate["nearest_proved_ancestor"]:
                sources.append(candidate["nearest_proved_ancestor"])
            for item in sources:
                annotate_source(item, evidence)
        candidates.sort(key=candidate_rank)
    results = candidates[:args.limit]
    visible_targets = set()
    for rank, result in enumerate(results, 1):
        result["rank"] = rank
        visible_targets.update(s["target"] for s in result["proved_siblings"])
        if result["nearest_proved_ancestor"]:
            visible_targets.add(result["nearest_proved_ancestor"]["target"])
    finished = time.perf_counter()
    return {
        "schema_version": 1,
        "purpose": "source_reuse_leads",
        "eligibility_checked": False,
        "note": "Source files are present in the pinned snapshot. Positive conclusions require a mathematical bridge to each child. Refutations are manual sources only; unread or ambiguous sources are not presumed positive. Relations and tags establish neither implication nor submission eligibility.",
        "snapshot": {"repository": str(repo), "requested_ref": args.ref, "commit": commit,
                     "source_repository": source_repo},
        "filters": {"families": args.family, "limit": args.limit, "max_siblings": args.max_siblings},
        "ranking": "inspected positive ancestor, positive sibling, unclassified source, no inspected source, then refuted-ancestor or refutation-only source; positive ancestor distance, inspected positive sibling counts, target ID; no implication or point estimate",
        "statistics": {
            "proof_files_indexed": len(proofs),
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
            "source_polarities": dict(Counter(v.get("polarity", "undetermined") for v in evidence.values())),
        },
        "evidence_limits": {"per_proof_bytes": args.evidence_max_bytes,
                            "total_proof_bytes": args.evidence_budget_bytes},
        "timing_seconds": {"resolve_ref": round(resolved-start, 4), "tree_index": round(listed-resolved, 4),
                           "reduction_scan": round(parsed-listed, 4), "rank": round(finished-inspected, 4),
                           "proof_evidence": round(inspected-parsed, 4), "total": round(finished-start, 4)},
        "warnings": warnings,
        "results": results,
        "proof_evidence": {target: evidence[target] for target in sorted(visible_targets)},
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
                        help="Total pre-ranking proof-body read budget; 0 disables it (default: 2097152)")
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
