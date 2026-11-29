#!/usr/bin/env python3
"""Validate a finite team schedule and emit a standalone kernel-checked Lean target.

Input is an odd square matrix over {0,1,2}: 0 means resting and 1/2 are teams.
The Python validation is a search aid only. The emitted theorem uses Lean's
ordinary `decide`, so all row and pair counts are rechecked by the Lean kernel.
"""

import argparse
import json
import re
from pathlib import Path


def validate(matrix):
    size = len(matrix)
    if size < 3 or size % 2 != 1:
        raise ValueError("Expected an odd number of players, at least three")
    n = (size - 1) // 2
    if any(len(row) != size for row in matrix):
        raise ValueError("The schedule must be square")
    for index, row in enumerate(matrix):
        if any(type(x) is not int or x not in (0, 1, 2) for x in row):
            raise ValueError(f"Match {index} has a label outside {{0,1,2}}")
        if [row.count(t) for t in range(3)] != [1, n, n]:
            raise ValueError(f"Match {index} does not have one rest and equal teams")
    for p in range(size):
        for q in range(p):
            together = sum(row[p] != 0 and row[p] == row[q] for row in matrix)
            against = sum(row[p] != 0 and row[q] != 0 and row[p] != row[q]
                          for row in matrix)
            if (together, against) != (n - 1, n):
                raise ValueError(f"Pair {p},{q} has counts {together},{against}")
    return n


def emit(matrix, namespace):
    n = validate(matrix)
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", namespace):
        raise ValueError("Invalid Lean namespace")
    template = Path(__file__).with_name("BalancedTournament.lean").read_text()
    preamble = template.split("/-- Label the nine players", 1)[0]
    preamble = preamble.replace("namespace BalancedTournament", "namespace " + namespace)
    lines = [preamble.rstrip(), "", f"def certificate : Schedule {n} := fun round player =>",
             "  match round.val, player.val with"]
    for r, row in enumerate(matrix):
        for p, team in enumerate(row):
            lines.append(f"  | {r}, {p} => {team}")
    lines.extend(["  | _, _ => 0", "", "set_option maxRecDepth 8192 in",
                  "set_option maxHeartbeats 2000000 in",
                  "theorem certificate_balanced : Balanced certificate := by",
                  "  unfold Balanced", "  decide", "",
                  f"theorem certified_existence : ExistsBalanced {n} :=",
                  "  ⟨certificate, certificate_balanced⟩", "", f"end {namespace}", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--namespace", default="FiniteBalancedCertificate")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    matrix = data["schedule"] if isinstance(data, dict) else data
    text = emit(matrix, args.namespace)
    args.output.write_text(text)
    print(json.dumps({"players": len(matrix), "team_size": (len(matrix)-1)//2,
                      "matches": len(matrix), "validated_pairs": len(matrix)*(len(matrix)-1)//2,
                      "output": str(args.output)}))


if __name__ == "__main__":
    main()
