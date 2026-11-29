#!/usr/bin/env python3
"""Exact reverse certificates for maximal-depth digit-sum division.
Finite data + a separately proved scaling invariant cover all input sizes.
Architecture inspired by jleguina's accepted A204624 proof, PR73125:
a finite transition certificate is extended by induction. No code is copied.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path

def digit_sum(n: int, base: int = 10) -> int:
    total = 0
    while n:
        total, n = total + n % base, n // base
    return total

def digit_length(n: int, base: int = 10) -> int:
    result = 0
    while n:
        result, n = result + 1, n // base
    return result

def chain(n: int, base: int = 10) -> list[int]:
    result = [n]
    while (s := digit_sum(n, base)) > 1 and n % s == 0:
        n //= s
        result.append(n)
    return result

def next_layer(layer: list[int], width: int, base: int = 10) -> list[int]:
    """Every legal predecessor of exactly width digits; multiplier bound exact."""
    return sorted({
        n for m in layer for s in range(2, (base - 1) * width + 1)
        if digit_sum(n := m * s, base) == s
        and digit_length(n, base) == width
    })

def make_certificate(base: int = 10, root_width: int = 2,
                     root_sum: int = 10, stable_depth: int = 6) -> dict:
    roots = [n for n in range(base ** (root_width - 1), base ** root_width)
             if digit_sum(n, base) == root_sum and n % root_sum != 0]
    layers = [roots]
    for depth in range(1, stable_depth + 1):
        layers.append(next_layer(layers[-1], root_width + depth, base))
    fixed_width = root_width + stable_depth
    stable = layers[-1]
    successors = next_layer(stable, fixed_width + 1, base)
    if successors != [base * n for n in stable]:
        raise ValueError("No exact scaling closure at the requested depth")
    primitive, terms = [], set()
    for depth, layer in enumerate(layers):
        if not depth:
            continue
        for n in layer:
            trajectory = chain(n, base)
            assert len(trajectory) == depth + 1
            assert trajectory[-1] in roots
            assert digit_length(n, base) == depth + root_width
            if n % base or n // base not in terms:
                primitive.append(n)
        terms.update(layer)
    primitive.sort()
    return {
        "schema": 1, "base": base, "root_width": root_width, "root_sum": root_sum,
        "stable_depth": stable_depth, "stable_width": fixed_width,
        "layers": layers, "layer_sizes": [len(x) for x in layers],
        "stable_transition_rows": [
            {"child": a, "multipliers": [
                s for s in range(2, (base-1)*(fixed_width+1)+1)
                if digit_sum(a*s, base) == s
                and digit_length(a*s, base) == fixed_width+1]}
            for a in stable],
        "stable_successors": successors,
        "primitive_terms": primitive,
        "last_two_primitive_terms": primitive[-2:],
        "largest_primitive_chains": [chain(n, base) for n in primitive[-2:]],
        "interpretation": "Exact fixed-width layers, not stripped-zero states. "
            "Finite complete reverse transitions use s <= (base-1)*target_width. "
            "General digit/chain lemmas are needed to lift the scaling certificate "
            "to arbitrarily many digits."
    }

def lean_list(values: list[int]) -> str:
    return "[" + ",\n  ".join(
        ", ".join(map(str, values[i:i+10])) for i in range(0, len(values), 10)
    ) + "]"

def emit_lean(cert: dict) -> str:
    if (cert["base"], cert["root_width"], cert["root_sum"], cert["stable_depth"]) != (10, 2, 10, 6):
        raise ValueError("Lean data specialization currently targets A389364")
    lines = ["/- Generated exact finite data. -/", "namespace A389364Proof", ""]
    for d, layer in enumerate(cert["layers"]):
        lines.append(f"def layer{d} : List ℕ := {lean_list(layer)}\n")
    lines.extend(["def layer : ℕ → List ℕ",
                  *[f"  | {d} => layer{d}" for d in range(len(cert["layers"]))],
                  "  | _ => []", "", "end A389364Proof", ""])
    return "\n".join(lines)

def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--base", type=int, default=10)
    p.add_argument("--root-width", type=int, default=2)
    p.add_argument("--root-sum", type=int, default=10)
    p.add_argument("--stable-depth", type=int, default=6)
    a = p.parse_args()
    if a.base < 2 or a.root_width < 1 or a.root_sum < 2 or a.stable_depth < 1:
        raise ValueError("base>=2, root_width>=1, root_sum>=2, stable_depth>=1 required")
    cert = make_certificate(a.base, a.root_width, a.root_sum, a.stable_depth)
    a.output.mkdir(parents=True, exist_ok=True)
    encoded = (json.dumps(cert, indent=2) + "\n").encode()
    (a.output/"certificate.json").write_bytes(encoded)
    if (a.base,a.root_width,a.root_sum,a.stable_depth)==(10,2,10,6):
        assert cert["last_two_primitive_terms"] == [9723402,74401740]
        (a.output/"A389364Tables.lean").write_text(emit_lean(cert))
    print(json.dumps({"layer_sizes":cert["layer_sizes"],
                      "primitive_count":len(cert["primitive_terms"]),
                      "last_two":cert["last_two_primitive_terms"],
                      "sha256":hashlib.sha256(encoded).hexdigest()}))
if __name__ == "__main__":
    main()
