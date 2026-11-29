#!/usr/bin/env python3
"""Emit a Lean certificate refuting a proposed power-quotient minimum.

The Python search/certificate check is untrusted. The generated Lean file checks
the integer identity and inequalities again in the kernel using `norm_num`.
No factoring result, CRT solver, exhaustive bound, or primality oracle is trusted.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


def natural(value: object, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError(f"{name} must be a nonnegative integer")
    return value


def validate(record: dict) -> dict:
    exponent = natural(record["exponent"], "exponent")
    n = natural(record["n"], "n")
    witness = natural(record["witness"], "witness")
    degree = natural(record.get("prediction_degree", 3), "prediction_degree")
    if exponent == 0 or n <= 1:
        raise ValueError("the certificate requires exponent > 0 and n > 1")
    denominator = n**exponent + 1
    numerator = witness**exponent + 1
    quotient, remainder = divmod(numerator, denominator)
    if remainder or quotient <= 1:
        raise ValueError("witness does not give an integer quotient greater than one")
    if not witness < n**degree:
        raise ValueError("witness does not improve the predicted minimum")
    return {
        "exponent": exponent,
        "n": n,
        "witness": witness,
        "prediction_degree": degree,
        "quotient": quotient,
        "denominator": denominator,
        "numerator": numerator,
        "predicted_minimum": n**degree,
    }


def emit(record: dict, namespace: str) -> tuple[str, dict]:
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", namespace):
        raise ValueError("namespace must be a simple capitalized Lean identifier")
    c = validate(record)
    k, n, m, q, d = (c[key] for key in
        ("exponent", "n", "witness", "quotient", "prediction_degree"))
    core = Path(__file__).with_name("PowerQuotient.lean").read_text()
    source = core + f"""

namespace {namespace}

theorem exact_identity : ({m} : ℕ) ^ {k} + 1 =
    {q} * (({n} : ℕ) ^ {k} + 1) := by norm_num

theorem smaller_admissible_input :
    PowerQuotientCertificate.leastInput {k} {n} ≤ {m} := by
  exact PowerQuotientCertificate.witness_le {k} {n} {m} {q}
    (by norm_num) exact_identity

theorem refutation :
    ¬ (∀ t : ℕ, 1 < t →
      PowerQuotientCertificate.leastInput {k} t = t ^ {d}) := by
  exact PowerQuotientCertificate.refutes_universal_formula
    {k} {n} {m} {q} (fun t => t ^ {d})
    (by norm_num) (by norm_num) exact_identity (by norm_num)

end {namespace}
"""
    c["lean_sha256"] = hashlib.sha256(source.encode()).hexdigest()
    c["validation"] = "generated; requires Lean kernel check"
    return source, c


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--namespace", default="GeneratedPowerQuotient")
    args = parser.parse_args()
    record = json.loads(args.certificate.read_text())
    source, checked = emit(record, args.namespace)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(source)
    args.output.with_suffix(".certificate.json").write_text(
        json.dumps(checked, indent=2) + "\n")


if __name__ == "__main__":
    main()
