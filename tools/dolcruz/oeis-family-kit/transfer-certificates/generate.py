#!/usr/bin/env python3
"""Generate kernel-checked finite transfer certificates and all-index recurrences.

The input graph still needs a separate faithful bridge to the counting problem.
Python discovers/checks data; Lean's kernel verifies every generated certificate.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


def build(data: dict) -> tuple[str, dict]:
    ns = data.get("namespace", "TransferCertificate")
    if not isinstance(ns, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", ns):
        raise ValueError("namespace must be a plain Lean namespace")
    dim = data["dimension"]
    coeff = data["recurrence_coefficients_ascending"]
    horizon = data["certificate_index"]
    mult = data["multiplicities"]
    integer = lambda x: isinstance(x, int) and not isinstance(x, bool)
    if not integer(dim) or dim < 1:
        raise ValueError("dimension must be positive")
    if not isinstance(coeff, list) or not coeff or not all(map(integer, coeff)):
        raise ValueError("recurrence coefficients must be a nonempty integer list")
    order = len(coeff)
    if not integer(horizon) or horizon < order:
        raise ValueError("certificate_index must be at least the recurrence order")
    if not isinstance(mult, list) or len(mult) != dim or not all(integer(x) and x >= 0 for x in mult):
        raise ValueError("multiplicities must be nonnegative integers, one per state")
    edges = []
    seen = set()
    for edge in data["edges"]:
        if not isinstance(edge, list) or len(edge) != 3 or not all(map(integer, edge)):
            raise ValueError("edges must be integer triples [source, target, weight]")
        i, j, weight = edge
        if not (0 <= i < dim and 0 <= j < dim and weight > 0):
            raise ValueError("edge endpoints must be in range and weights positive")
        if (i, j) in seen:
            raise ValueError("duplicate edge: explicitly sum its weights first")
        seen.add((i, j))
        edges.append((i, j, weight))
    edges.sort()
    vectors = [[1] * dim]
    for _ in range(horizon):
        v = [0] * dim
        for i, j, weight in edges:
            v[i] += weight * vectors[-1][j]
        vectors.append(v)
    start = horizon - order
    for c in range(dim):
        if vectors[horizon][c] != sum(coeff[j] * vectors[start + j][c] for j in range(order)):
            raise ValueError(f"vector recurrence fails at state {c}; scalar prefixes do not certify it")
    totals = [0] + [sum(m * x for m, x in zip(mult, v)) for v in vectors]
    expected = data.get("expected_initial_values")
    if expected is not None:
        if not isinstance(expected, list) or not all(map(integer, expected)) or len(expected) > len(totals):
            raise ValueError("expected_initial_values must be a supported integer prefix")
        if expected != totals[:len(expected)]:
            raise ValueError("expected initial values disagree with the graph")
    edge_cases = "".join(f"  | {i}, {j} => {weight}\n" for i, j, weight in edges)
    vector_rows = ",\n".join("  " + str(v) for v in vectors)
    lean = f'''import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Generated finite weighted-transfer certificate.
It proves the recurrence for this graph. A source-problem counting equivalence
is a separate obligation. No search result is trusted as a proof.
-/
namespace {ns}
open scoped BigOperators

def weight (c d : Fin {dim}) : ℕ :=
  match c.val, d.val with
{edge_cases}  | _, _ => 0

def multiplicities : List ℕ := {mult}
def classMultiplicity (c : Fin {dim}) : ℕ := multiplicities.getD c.val 0

def step (v : Fin {dim} → ℤ) (c : Fin {dim}) : ℤ :=
  ∑ d : Fin {dim}, (weight c d : ℤ) * v d

def vector : ℕ → Fin {dim} → ℤ
  | 0 => fun _ => 1
  | n + 1 => step (vector n)

def total : ℕ → ℤ
  | 0 => 0
  | n + 1 => ∑ c : Fin {dim}, (classMultiplicity c : ℤ) * vector n c

def coefficients : List ℤ := {coeff}
def coefficient (j : Fin {order}) : ℤ := coefficients.getD j.val 0

def vectorTable : List (List ℤ) := [
{vector_rows}
]
def certificateVector (n : ℕ) (c : Fin {dim}) : ℤ :=
  (vectorTable.getD n []).getD c.val 0

def certificate_initial : ∀ c : Fin {dim},
    vector 0 c = certificateVector 0 c := by decide +kernel

def certificate_steps : ∀ n : Fin {horizon}, ∀ c : Fin {dim},
    certificateVector (n.val + 1) c = step (certificateVector n.val) c := by
  decide +kernel

def certificate_recurrence : ∀ c : Fin {dim},
    certificateVector {horizon} c =
      ∑ j : Fin {order}, coefficient j * certificateVector ({start} + j.val) c := by
  decide +kernel

theorem vector_eq_certificate (n : ℕ) (hn : n ≤ {horizon}) :
    vector n = certificateVector n := by
  induction n with
  | zero => funext c; exact certificate_initial c
  | succ n ih =>
    funext c
    rw [vector, ih (by omega)]
    exact (certificate_steps ⟨n, by omega⟩ c).symm

theorem step_sum {{r : ℕ}} (b : Fin r → ℤ) (u : Fin r → Fin {dim} → ℤ) :
    step (fun c => ∑ j : Fin r, b j * u j c) =
      fun c => ∑ j : Fin r, b j * step (u j) c := by
  funext c
  simp only [step, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem vector_recurrence_base :
    vector {horizon} =
      fun c => ∑ j : Fin {order}, coefficient j * vector ({start} + j.val) c := by
  funext c
  rw [vector_eq_certificate {horizon} (by omega), certificate_recurrence]
  apply Finset.sum_congr rfl
  intro j _
  rw [vector_eq_certificate ({start} + j.val) (by omega)]

theorem vector_recurrence (n : ℕ) :
    vector (n + {horizon}) =
      fun c => ∑ j : Fin {order}, coefficient j * vector (n + {start} + j.val) c := by
  induction n with
  | zero => simpa using vector_recurrence_base
  | succ n ih =>
    simp only [Nat.succ_add]
    change step (vector (n + {horizon})) =
      fun c => ∑ j : Fin {order}, coefficient j * step (vector (n + {start} + j.val)) c
    rw [ih, step_sum]

theorem total_recurrence_shift (n : ℕ) :
    total (n + {horizon + 1}) =
      ∑ j : Fin {order}, coefficient j * total (n + {start + 1} + j.val) := by
  have hleft : n + {horizon + 1} = (n + {horizon}) + 1 := by omega
  have hright : ∀ j : Fin {order},
      n + {start + 1} + j.val = (n + {start} + j.val) + 1 := by omega
  rw [hleft]
  simp only [total, hright]
  rw [vector_recurrence]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem total_recurrence (n : ℕ) (hn : {horizon + 1} ≤ n) :
    total n = ∑ j : Fin {order}, coefficient j * total (n - {order} + j.val) := by
  have h := total_recurrence_shift (n - {horizon + 1})
  simpa only [show n - {horizon + 1} + {horizon + 1} = n by omega,
    show n - {horizon + 1} + {start + 1} = n - {order} by omega] using h

def initialValues : List ℤ := {totals}
def certificateTotal (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    ∑ c : Fin {dim}, (classMultiplicity c : ℤ) * certificateVector (n - 1) c

def certificate_totals : ∀ n : Fin {horizon + 2},
    certificateTotal n.val = initialValues.getD n.val 0 := by decide +kernel

theorem total_initial (n : Fin {horizon + 2}) :
    total n.val = initialValues.getD n.val 0 := by
  have heq : ∀ k : ℕ, k ≤ {horizon + 1} → total k = certificateTotal k := by
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      simp only [total, certificateTotal, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [vector_eq_certificate k (by omega)]
  rw [heq n.val (by omega)]
  exact certificate_totals n

end {ns}
'''
    # Keep generated declarations suitable for the public proof linter: it
    # permits these numeric options only when scoped to one declaration.
    lean = re.sub(r"(?m)^(def |theorem )",
                  "set_option maxRecDepth 100000 in\n"
                  "set_option maxHeartbeats 0 in\n" + r"\1", lean)
    certificate = {
        "format": "finite-transfer-certificate-v1",
        "namespace": ns,
        "dimension": dim,
        "edge_count": len(edges),
        "certificate_index": horizon,
        "order": order,
        "vector_start": start,
        "recurrence_coefficients_ascending": coeff,
        "multiplicities": mult,
        "vector_table": vectors,
        "initial_values": totals,
        "lean_sha256": hashlib.sha256(lean.encode()).hexdigest(),
        "kernel_checked": False,
        "source_problem_bridge_required": True,
    }
    return lean, certificate


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--certificate", type=Path)
    args = parser.parse_args()
    lean, certificate = build(json.loads(args.input.read_text()))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(lean)
    cert_path = args.certificate or args.output.with_suffix(".certificate.json")
    cert_path.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps({"lean": str(args.output), "certificate": str(cert_path),
                      "sha256": certificate["lean_sha256"], "kernel_checked": False}))


if __name__ == "__main__":
    main()
