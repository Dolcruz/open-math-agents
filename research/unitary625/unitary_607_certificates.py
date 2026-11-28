"""Generate Lucas certificates for the prime divisors of 65537^16+1."""

from functools import cache
from math import prod
from pathlib import Path
from sympy import primitive_root
from unitary625_small import checked_factors


FACTORS = (4365089, 58689313, 38899171806337, 731762088686190817,
           7941317009635833532183463618657)


def generate():
    assert 2 * prod(FACTORS) == 65537**16 + 1
    certs = []

    @cache
    def certify(p):
        if p < 5000:
            return "by norm_num1"
        factors = checked_factors(p - 1)
        roots = [certify(q) for q in factors]
        base = int(primitive_root(p))
        assert pow(base, p - 1, p) == 1
        assert all(pow(base, (p-1)//q, p) != 1 for q in factors)
        pairs = ", ".join(f"({q}, {e})" for q, e in factors.items())
        cases = " | ".join("rfl" for _ in factors)
        individual = "\n".join(f"    · exact {r}" for r in roots)
        checks = []
        for q in factors:
            e = (p-1)//q
            residue = pow(base,e,p)
            checks.append(f"    · exact powerNe (k := {e.bit_length()}) (v := {residue}) (by decide) (by decide) (by decide)")
        checks = "\n".join(checks)
        certs.append(f"""theorem prime_{p} : Nat.Prime {p} := by
  apply lucasList (a := {base}) [{pairs}] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with {cases}
{individual}
  · exact power_cert (k := {(p-1).bit_length()}) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with {cases}
{checks}
""")
        return f"prime_{p}"

    for q in FACTORS:
        certify(q)
    header = """import Unitary607Modular
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace Unitary607Primes
open Unitary607Modular
set_option maxRecDepth 2048

private lemma powerNe {m a k e v : ℕ} (hk : e < 2^k) (hv : power m a k e = v)
    (hn : (v : ZMod m) ≠ 1) : (a : ZMod m)^e ≠ 1 := by
  rwa [power_cert hk hv]

private lemma lucasList {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hp : ∀ f ∈ fs, Nat.Prime f.1) (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hb : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ha
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp (hq.dvd_of_dvd_pow hd)
  simpa only [eq] using hb f hf

"""
    return header + "\n".join(certs) + "\nend Unitary607Primes\n"


if __name__ == "__main__":
    Path("Unitary607Primes.lean").write_text(generate(), encoding="utf-8")
