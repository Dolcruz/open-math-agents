# A186564 proof checkpoint after workspace loss

This is a recovery checkpoint, not a complete solution and not an upstream proof submission.

The execution environment became unavailable on 2026-11-29. These files were reconstructed from tool-call history and retained theorem interfaces. The exact original on-disk hashes were not available. All reconstructed source must be byte/hash compared if scratch returns and run through Lean again before submission.

## Components

A186564LumpingCore.lean reconstructs the most recent tested source of FiniteClassCount.sum_by_class, A186564Lumping.continuations_eq_qvec, and A186564Lumping.count_of_cert. The combined check completed exit 0 with only propext, Classical.choice, and Quot.sound. Its imported simp simprocs also printed nonfatal PANIC diagnostics; a clean combined replay remains advisable.

A186564VerticalDefs.lean and A186564VerticalCodecCore.lean reconstruct the most recent tested source. The audit for top_pairCode, bottom_pairCode, and pair_good reported exactly propext, Classical.choice, and Quot.sound. These files give the bijection between a triple plus a next row and a base-81 code, and prove top/bottom extraction agrees with the base-27 triple code.

A186564EncodedCountsCore.lean was written but NEVER checked before environment loss. Do not mark it validated. The next planned edit was to replace its row-count forward simpa with the direct proof:
  refine ⟨(hE t d).mpr ⟨ht, hd.1⟩, top_pairCode t d, ?_⟩
  rwa [bottom_pairCode]
That edit failed when the environment stopped, so the saved file retains the original unchecked text.

assemble_lean_check.py is reconstructed from its exact tool-call text. It combines core files and removes audit commands from inputs. It is an assembly helper, not a mathematical verification tool.

The quotient adjacency was regenerated independently by the scout in host-independent V8 from the original enumeration algorithm. It matches all 32 class multiplicities and 60 edges. The JSON regenerates the 14 vectors with qvec0=1, checks the order-7 vector recurrence at index13, and records the scalar totals. These are computational data; Lean must check the regenerated proof again.

## Original completed algebra interfaces

Original files A186564GF.lean, A186564Quotient.lean, and assembled A186564Algebra.lean all passed the Lean kernel before environment loss. Their complete bytes were no longer in this agent's context after compaction. Reconstruction templates and exact interfaces are supplied separately rather than mislabeled as byte-identical frozen sources.

A186564Quotient.weight : Fin32 → Fin32 → Nat is the sparse adjacency in the TSV.
classMultiplicity c is multiplicities.getD c.val 0.
qstep v c = sum d, (weight c d : Int) * v d.
qvec 0 = 1; qvec(n+1)=qstep(qvec n).
totalA 0 = 0; totalA(n+1)=sum c,(classMultiplicity c:Int)*qvec n c.

The crucial vector identity is
  qvec13 = -2*qvec6+2*qvec7+2*qvec8-4*qvec9+2*qvec10-qvec11+2*qvec12.
Linearity transports this to every later vector.

totalA_initial_values:
  12122,2617,4807,11557,21007,23389,27391,33445,44263,68269,104335,154693,256359
for indices1..13.

totalA_rec (n)(14≤n):
  totalA n = 2*totalA(n-1)-totalA(n-2)+2*totalA(n-3)-4*totalA(n-4)
           +2*totalA(n-5)+2*totalA(n-6)-2*totalA(n-7).

A186564GF.gf_of_recurrence (a:Nat→Nat) takes these thirteen initial values and the same integer recurrence, and proves the exact canonical generating function. Write
  F = PowerSeries.mk (fun n => if n=0 then (0:Rat) else (a n:Rat)).
Then
  F * ((1-X)*(1-X-2*X^3+2*X^4-2*X^6)) =
  X*(12122-21627*X+11695*X^2-19684*X^3+45954*X^4-30458*X^5
     -31744*X^6+15662*X^7+14520*X^8-3552*X^9-10944*X^10+16928*X^12).

Proof route: ext coefficients. Expand denominator to coefficients
  [1,-2,1,-2,4,-2,-2,2].
Use PowerSeries.coeff_X_pow_mul' (or the previously proved helper) to turn multiplication into shifted sequence coefficients. Check n<14 by interval_cases and initial values; for n≥14 use the recurrence cast from Int to Rat. The simp list must include PowerSeries.coeff_X_pow. A prior bug omitted this and left coefficient-of-X goals.

A186564Algebra.complete_of_count (a:Nat→Nat)
  (hcount:∀n,1≤n→(a n:Int)=A186564Quotient.totalA n)
proves the canonical conjunction: all-n recurrence AND the exact generating function above. The proof rewrites hcount for n and n-1..n-7, derives initial natural values by exact_mod_cast, and invokes gf_of_recurrence.

The canonical a0 differs from totalA0; only positive-index count equality is required, and the generating function explicitly sets coefficient0 to0.

## Remaining mathematical bridge

Root's TripleWindow and A186564Bridge components prove
  (a(n+1):Int)=sum t, if hGood t then continuations nextOK n t else0.
Root's triple codec is high-first base27 columns, little-first base3 rows. Vertical codec is high-first base81 columns, little-first base3 rows. The C++ local quad prefix data was low-first and MUST be converted by reverse3 before matching qok:
  (s%27)*729+((s//27)%27)*27+s//729.

Need fully checked finite strip/edge enumeration, semantic agreement of vertical validity with hGood t∧nextOK t d, and exact initial/row class-cardinality certificates. Lumping.count_of_cert then proves hcount and Algebra.complete_of_count finishes the original root. None of these unresolved obligations may be replaced by computational assumptions.

For vertical semantics, prove vok(6561*a+81*b+c) is commutation of codeMat(a%27,b%27,c%27) and codeMat(a/3,b/3,c/3), via transposition and qok_codes. The five vertical windows of code x are x/81^(4-j)%81^3 for j:Fin5. The four horizontal extension checks use the same prefix plus x/81^(3-j)%81 for j:Fin4.

## Provenance and publication constraints

Same-project GF coefficient technique was adapted from the b491 A320494 proof with attribution. Relevant public checkpoint identified by root: c135178bda53e5c32b70fd552200b628c952de26 in Dolcruz/open-math-agents. Transfer-linearity template: a43 oeis-family-kit/recurrences/TransferCertificate.lean.

No sorry, axiom, native_decide, unsafe, or incomplete proof is acceptable in an upstream solution. Strip all audit #commands and comply with current join.txt before publication. Recheck exact source, eligibility, and competing PRs. This branch claims no accepted solve, points, or complete formal proof.
