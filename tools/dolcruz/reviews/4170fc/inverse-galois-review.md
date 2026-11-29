# Inverse Galois adapter review

The generic finite_galois_quotient bridge is mathematically valid with the stated IsAlgClosed M and Normal K M assumptions. The closed-subgroup step uses IntermediateField.fixingSubgroup_isClosed from Mathlib.FieldTheory.KrullTopology, whose only extra hypothesis is FiniteDimensional K E. It does not use the similarly named InfiniteGalois.fixingSubgroup_isClosed theorem requiring an ambient IsGalois instance.

The map is restriction from Aut_K(M) to Aut_K(E), followed by conjugation through L ≃ₐ[K] E and the given G ≃* Aut_K(L). Normality of E is transported from the finite Galois L/K. Normality of M guarantees restriction is surjective. The transported equivalence is injective, so the composite kernel is precisely E.fixingSubgroup, which is open and closed because E/K is finite.

The canonical H2 has G = FundamentalGroup(U,b) / N, where N.Normal supplies the quotient group and N.FiniteIndex supplies Finite G. Fintype.ofFinite supplies the Fintype needed by StrategyBPart1c.realize_complex. The noncommutative and nonprojective hypotheses may be ignored: the accepted core realizes all finite groups. Specializing M to AlgebraicClosure (RatFunc ℂ) gives the exact Field.absoluteGaloisGroup, including its derived Krull topology by definitional reduction.

Suggested final wrapper (subject to canonical compilation):
```lean
theorem OMA.solution :
    OMA.R_InverseGalois_inverse_galois_problem_variants_complex_rational_functions_R1.H2 := by
  classical
  intro n N hN hFiniteIndex _ _
  letI : Fintype (_ ⧸ N) := Fintype.ofFinite _
  exact OMA.InverseGaloisQuotient.finite_galois_quotient
    (K := RatFunc ℂ) (M := AlgebraicClosure (RatFunc ℂ))
    (StrategyBPart1c.realize_complex (_ ⧸ N))
```

The canonical first import must be OMAReductions.R_InverseGalois_inverse_galois_problem_variants_complex_rational_functions_R1. Remove the standalone #print axioms command from the submitted file. Keep it in a separate audit harness if needed.

Accepted source provenance:
- Author: @jaredwilder.
- PR: https://github.com/lefttosolve2/open-math-agents/pull/39211
- Merged at 2026-11-28T20:59:14Z.
- Adding commit: 25c53fa8e7304a869bad026ea724582ba2ced896.
- Source path: proofs/InverseGalois.inverse_galois_problem.variants.complex_rational_functions.lean.
- Complete source Git blob: ed28f04c33e18a27cdd44f65f1333cf5c7a00ace.
- Local accepted-source.lean hashes to that exact Git blob.
- Extract from after its initial import through end StrategyBPart1c, immediately before namespace StrategyBPart2.
- The full prefix including the original import and trailing newline is 218830 UTF-8 bytes / 4296 newline characters, SHA256 ddc9e3dcf673446bd70e1c03b80d975d093dec85cdbe4b6eaee67291507906c1.
- StrategyBPart1a, StrategyBPart1b and StrategyBPart1c have no namespace-name intersection with the canonical reduction.
- This prefix contains no sorry, admit, axiom, native_decide or other searched forbidden command tokens. Its only occurrence of InverseGalois. is in the descriptive module comment. It does not invoke the upstream sorry-backed theorem.
- Preserve its explanatory comments and credit the original core. The new code in this submission formalizes the standard finite-extension-to-closed-quotient adapter; do not present the reused inverse Galois theorem as ours.
- StrategyBPart2 is unnecessary: that section transfers the complex result to arbitrary algebraically closed characteristic-zero base fields.

This is a source and mathematical review, not a claim that the entire ~219 KB assembled canonical submission was compiled locally. Root is compiling the helper and deciding final verification.

