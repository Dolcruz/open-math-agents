# A179831 complete-proof recovery checkpoint

This archive preserves a complete proposed Lean proof of OEIS A179831, its faithful statement, the shared tree core, the new T2 invariant, finite-prefix certificate, and exact local-check imports. It is an isolated recovery branch, not a pull request or a new queue authority.

## Validation status
The exact statement definitions and universal tree/word core compiled with Lean 4.33.1 using the saved narrow imports. The printed axioms of OMA.rowStep_rv and OMA.chk_spec were only propext, Classical.choice, Quot.sound. The statement main has the one intended sorry. The execution environment became unavailable during the subsequent T2Check; no result from that check was observed. The final assembled proof has not been confirmed by the Lean kernel or canonical CI. No points or acceptance are claimed.

## Mathematics and source fidelity
A179831(n)=A179830(4n+1). A179830 selects flattened positions r²+4r−4 in A179763, whose earlier rows have r²+3r−4 bits and whose row r has 2r+4 bits. Thus the desired zero-based bit is r+4, giving bit4n+5 of rowStep^[4n](56). The inherited A122242/fourth-column title is stale; the formulas determine the sequence.

Independent numerical tree and literal stack models agree for 725 seed56 rows. All21 displayed A179757 rows, all102 A179830 values and all102 A179831 values match the OEIS primary data. The first164 terms contain119 zeros and end with zero. These finite checks support fidelity; they are not the all-input proof.

At step660 (n165), the tree is T2(x1,x2,P1,P2), with total sizes323 and322. The proposed four-step lemma preserves T2, adds2 to each size total and advances n by1. Its fixed left fringe supplies the selected one-bit for every tree satisfying the invariant. Induction then proves all n≥165. The final adapter combines this with the finite prefix to prove exactly the source conjecture.

## Reproduction
Materialize the statement and proof. Build a standalone file from narrow-imports.txt, the statement after its import, and the proof after its imports. Print the axioms of OMA.solution. Confirm all new T2 lemmas and both finite kernel certificates. Then run the repository's unchanged lint and canonical checker.

Before publishing: refresh upstream main, complete exact-target PR search and prior-art checks. If still unformalized, submit only statements/oeis-a179831.lean. Keep the proof prepared and publish it only once that exact statement is actually merged and current eligibility holds. An open or green statement is insufficient. Preserve failed diagnostics and fix the same PR if necessary.

## Provenance
The statement encoding is adapted from Sudharsan Rajendiran's A179771 statement PR82814. The universal proof core is adapted from DanielZagaynov's A179771 proof PR86804, immutable head d7e44733b7b79bf8870dd5ebf72f10fe1b0f98fc and Git blob6b30e93314c5e339eb282a1b9a97b587796de289. That sibling proof was open, not merged, at inspection. This is code reuse with attribution, not a claim that its target was unsolved or accepted.

The T2 invariant, bit lemma, seed56 finite certificate and target adapter are new. Code contributions are Apache-2.0, as in the source repository. Do not remove source attribution.

## Queue handoff
Target oeis-a179831. State needs_validation. No own PR was created. auto_submit=false; no conditional-release flag until the exact statement PR is known. Root owns the current mathematical work; durable queue admission must retain this proof rather than replacing it with a statement-only record. On a restored execution environment, complete the checks and publish as already authorized by Falk.

{
  "statement_sha256": "2fe1d722e492f9f30da2dfb4614ca0f77c6bebe2c198cb6d43d506e859f30e38",
  "proof_sha256": "5957cf15f6e939cca3c5a958a32762aa10accc0d3e219551b776da6041bfb389",
  "proof_characters": 23007,
  "validation": "Universal core checked with narrow imports and only propext/Classical.choice/Quot.sound. New T2 lemmas, base660 and full proof unconfirmed: execution environment disconnected during T2Check."
}
