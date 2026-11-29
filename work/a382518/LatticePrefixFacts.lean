import LatticePrefix
import LatticeCertificateAgreement

namespace OMA.LatticeGadget

theorem prefix_even_ne_three {n : ℕ} (hn : n ≤ 882) (he : n % 2 = 0) :
    tableValue prefixTable n ≠ 3 := by
  have hmem : n ∈ List.range 883 := by
    rw [List.mem_range]
    omega
  have h := List.all_eq_true.mp prefix_even_not_three n hmem
  simpa [he, tableValue] using h

theorem prefix_sixty_one : tableValue prefixTable 61 = 1 := by decide +kernel

theorem prefix_rows {n : ℕ} (hn : n ≤ 882) :
    (isNorm n →
      0 < tableValue prefixTable n ∧
      ¬ blocked (tableValue prefixTable) n (tableValue prefixTable n) ∧
      ∀ b, 0 < b → b < tableValue prefixTable n → blocked (tableValue prefixTable) n b) ∧
    (¬ isNorm n → tableValue prefixTable n = 0) := by
  apply certificateCheck_sound prefix_certificate
  omega

theorem prefix_agrees {f : ℕ → ℕ} (hf : IsGreedy f) {n : ℕ} (hn : n ≤ 882) :
    f n = prefixTable n := by
  simpa [tableValue] using
    (certificate_agrees prefix_certificate hf n (by omega : n < 883))

#print axioms prefix_agrees
#print axioms prefix_rows
#print axioms prefix_even_ne_three

end OMA.LatticeGadget
