import LatticeCertificate

namespace OMA.LatticeGadget

/-- A checked finite certificate agrees with every exact greedy coloring. -/
theorem certificate_agrees {table : ℕ → ℕ}
    {witnesses : ℕ → ℕ → Point × Point} {bound : ℕ}
    (hc : certificateCheck table witnesses bound = true)
    {f : ℕ → ℕ} (hf : IsGreedy f) :
    ∀ n, n < bound → f n = tableValue table n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hr := certificateCheck_sound hc hn
    have hfg : ∀ m < n, f m = tableValue table m := by
      intro m hm
      exact ih m hm (hm.trans hn)
    have hequiv (b : ℕ) :
        blocked f n b ↔ blocked (tableValue table) n b :=
      blocked_congr hfg
    by_cases hnorm : isNorm n
    · obtain ⟨hfp, hfn, hfmin⟩ := (hf n).1 hnorm
      obtain ⟨hgp, hgn, hgmin⟩ := hr.1 hnorm
      apply Nat.le_antisymm
      · by_contra hle
        have hlt : tableValue table n < f n := by omega
        exact hgn ((hequiv (tableValue table n)).mp
          (hfmin (tableValue table n) hgp hlt))
      · by_contra hle
        have hlt : f n < tableValue table n := by omega
        exact hfn ((hequiv (f n)).mpr (hgmin (f n) hfp hlt))
    · exact ((hf n).2 hnorm).trans (hr.2 hnorm).symm

#print axioms certificate_agrees

end OMA.LatticeGadget
