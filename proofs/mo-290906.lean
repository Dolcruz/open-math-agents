import OMAStatements.S_mo_290906

/-!
Disproof of mo-290906. For `n : ℕ` let `G = Fin (n+2) × Fin (n+2)` and let `𝒜` consist of the
sets `Y s l = G minus {(s, 0), ..., (s, l)}` (the first `l + 1` cells of column `s` removed), so
`|𝒜| ≤ (n+2)^2`. If `Y s' l' ⊊ Y s l` then `s' = s`, since `(s, 0) ∉ Y s l` while
`(s, 0) ∈ Y s' l'` for `s' ≠ s`; so every `a` outside column `s` lies in
every member of `𝒜_{Y s l}`, which is nonempty when `l + 1 < n + 2`. Hence
`|F(a, ·)| ≥ (n+1)^2` and `|F(a, ·)| / |𝒜| ≥ ((n+1)/(n+2))^2`, which exceeds any `C < 1`.
-/

namespace OMA.D_mo_290906

open OMA.S_mo_290906

/-- All cells of the `(n+2) × (n+2)` grid except the first `l + 1` cells of column `s`. -/
def Y (n : ℕ) (s l : Fin (n + 2)) : Finset (Fin (n + 2) × Fin (n + 2)) :=
  Finset.univ.filter (fun p => p.1 ≠ s ∨ l.val < p.2.val)

/-- The family `{Y s l}`, of size `(n+2)^2`. -/
def fam (n : ℕ) : Finset (Finset (Fin (n + 2) × Fin (n + 2))) :=
  Finset.univ.image (fun q : Fin (n + 2) × Fin (n + 2) => Y n q.1 q.2)

lemma mem_Y {n : ℕ} {s l : Fin (n + 2)} {p : Fin (n + 2) × Fin (n + 2)} :
    p ∈ Y n s l ↔ (p.1 ≠ s ∨ l.val < p.2.val) := by
  simp [Y]

lemma col_eq {n : ℕ} {s l s' l' : Fin (n + 2)} (h : Y n s' l' ⊆ Y n s l) : s' = s := by
  by_contra hne
  have h1 : ((s, (0 : Fin (n + 2))) : Fin (n + 2) × Fin (n + 2)) ∈ Y n s' l' :=
    mem_Y.2 (Or.inl (Ne.symm hne))
  have h2 := mem_Y.1 (h h1)
  rcases h2 with h2 | h2
  · exact h2 rfl
  · simp at h2

lemma Y_inj {n : ℕ} {s l s' l' : Fin (n + 2)} (h : Y n s l = Y n s' l') : s = s' ∧ l = l' := by
  have hs : s' = s := col_eq (le_of_eq h.symm)
  subst hs
  refine ⟨rfl, ?_⟩
  have e1 : ¬ l.val < l'.val := by
    intro hlt
    have hm : ((s', l') : Fin (n + 2) × Fin (n + 2)) ∈ Y n s' l := mem_Y.2 (Or.inr hlt)
    rw [h] at hm
    rcases mem_Y.1 hm with h' | h'
    · exact h' rfl
    · exact lt_irrefl _ h'
  have e2 : ¬ l'.val < l.val := by
    intro hlt
    have hm : ((s', l) : Fin (n + 2) × Fin (n + 2)) ∈ Y n s' l' := mem_Y.2 (Or.inr hlt)
    rw [← h] at hm
    rcases mem_Y.1 hm with h' | h'
    · exact h' rfl
    · exact lt_irrefl _ h'
  exact Fin.ext (by omega)

lemma Y_ssubset {n : ℕ} (s : Fin (n + 2)) (l : Fin (n + 2)) (hl : l.val + 1 < n + 2) :
    Y n s ⟨l.val + 1, hl⟩ ⊂ Y n s l := by
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(s, ⟨l.val + 1, hl⟩), ?_, ?_⟩
    · exact mem_Y.2 (Or.inr (by simp))
    · intro hm
      rcases mem_Y.1 hm with h | h
      · exact h rfl
      · simp at h
  · intro p hp
    rcases mem_Y.1 hp with h | h
    · exact mem_Y.2 (Or.inl h)
    · exact mem_Y.2 (Or.inr (by simp at h; omega))

lemma mem_fam {n : ℕ} {X : Finset (Fin (n + 2) × Fin (n + 2))} :
    X ∈ fam n ↔ ∃ s l, Y n s l = X := by
  simp [fam]

lemma mem_below {G : Type} [DecidableEq G] {A : Finset (Finset G)} {Y X : Finset G} :
    X ∈ below A Y ↔ X ∈ A ∧ X ⊂ Y := by
  unfold below; rw [Finset.mem_filter]

lemma mem_maxBelow {G : Type} [DecidableEq G] {A : Finset (Finset G)} {Y X : Finset G} :
    X ∈ maxBelow A Y ↔ X ∈ below A Y ∧ ∀ Z ∈ below A Y, ¬ X ⊂ Z := by
  unfold maxBelow; rw [Finset.mem_filter]

lemma mem_fullSet {G : Type} [DecidableEq G] {A : Finset (Finset G)} {a : G} {Y : Finset G} :
    Y ∈ fullSet A a ↔ Y ∈ A ∧ (maxBelow A Y).Nonempty ∧ ∀ X ∈ maxBelow A Y, a ∈ X := by
  unfold fullSet; rw [Finset.mem_filter]

lemma full {n : ℕ} (a : Fin (n + 2) × Fin (n + 2)) (s l : Fin (n + 2)) (hs : s ≠ a.1)
    (hl : l.val + 1 < n + 2) : Y n s l ∈ fullSet (fam n) a := by
  refine mem_fullSet.2 ⟨mem_fam.2 ⟨s, l, rfl⟩, ?_, ?_⟩
  · have hne : (below (fam n) (Y n s l)).Nonempty :=
      ⟨Y n s ⟨l.val + 1, hl⟩, mem_below.2 ⟨mem_fam.2 ⟨s, _, rfl⟩, Y_ssubset s l hl⟩⟩
    obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image _ Finset.card hne
    refine ⟨X, mem_maxBelow.2 ⟨hX, fun Z hZ hXZ => ?_⟩⟩
    have := Finset.card_lt_card hXZ
    have := hmax Z hZ
    omega
  · intro X hX
    obtain ⟨hXf, hXs⟩ := mem_below.1 (mem_maxBelow.1 hX).1
    obtain ⟨s', l', rfl⟩ := mem_fam.1 hXf
    have := col_eq hXs.subset
    subst this
    exact mem_Y.2 (Or.inl (Ne.symm hs))

lemma card_full {n : ℕ} (a : Fin (n + 2) × Fin (n + 2)) :
    (n + 1) * (n + 1) ≤ (fullSet (fam n) a).card := by
  let ι : Fin (n + 1) × Fin (n + 1) → Finset (Fin (n + 2) × Fin (n + 2)) :=
    fun q => Y n (a.1.succAbove q.1) q.2.castSucc
  have hinj : Function.Injective ι := by
    intro q q' h
    obtain ⟨h1, h2⟩ := Y_inj h
    exact Prod.ext (Fin.succAbove_right_injective h1) (Fin.castSucc_injective _ h2)
  have hsub : Finset.univ.image ι ⊆ fullSet (fam n) a := by
    intro X hX
    rw [Finset.mem_image] at hX
    obtain ⟨q, -, rfl⟩ := hX
    exact full a _ _ (Fin.succAbove_ne a.1 q.1) (by have := q.2.isLt; simp only [Fin.val_castSucc]; omega)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at this
  simpa using this

lemma card_fam (n : ℕ) : (fam n).card ≤ (n + 2) * (n + 2) := by
  unfold fam
  refine (Finset.card_image_le).trans ?_
  simp

end OMA.D_mo_290906

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290906.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (1 - C))
  have hne : (OMA.D_mo_290906.fam n).Nonempty := Finset.univ_nonempty.image _
  obtain ⟨a, ha⟩ := h (Fin (n + 2) × Fin (n + 2)) (OMA.D_mo_290906.fam n) hne
  have hF := OMA.D_mo_290906.card_full a
  have hA := OMA.D_mo_290906.card_fam n
  have hpos : (0 : ℝ) < (OMA.D_mo_290906.fam n).card := by
    exact_mod_cast hne.card_pos
  rw [div_le_iff₀ hpos] at ha
  have hF' : ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ ((OMA.S_mo_290906.fullSet (OMA.D_mo_290906.fam n) a).card : ℝ) := by
    exact_mod_cast hF
  have hA' : ((OMA.D_mo_290906.fam n).card : ℝ) ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2) := by
    exact_mod_cast hA
  have h1C : 0 < 1 - C := by linarith
  rw [div_lt_iff₀ h1C] at hn
  set x : ℝ := ((OMA.D_mo_290906.fam n).card : ℝ)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_or_gt C 0 with hc | hc
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hpos.le]
  · have h2 : C * x ≤ C * (((n : ℝ) + 2) * ((n : ℝ) + 2)) := mul_le_mul_of_nonneg_left hA' hc.le
    have h3 : 2 * ((n : ℝ) + 2) < (1 - C) * n * ((n : ℝ) + 2) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have h4 : 0 ≤ (1 - C) * ((n : ℝ) + 2) := mul_nonneg h1C.le (by linarith)
    nlinarith

