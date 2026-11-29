import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2
-- Credit: @Dolcruz

/-!
# Anchor deletion and two-point anchor-line cap

Proves `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H1`: for large `|T|` with `|B|² ≤ C |T|`,
deleting `B` leaves `U = T \ B` with `|T| ≤ 2 |U|` and removes at most `|B| (|T| - 1) / 3`
four-point lines, preserving at least `3 / 4` of the target density. No anchor join carries
more than 2 points of `U` by `NonCollinearFor 5 T`, and any two distinct anchor joins meeting
at `p ∈ U` must be spanned by four pairwise distinct anchors in `B`.
-/

open EuclideanGeometry
open scoped Classical

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  refine ((S ×ˢ S).finite_toSet.image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).subset ?_
  intro L hL
  obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
  exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hb⟩), rfl⟩

private lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    refine Finset.disjoint_left.mpr fun q hqL hqM => ?_
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard : ∀ L ∈ pencil, (others L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points_card (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq'⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hq'
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqS).1⟩
  calc
    3 * pencil.card = ∑ _L ∈ pencil, 3 := by simp [mul_comm]
    _ = ∑ L ∈ pencil, (others L).card := Finset.sum_congr rfl fun L hL => (hcard L hL).symm
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

private lemma mem_after_restriction {S U : Finset ℝ²} (hUS : U ⊆ S) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hkeep : ∀ p ∈ S, p ∈ L → p ∈ U) :
    L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, he⟩, hcard⟩ := hL
  have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
  refine ⟨⟨a, hkeep a ha haL, b, hkeep b hb hbL, hab, he⟩, ?_⟩
  have hinter : (L : Set ℝ²) ∩ U = (L : Set ℝ²) ∩ S :=
    Set.ext fun p => ⟨fun h => ⟨h.1, hUS h.2⟩, fun h => ⟨h.1, hkeep p h.2 h.1⟩⟩
  rw [hinter]
  exact hcard

private lemma delete_points_bound {S U : Finset ℝ²} (hUS : U ⊆ S) :
    3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      3 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard + (S \ U).card * (S.card - 1) := by
  let A := (four_lines_finite S).toFinset
  let A' := (four_lines_finite U).toFinset
  let through := fun p : ℝ² => A.filter (fun L => p ∈ L)
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun _ hL => (four_lines_finite S).mem_toFinset.mp hL
  have cover : A ⊆ A' ∪ (S \ U).biUnion through := by
    intro L hL
    by_cases hkeep : ∀ p ∈ S, p ∈ L → p ∈ U
    · exact Finset.mem_union_left _ ((four_lines_finite U).mem_toFinset.mpr
        (mem_after_restriction hUS (hA L hL) hkeep))
    · push Not at hkeep
      obtain ⟨p, hp, hpL, hdel⟩ := hkeep
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_sdiff.mpr ⟨hp, hdel⟩, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩)
  have hsum : 3 * (∑ p ∈ S \ U, (through p).card) ≤ (S \ U).card * (S.card - 1) := by
    rw [Finset.mul_sum]
    calc
      ∑ p ∈ S \ U, 3 * (through p).card ≤ ∑ _p ∈ S \ U, (S.card - 1) :=
        Finset.sum_le_sum fun p hp => pencil_bound hA (Finset.mem_sdiff.mp hp).1
      _ = (S \ U).card * (S.card - 1) := by simp
  have hcount := (Finset.card_le_card cover).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_biUnion_le ..) A'.card))
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S),
    Set.ncard_eq_toFinset_card _ (four_lines_finite U)]
  change 3 * A.card ≤ 3 * A'.card + (S \ U).card * (S.card - 1)
  omega

private lemma cap_secant_card {T : Finset ℝ²} (hcap : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨W, hW, hsize⟩ :=
    Finset.exists_subset_card_eq (show 5 ≤ (T.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (W : Set ℝ²) (Finset.coe_subset.mpr (hW.trans (Finset.filter_subset ..)))
    W.finite_toSet (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hpL : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hW (Finset.mem_coe.mp hp))).2
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
  exact ⟨r, by simp [AffineMap.lineMap_apply]⟩

private lemma ne_of_distinct_lines_mem {x p a b c d : ℝ²}
    (hxab : x ∈ line[ℝ, a, b]) (hxcd : x ∈ line[ℝ, c, d])
    (hpab : p ∈ line[ℝ, a, b]) (hpcd : p ∈ line[ℝ, c, d])
    (hxp : x ≠ p) (hline : line[ℝ, a, b] ≠ line[ℝ, c, d]) : False := by
  have h1 : line[ℝ, x, p] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hxab hpab hxp
  have h2 : line[ℝ, x, p] = line[ℝ, c, d] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hxcd hpcd hxp
  exact hline (h1.symm.trans h2)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H1 := by
  intro s C hs
  refine ⟨16 * s * s * C + 4 * C + 1, ?_⟩
  intro T B hN hcap hBT hBsq hgen hdense
  dsimp only
  let U : Finset ℝ² := T \ B
  have hcard_sum : U.card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
  have h2B : 2 * B.card ≤ T.card := by
    have h4C : 4 * C ≤ T.card := by omega
    have hsq : (2 * B.card) * (2 * B.card) ≤ T.card * T.card := by
      calc
        (2 * B.card) * (2 * B.card) = 4 * B.card ^ 2 := by ring
        _ ≤ 4 * (C * T.card) := Nat.mul_le_mul_left 4 hBsq
        _ = (4 * C) * T.card := by ring
        _ ≤ T.card * T.card := Nat.mul_le_mul_right T.card h4C
    nlinarith
  have h1 : T.card ≤ 2 * U.card := by omega
  have h2 : 3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
    have hdel := delete_points_bound (S := T) (U := U) Finset.sdiff_subset
    have hsdiff : T \ U = B := Finset.sdiff_sdiff_eq_self hBT
    rw [hsdiff] at hdel
    have h16C : 16 * s * s * C ≤ T.card := by omega
    have h4sB : 4 * s * B.card ≤ T.card := by
      have hsq : (4 * s * B.card) * (4 * s * B.card) ≤ T.card * T.card := by
        calc
          (4 * s * B.card) * (4 * s * B.card) = 16 * s * s * B.card ^ 2 := by ring
          _ ≤ 16 * s * s * (C * T.card) := Nat.mul_le_mul_left (16 * s * s) hBsq
          _ = (16 * s * s * C) * T.card := by ring
          _ ≤ T.card * T.card := Nat.mul_le_mul_right T.card h16C
      nlinarith
    have hloss : 4 * s * (B.card * (T.card - 1)) ≤ T.card ^ 2 := by
      calc
        4 * s * (B.card * (T.card - 1)) = (4 * s * B.card) * (T.card - 1) := by ring
        _ ≤ T.card * T.card := Nat.mul_le_mul h4sB (Nat.sub_le T.card 1)
        _ = T.card ^ 2 := by ring
    have hmul := Nat.mul_le_mul_left (4 * s) hdel
    have h12 : 12 * T.card ^ 2 ≤ 4 * s * (3 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard) := by
      have h12' := Nat.mul_le_mul_left 12 hdense
      linarith
    have hstep : 12 * T.card ^ 2 ≤ 3 * (4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard) + T.card ^ 2 := by
      linarith
    omega
  have h3 : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
    intro a ha b hb hab
    let W := U.filter (fun p => p ∈ line[ℝ, a, b])
    have haW : a ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 ha
    have hbW : b ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hb
    have hsub : insert a (insert b W) ⊆ T.filter (fun p => p ∈ line[ℝ, a, b]) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with hpEq | hp'
      · rw [hpEq]
        exact Finset.mem_filter.mpr ⟨hBT ha, left_mem_affineSpan_pair ℝ a b⟩
      · rcases Finset.mem_insert.mp hp' with hpEq | hpW
        · rw [hpEq]
          exact Finset.mem_filter.mpr ⟨hBT hb, right_mem_affineSpan_pair ℝ a b⟩
        · obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hpW
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpU).1, hpL⟩
    have hcard_ins : (insert a (insert b W)).card = W.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, haW]),
        Finset.card_insert_of_notMem hbW]
    have hcap4 := cap_secant_card hcap a b
    have hle := Finset.card_le_card hsub
    change W.card ≤ 2
    omega
  have h4 : ∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
    intro p hpU
    obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp hpU
    rcases hgen p hpT with hpB' | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hline, hpab, hpcd⟩
    · exact False.elim (hpB hpB')
    · have haL : a ∈ line[ℝ, a, b] := left_mem_affineSpan_pair ℝ a b
      have hbL : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
      have hcL : c ∈ line[ℝ, c, d] := left_mem_affineSpan_pair ℝ c d
      have hdL : d ∈ line[ℝ, c, d] := right_mem_affineSpan_pair ℝ c d
      have hap : a ≠ p := fun h => hpB (h ▸ ha)
      have hbp : b ≠ p := fun h => hpB (h ▸ hb)
      have hac : a ≠ c := fun h => ne_of_distinct_lines_mem haL (h ▸ hcL) hpab hpcd hap hline
      have had : a ≠ d := fun h => ne_of_distinct_lines_mem haL (h ▸ hdL) hpab hpcd hap hline
      have hbc : b ≠ c := fun h => ne_of_distinct_lines_mem hbL (h ▸ hcL) hpab hpcd hbp hline
      have hbd : b ≠ d := fun h => ne_of_distinct_lines_mem hbL (h ▸ hdL) hpab hpcd hbp hline
      exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hline, hpab, hpcd⟩
  exact ⟨h1, h2, h3, h4⟩
