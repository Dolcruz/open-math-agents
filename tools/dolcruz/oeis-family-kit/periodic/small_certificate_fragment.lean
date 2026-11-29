def boxSource : Finset (Fin 4 × Fin 6 × Fin 14) :=
  (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 6)) ×ˢ (Finset.univ : Finset (Fin 14))

def boxEmbedding : (Fin 4 × Fin 6 × Fin 14) ↪ V where
  toFun x := ((x.1.val : ℤ) - 2, (x.2.1.val : ℤ) - 2, x.2.2)
  inj' := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), h.2.2⟩

theorem small_count_map (n : ℕ) :
    (smallFinset.filter (fun v => decide (F v = (n : ℤ)))).card =
    (boxSource.filter (fun x => decide (F (boxEmbedding x) = (n : ℤ)))).card := by
  have hm : smallFinset = boxSource.map boxEmbedding :=
    (Finset.map_eq_image boxEmbedding boxSource).symm
  rw [hm, Finset.filter_map, Finset.card_map]
  rfl

theorem box_count_0 : (boxSource.filter (fun x => decide (F (boxEmbedding x) = (0 : ℤ)))).card = 1 := by decide +kernel

theorem box_count_1 : (boxSource.filter (fun x => decide (F (boxEmbedding x) = (1 : ℤ)))).card = 6 := by decide +kernel

theorem box_count_2 : (boxSource.filter (fun x => decide (F (boxEmbedding x) = (2 : ℤ)))).card = 10 := by decide +kernel

theorem box_count_3 : (boxSource.filter (fun x => decide (F (boxEmbedding x) = (3 : ℤ)))).card = 17 := by decide +kernel

theorem box_count_4 : (boxSource.filter (fun x => decide (F (boxEmbedding x) = (4 : ℤ)))).card = 23 := by decide +kernel

theorem box_count_5 : (boxSource.filter (fun x => decide (F (boxEmbedding x) = (5 : ℤ)))).card = 26 := by decide +kernel

theorem small_ok : ∀ n : Fin 6,
    (smallFinset.filter (fun v => decide (F v = (n.val : ℤ)))).card = b n.val := by
  intro n
  rw [small_count_map]
  fin_cases n
  · exact box_count_0
  · exact box_count_1
  · exact box_count_2
  · exact box_count_3
  · exact box_count_4
  · exact box_count_5
