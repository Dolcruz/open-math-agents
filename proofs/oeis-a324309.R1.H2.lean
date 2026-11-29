import OMAReductions.R_oeis_a324309_R1

theorem OMA.solution : OMA.R_oeis_a324309_R1.H2 := by
  intro n hn m hm
  change ¬ 10 ∣ m ∧ OMA.S_oeis_a324309.HasDouble (m ^ n) at hm
  by_contra h
  have cases_m : m = 0 ∨ m = 1 := by omega
  rcases cases_m with rfl | rfl
  · exact hm.1 (dvd_zero 10)
  · obtain ⟨d, hd⟩ := hm.2
    have hlen := hd.length_le
    norm_num [Nat.digits_of_lt] at hlen
