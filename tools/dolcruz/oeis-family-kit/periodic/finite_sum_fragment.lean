def rowCount (s : Fin 14) (n : ℤ) : ℕ := ∑ i : Fin 12, innerN s i n

theorem row_6_0 : rowCount 0 (6 : ℤ) = 3 := by decide +kernel
theorem row_6_1 : rowCount 1 (6 : ℤ) = 2 := by decide +kernel
theorem row_6_2 : rowCount 2 (6 : ℤ) = 2 := by decide +kernel
theorem row_6_3 : rowCount 3 (6 : ℤ) = 2 := by decide +kernel
theorem row_6_4 : rowCount 4 (6 : ℤ) = 0 := by decide +kernel
theorem row_6_5 : rowCount 5 (6 : ℤ) = 2 := by decide +kernel
theorem row_6_6 : rowCount 6 (6 : ℤ) = 2 := by decide +kernel
theorem row_6_7 : rowCount 7 (6 : ℤ) = 2 := by decide +kernel
theorem row_6_8 : rowCount 8 (6 : ℤ) = 3 := by decide +kernel
theorem row_6_9 : rowCount 9 (6 : ℤ) = 2 := by decide +kernel
theorem row_6_10 : rowCount 10 (6 : ℤ) = 3 := by decide +kernel
theorem row_6_11 : rowCount 11 (6 : ℤ) = 4 := by decide +kernel
theorem row_6_12 : rowCount 12 (6 : ℤ) = 2 := by decide +kernel
theorem row_6_13 : rowCount 13 (6 : ℤ) = 6 := by decide +kernel

def rowValues_6 (s : Fin 14) : ℕ := [3, 2, 2, 2, 0, 2, 2, 2, 3, 2, 3, 4, 2, 6].getD s.val 0

theorem rowValues_ok_6 (s : Fin 14) : rowCount s (6 : ℤ) = rowValues_6 s := by
  fin_cases s
  · exact row_6_0
  · exact row_6_1
  · exact row_6_2
  · exact row_6_3
  · exact row_6_4
  · exact row_6_5
  · exact row_6_6
  · exact row_6_7
  · exact row_6_8
  · exact row_6_9
  · exact row_6_10
  · exact row_6_11
  · exact row_6_12
  · exact row_6_13

theorem S_base30_0 : SN (6 : ℤ) = b 6 := by
  calc
    SN (6 : ℤ) = ∑ s : Fin 14, rowValues_6 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_6 s
    _ = b 6 := by decide +kernel

theorem row_7_0 : rowCount 0 (7 : ℤ) = 4 := by decide +kernel
theorem row_7_1 : rowCount 1 (7 : ℤ) = 4 := by decide +kernel
theorem row_7_2 : rowCount 2 (7 : ℤ) = 2 := by decide +kernel
theorem row_7_3 : rowCount 3 (7 : ℤ) = 2 := by decide +kernel
theorem row_7_4 : rowCount 4 (7 : ℤ) = 0 := by decide +kernel
theorem row_7_5 : rowCount 5 (7 : ℤ) = 3 := by decide +kernel
theorem row_7_6 : rowCount 6 (7 : ℤ) = 3 := by decide +kernel
theorem row_7_7 : rowCount 7 (7 : ℤ) = 3 := by decide +kernel
theorem row_7_8 : rowCount 8 (7 : ℤ) = 4 := by decide +kernel
theorem row_7_9 : rowCount 9 (7 : ℤ) = 3 := by decide +kernel
theorem row_7_10 : rowCount 10 (7 : ℤ) = 3 := by decide +kernel
theorem row_7_11 : rowCount 11 (7 : ℤ) = 3 := by decide +kernel
theorem row_7_12 : rowCount 12 (7 : ℤ) = 5 := by decide +kernel
theorem row_7_13 : rowCount 13 (7 : ℤ) = 0 := by decide +kernel

def rowValues_7 (s : Fin 14) : ℕ := [4, 4, 2, 2, 0, 3, 3, 3, 4, 3, 3, 3, 5, 0].getD s.val 0

theorem rowValues_ok_7 (s : Fin 14) : rowCount s (7 : ℤ) = rowValues_7 s := by
  fin_cases s
  · exact row_7_0
  · exact row_7_1
  · exact row_7_2
  · exact row_7_3
  · exact row_7_4
  · exact row_7_5
  · exact row_7_6
  · exact row_7_7
  · exact row_7_8
  · exact row_7_9
  · exact row_7_10
  · exact row_7_11
  · exact row_7_12
  · exact row_7_13

theorem S_base30_1 : SN (7 : ℤ) = b 7 := by
  calc
    SN (7 : ℤ) = ∑ s : Fin 14, rowValues_7 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_7 s
    _ = b 7 := by decide +kernel

theorem row_8_0 : rowCount 0 (8 : ℤ) = 2 := by decide +kernel
theorem row_8_1 : rowCount 1 (8 : ℤ) = 2 := by decide +kernel
theorem row_8_2 : rowCount 2 (8 : ℤ) = 3 := by decide +kernel
theorem row_8_3 : rowCount 3 (8 : ℤ) = 6 := by decide +kernel
theorem row_8_4 : rowCount 4 (8 : ℤ) = 8 := by decide +kernel
theorem row_8_5 : rowCount 5 (8 : ℤ) = 3 := by decide +kernel
theorem row_8_6 : rowCount 6 (8 : ℤ) = 3 := by decide +kernel
theorem row_8_7 : rowCount 7 (8 : ℤ) = 3 := by decide +kernel
theorem row_8_8 : rowCount 8 (8 : ℤ) = 0 := by decide +kernel
theorem row_8_9 : rowCount 9 (8 : ℤ) = 2 := by decide +kernel
theorem row_8_10 : rowCount 10 (8 : ℤ) = 3 := by decide +kernel
theorem row_8_11 : rowCount 11 (8 : ℤ) = 3 := by decide +kernel
theorem row_8_12 : rowCount 12 (8 : ℤ) = 1 := by decide +kernel
theorem row_8_13 : rowCount 13 (8 : ℤ) = 4 := by decide +kernel

def rowValues_8 (s : Fin 14) : ℕ := [2, 2, 3, 6, 8, 3, 3, 3, 0, 2, 3, 3, 1, 4].getD s.val 0

theorem rowValues_ok_8 (s : Fin 14) : rowCount s (8 : ℤ) = rowValues_8 s := by
  fin_cases s
  · exact row_8_0
  · exact row_8_1
  · exact row_8_2
  · exact row_8_3
  · exact row_8_4
  · exact row_8_5
  · exact row_8_6
  · exact row_8_7
  · exact row_8_8
  · exact row_8_9
  · exact row_8_10
  · exact row_8_11
  · exact row_8_12
  · exact row_8_13

theorem S_base30_2 : SN (8 : ℤ) = b 8 := by
  calc
    SN (8 : ℤ) = ∑ s : Fin 14, rowValues_8 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_8 s
    _ = b 8 := by decide +kernel

theorem row_9_0 : rowCount 0 (9 : ℤ) = 4 := by decide +kernel
theorem row_9_1 : rowCount 1 (9 : ℤ) = 3 := by decide +kernel
theorem row_9_2 : rowCount 2 (9 : ℤ) = 6 := by decide +kernel
theorem row_9_3 : rowCount 3 (9 : ℤ) = 2 := by decide +kernel
theorem row_9_4 : rowCount 4 (9 : ℤ) = 4 := by decide +kernel
theorem row_9_5 : rowCount 5 (9 : ℤ) = 5 := by decide +kernel
theorem row_9_6 : rowCount 6 (9 : ℤ) = 4 := by decide +kernel
theorem row_9_7 : rowCount 7 (9 : ℤ) = 4 := by decide +kernel
theorem row_9_8 : rowCount 8 (9 : ℤ) = 5 := by decide +kernel
theorem row_9_9 : rowCount 9 (9 : ℤ) = 5 := by decide +kernel
theorem row_9_10 : rowCount 10 (9 : ℤ) = 2 := by decide +kernel
theorem row_9_11 : rowCount 11 (9 : ℤ) = 2 := by decide +kernel
theorem row_9_12 : rowCount 12 (9 : ℤ) = 4 := by decide +kernel
theorem row_9_13 : rowCount 13 (9 : ℤ) = 2 := by decide +kernel

def rowValues_9 (s : Fin 14) : ℕ := [4, 3, 6, 2, 4, 5, 4, 4, 5, 5, 2, 2, 4, 2].getD s.val 0

theorem rowValues_ok_9 (s : Fin 14) : rowCount s (9 : ℤ) = rowValues_9 s := by
  fin_cases s
  · exact row_9_0
  · exact row_9_1
  · exact row_9_2
  · exact row_9_3
  · exact row_9_4
  · exact row_9_5
  · exact row_9_6
  · exact row_9_7
  · exact row_9_8
  · exact row_9_9
  · exact row_9_10
  · exact row_9_11
  · exact row_9_12
  · exact row_9_13

theorem S_base30_3 : SN (9 : ℤ) = b 9 := by
  calc
    SN (9 : ℤ) = ∑ s : Fin 14, rowValues_9 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_9 s
    _ = b 9 := by decide +kernel

theorem row_10_0 : rowCount 0 (10 : ℤ) = 4 := by decide +kernel
theorem row_10_1 : rowCount 1 (10 : ℤ) = 4 := by decide +kernel
theorem row_10_2 : rowCount 2 (10 : ℤ) = 4 := by decide +kernel
theorem row_10_3 : rowCount 3 (10 : ℤ) = 4 := by decide +kernel
theorem row_10_4 : rowCount 4 (10 : ℤ) = 0 := by decide +kernel
theorem row_10_5 : rowCount 5 (10 : ℤ) = 4 := by decide +kernel
theorem row_10_6 : rowCount 6 (10 : ℤ) = 5 := by decide +kernel
theorem row_10_7 : rowCount 7 (10 : ℤ) = 6 := by decide +kernel
theorem row_10_8 : rowCount 8 (10 : ℤ) = 4 := by decide +kernel
theorem row_10_9 : rowCount 9 (10 : ℤ) = 4 := by decide +kernel
theorem row_10_10 : rowCount 10 (10 : ℤ) = 4 := by decide +kernel
theorem row_10_11 : rowCount 11 (10 : ℤ) = 3 := by decide +kernel
theorem row_10_12 : rowCount 12 (10 : ℤ) = 3 := by decide +kernel
theorem row_10_13 : rowCount 13 (10 : ℤ) = 6 := by decide +kernel

def rowValues_10 (s : Fin 14) : ℕ := [4, 4, 4, 4, 0, 4, 5, 6, 4, 4, 4, 3, 3, 6].getD s.val 0

theorem rowValues_ok_10 (s : Fin 14) : rowCount s (10 : ℤ) = rowValues_10 s := by
  fin_cases s
  · exact row_10_0
  · exact row_10_1
  · exact row_10_2
  · exact row_10_3
  · exact row_10_4
  · exact row_10_5
  · exact row_10_6
  · exact row_10_7
  · exact row_10_8
  · exact row_10_9
  · exact row_10_10
  · exact row_10_11
  · exact row_10_12
  · exact row_10_13

theorem S_base30_4 : SN (10 : ℤ) = b 10 := by
  calc
    SN (10 : ℤ) = ∑ s : Fin 14, rowValues_10 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_10 s
    _ = b 10 := by decide +kernel

theorem row_11_0 : rowCount 0 (11 : ℤ) = 4 := by decide +kernel
theorem row_11_1 : rowCount 1 (11 : ℤ) = 7 := by decide +kernel
theorem row_11_2 : rowCount 2 (11 : ℤ) = 2 := by decide +kernel
theorem row_11_3 : rowCount 3 (11 : ℤ) = 4 := by decide +kernel
theorem row_11_4 : rowCount 4 (11 : ℤ) = 8 := by decide +kernel
theorem row_11_5 : rowCount 5 (11 : ℤ) = 2 := by decide +kernel
theorem row_11_6 : rowCount 6 (11 : ℤ) = 1 := by decide +kernel
theorem row_11_7 : rowCount 7 (11 : ℤ) = 0 := by decide +kernel
theorem row_11_8 : rowCount 8 (11 : ℤ) = 5 := by decide +kernel
theorem row_11_9 : rowCount 9 (11 : ℤ) = 3 := by decide +kernel
theorem row_11_10 : rowCount 10 (11 : ℤ) = 7 := by decide +kernel
theorem row_11_11 : rowCount 11 (11 : ℤ) = 7 := by decide +kernel
theorem row_11_12 : rowCount 12 (11 : ℤ) = 7 := by decide +kernel
theorem row_11_13 : rowCount 13 (11 : ℤ) = 4 := by decide +kernel

def rowValues_11 (s : Fin 14) : ℕ := [4, 7, 2, 4, 8, 2, 1, 0, 5, 3, 7, 7, 7, 4].getD s.val 0

theorem rowValues_ok_11 (s : Fin 14) : rowCount s (11 : ℤ) = rowValues_11 s := by
  fin_cases s
  · exact row_11_0
  · exact row_11_1
  · exact row_11_2
  · exact row_11_3
  · exact row_11_4
  · exact row_11_5
  · exact row_11_6
  · exact row_11_7
  · exact row_11_8
  · exact row_11_9
  · exact row_11_10
  · exact row_11_11
  · exact row_11_12
  · exact row_11_13

theorem S_base30_5 : SN (11 : ℤ) = b 11 := by
  calc
    SN (11 : ℤ) = ∑ s : Fin 14, rowValues_11 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_11 s
    _ = b 11 := by decide +kernel

theorem row_12_0 : rowCount 0 (12 : ℤ) = 5 := by decide +kernel
theorem row_12_1 : rowCount 1 (12 : ℤ) = 4 := by decide +kernel
theorem row_12_2 : rowCount 2 (12 : ℤ) = 4 := by decide +kernel
theorem row_12_3 : rowCount 3 (12 : ℤ) = 6 := by decide +kernel
theorem row_12_4 : rowCount 4 (12 : ℤ) = 0 := by decide +kernel
theorem row_12_5 : rowCount 5 (12 : ℤ) = 5 := by decide +kernel
theorem row_12_6 : rowCount 6 (12 : ℤ) = 6 := by decide +kernel
theorem row_12_7 : rowCount 7 (12 : ℤ) = 7 := by decide +kernel
theorem row_12_8 : rowCount 8 (12 : ℤ) = 4 := by decide +kernel
theorem row_12_9 : rowCount 9 (12 : ℤ) = 6 := by decide +kernel
theorem row_12_10 : rowCount 10 (12 : ℤ) = 5 := by decide +kernel
theorem row_12_11 : rowCount 11 (12 : ℤ) = 6 := by decide +kernel
theorem row_12_12 : rowCount 12 (12 : ℤ) = 4 := by decide +kernel
theorem row_12_13 : rowCount 13 (12 : ℤ) = 6 := by decide +kernel

def rowValues_12 (s : Fin 14) : ℕ := [5, 4, 4, 6, 0, 5, 6, 7, 4, 6, 5, 6, 4, 6].getD s.val 0

theorem rowValues_ok_12 (s : Fin 14) : rowCount s (12 : ℤ) = rowValues_12 s := by
  fin_cases s
  · exact row_12_0
  · exact row_12_1
  · exact row_12_2
  · exact row_12_3
  · exact row_12_4
  · exact row_12_5
  · exact row_12_6
  · exact row_12_7
  · exact row_12_8
  · exact row_12_9
  · exact row_12_10
  · exact row_12_11
  · exact row_12_12
  · exact row_12_13

theorem S_base30_6 : SN (12 : ℤ) = b 12 := by
  calc
    SN (12 : ℤ) = ∑ s : Fin 14, rowValues_12 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_12 s
    _ = b 12 := by decide +kernel

theorem row_13_0 : rowCount 0 (13 : ℤ) = 5 := by decide +kernel
theorem row_13_1 : rowCount 1 (13 : ℤ) = 4 := by decide +kernel
theorem row_13_2 : rowCount 2 (13 : ℤ) = 7 := by decide +kernel
theorem row_13_3 : rowCount 3 (13 : ℤ) = 2 := by decide +kernel
theorem row_13_4 : rowCount 4 (13 : ℤ) = 8 := by decide +kernel
theorem row_13_5 : rowCount 5 (13 : ℤ) = 7 := by decide +kernel
theorem row_13_6 : rowCount 6 (13 : ℤ) = 6 := by decide +kernel
theorem row_13_7 : rowCount 7 (13 : ℤ) = 5 := by decide +kernel
theorem row_13_8 : rowCount 8 (13 : ℤ) = 8 := by decide +kernel
theorem row_13_9 : rowCount 9 (13 : ℤ) = 5 := by decide +kernel
theorem row_13_10 : rowCount 10 (13 : ℤ) = 3 := by decide +kernel
theorem row_13_11 : rowCount 11 (13 : ℤ) = 3 := by decide +kernel
theorem row_13_12 : rowCount 12 (13 : ℤ) = 5 := by decide +kernel
theorem row_13_13 : rowCount 13 (13 : ℤ) = 4 := by decide +kernel

def rowValues_13 (s : Fin 14) : ℕ := [5, 4, 7, 2, 8, 7, 6, 5, 8, 5, 3, 3, 5, 4].getD s.val 0

theorem rowValues_ok_13 (s : Fin 14) : rowCount s (13 : ℤ) = rowValues_13 s := by
  fin_cases s
  · exact row_13_0
  · exact row_13_1
  · exact row_13_2
  · exact row_13_3
  · exact row_13_4
  · exact row_13_5
  · exact row_13_6
  · exact row_13_7
  · exact row_13_8
  · exact row_13_9
  · exact row_13_10
  · exact row_13_11
  · exact row_13_12
  · exact row_13_13

theorem S_base30_7 : SN (13 : ℤ) = b 13 := by
  calc
    SN (13 : ℤ) = ∑ s : Fin 14, rowValues_13 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_13 s
    _ = b 13 := by decide +kernel

theorem row_14_0 : rowCount 0 (14 : ℤ) = 5 := by decide +kernel
theorem row_14_1 : rowCount 1 (14 : ℤ) = 4 := by decide +kernel
theorem row_14_2 : rowCount 2 (14 : ℤ) = 6 := by decide +kernel
theorem row_14_3 : rowCount 3 (14 : ℤ) = 10 := by decide +kernel
theorem row_14_4 : rowCount 4 (14 : ℤ) = 8 := by decide +kernel
theorem row_14_5 : rowCount 5 (14 : ℤ) = 6 := by decide +kernel
theorem row_14_6 : rowCount 6 (14 : ℤ) = 7 := by decide +kernel
theorem row_14_7 : rowCount 7 (14 : ℤ) = 8 := by decide +kernel
theorem row_14_8 : rowCount 8 (14 : ℤ) = 1 := by decide +kernel
theorem row_14_9 : rowCount 9 (14 : ℤ) = 6 := by decide +kernel
theorem row_14_10 : rowCount 10 (14 : ℤ) = 5 := by decide +kernel
theorem row_14_11 : rowCount 11 (14 : ℤ) = 5 := by decide +kernel
theorem row_14_12 : rowCount 12 (14 : ℤ) = 3 := by decide +kernel
theorem row_14_13 : rowCount 13 (14 : ℤ) = 4 := by decide +kernel

def rowValues_14 (s : Fin 14) : ℕ := [5, 4, 6, 10, 8, 6, 7, 8, 1, 6, 5, 5, 3, 4].getD s.val 0

theorem rowValues_ok_14 (s : Fin 14) : rowCount s (14 : ℤ) = rowValues_14 s := by
  fin_cases s
  · exact row_14_0
  · exact row_14_1
  · exact row_14_2
  · exact row_14_3
  · exact row_14_4
  · exact row_14_5
  · exact row_14_6
  · exact row_14_7
  · exact row_14_8
  · exact row_14_9
  · exact row_14_10
  · exact row_14_11
  · exact row_14_12
  · exact row_14_13

theorem S_base30_8 : SN (14 : ℤ) = b 14 := by
  calc
    SN (14 : ℤ) = ∑ s : Fin 14, rowValues_14 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_14 s
    _ = b 14 := by decide +kernel

theorem row_15_0 : rowCount 0 (15 : ℤ) = 6 := by decide +kernel
theorem row_15_1 : rowCount 1 (15 : ℤ) = 7 := by decide +kernel
theorem row_15_2 : rowCount 2 (15 : ℤ) = 7 := by decide +kernel
theorem row_15_3 : rowCount 3 (15 : ℤ) = 4 := by decide +kernel
theorem row_15_4 : rowCount 4 (15 : ℤ) = 8 := by decide +kernel
theorem row_15_5 : rowCount 5 (15 : ℤ) = 6 := by decide +kernel
theorem row_15_6 : rowCount 6 (15 : ℤ) = 5 := by decide +kernel
theorem row_15_7 : rowCount 7 (15 : ℤ) = 4 := by decide +kernel
theorem row_15_8 : rowCount 8 (15 : ℤ) = 8 := by decide +kernel
theorem row_15_9 : rowCount 9 (15 : ℤ) = 6 := by decide +kernel
theorem row_15_10 : rowCount 10 (15 : ℤ) = 6 := by decide +kernel
theorem row_15_11 : rowCount 11 (15 : ℤ) = 5 := by decide +kernel
theorem row_15_12 : rowCount 12 (15 : ℤ) = 8 := by decide +kernel
theorem row_15_13 : rowCount 13 (15 : ℤ) = 4 := by decide +kernel

def rowValues_15 (s : Fin 14) : ℕ := [6, 7, 7, 4, 8, 6, 5, 4, 8, 6, 6, 5, 8, 4].getD s.val 0

theorem rowValues_ok_15 (s : Fin 14) : rowCount s (15 : ℤ) = rowValues_15 s := by
  fin_cases s
  · exact row_15_0
  · exact row_15_1
  · exact row_15_2
  · exact row_15_3
  · exact row_15_4
  · exact row_15_5
  · exact row_15_6
  · exact row_15_7
  · exact row_15_8
  · exact row_15_9
  · exact row_15_10
  · exact row_15_11
  · exact row_15_12
  · exact row_15_13

theorem S_base30_9 : SN (15 : ℤ) = b 15 := by
  calc
    SN (15 : ℤ) = ∑ s : Fin 14, rowValues_15 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_15 s
    _ = b 15 := by decide +kernel

theorem row_16_0 : rowCount 0 (16 : ℤ) = 7 := by decide +kernel
theorem row_16_1 : rowCount 1 (16 : ℤ) = 6 := by decide +kernel
theorem row_16_2 : rowCount 2 (16 : ℤ) = 6 := by decide +kernel
theorem row_16_3 : rowCount 3 (16 : ℤ) = 6 := by decide +kernel
theorem row_16_4 : rowCount 4 (16 : ℤ) = 0 := by decide +kernel
theorem row_16_5 : rowCount 5 (16 : ℤ) = 6 := by decide +kernel
theorem row_16_6 : rowCount 6 (16 : ℤ) = 7 := by decide +kernel
theorem row_16_7 : rowCount 7 (16 : ℤ) = 8 := by decide +kernel
theorem row_16_8 : rowCount 8 (16 : ℤ) = 7 := by decide +kernel
theorem row_16_9 : rowCount 9 (16 : ℤ) = 6 := by decide +kernel
theorem row_16_10 : rowCount 10 (16 : ℤ) = 7 := by decide +kernel
theorem row_16_11 : rowCount 11 (16 : ℤ) = 7 := by decide +kernel
theorem row_16_12 : rowCount 12 (16 : ℤ) = 5 := by decide +kernel
theorem row_16_13 : rowCount 13 (16 : ℤ) = 12 := by decide +kernel

def rowValues_16 (s : Fin 14) : ℕ := [7, 6, 6, 6, 0, 6, 7, 8, 7, 6, 7, 7, 5, 12].getD s.val 0

theorem rowValues_ok_16 (s : Fin 14) : rowCount s (16 : ℤ) = rowValues_16 s := by
  fin_cases s
  · exact row_16_0
  · exact row_16_1
  · exact row_16_2
  · exact row_16_3
  · exact row_16_4
  · exact row_16_5
  · exact row_16_6
  · exact row_16_7
  · exact row_16_8
  · exact row_16_9
  · exact row_16_10
  · exact row_16_11
  · exact row_16_12
  · exact row_16_13

theorem S_base30_10 : SN (16 : ℤ) = b 16 := by
  calc
    SN (16 : ℤ) = ∑ s : Fin 14, rowValues_16 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_16 s
    _ = b 16 := by decide +kernel

theorem row_17_0 : rowCount 0 (17 : ℤ) = 7 := by decide +kernel
theorem row_17_1 : rowCount 1 (17 : ℤ) = 10 := by decide +kernel
theorem row_17_2 : rowCount 2 (17 : ℤ) = 4 := by decide +kernel
theorem row_17_3 : rowCount 3 (17 : ℤ) = 6 := by decide +kernel
theorem row_17_4 : rowCount 4 (17 : ℤ) = 8 := by decide +kernel
theorem row_17_5 : rowCount 5 (17 : ℤ) = 5 := by decide +kernel
theorem row_17_6 : rowCount 6 (17 : ℤ) = 4 := by decide +kernel
theorem row_17_7 : rowCount 7 (17 : ℤ) = 3 := by decide +kernel
theorem row_17_8 : rowCount 8 (17 : ℤ) = 8 := by decide +kernel
theorem row_17_9 : rowCount 9 (17 : ℤ) = 6 := by decide +kernel
theorem row_17_10 : rowCount 10 (17 : ℤ) = 9 := by decide +kernel
theorem row_17_11 : rowCount 11 (17 : ℤ) = 9 := by decide +kernel
theorem row_17_12 : rowCount 12 (17 : ℤ) = 11 := by decide +kernel
theorem row_17_13 : rowCount 13 (17 : ℤ) = 4 := by decide +kernel

def rowValues_17 (s : Fin 14) : ℕ := [7, 10, 4, 6, 8, 5, 4, 3, 8, 6, 9, 9, 11, 4].getD s.val 0

theorem rowValues_ok_17 (s : Fin 14) : rowCount s (17 : ℤ) = rowValues_17 s := by
  fin_cases s
  · exact row_17_0
  · exact row_17_1
  · exact row_17_2
  · exact row_17_3
  · exact row_17_4
  · exact row_17_5
  · exact row_17_6
  · exact row_17_7
  · exact row_17_8
  · exact row_17_9
  · exact row_17_10
  · exact row_17_11
  · exact row_17_12
  · exact row_17_13

theorem S_base30_11 : SN (17 : ℤ) = b 17 := by
  calc
    SN (17 : ℤ) = ∑ s : Fin 14, rowValues_17 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_17 s
    _ = b 17 := by decide +kernel

theorem row_18_0 : rowCount 0 (18 : ℤ) = 7 := by decide +kernel
theorem row_18_1 : rowCount 1 (18 : ℤ) = 5 := by decide +kernel
theorem row_18_2 : rowCount 2 (18 : ℤ) = 7 := by decide +kernel
theorem row_18_3 : rowCount 3 (18 : ℤ) = 10 := by decide +kernel
theorem row_18_4 : rowCount 4 (18 : ℤ) = 8 := by decide +kernel
theorem row_18_5 : rowCount 5 (18 : ℤ) = 7 := by decide +kernel
theorem row_18_6 : rowCount 6 (18 : ℤ) = 8 := by decide +kernel
theorem row_18_7 : rowCount 7 (18 : ℤ) = 9 := by decide +kernel
theorem row_18_8 : rowCount 8 (18 : ℤ) = 4 := by decide +kernel
theorem row_18_9 : rowCount 9 (18 : ℤ) = 7 := by decide +kernel
theorem row_18_10 : rowCount 10 (18 : ℤ) = 7 := by decide +kernel
theorem row_18_11 : rowCount 11 (18 : ℤ) = 8 := by decide +kernel
theorem row_18_12 : rowCount 12 (18 : ℤ) = 4 := by decide +kernel
theorem row_18_13 : rowCount 13 (18 : ℤ) = 10 := by decide +kernel

def rowValues_18 (s : Fin 14) : ℕ := [7, 5, 7, 10, 8, 7, 8, 9, 4, 7, 7, 8, 4, 10].getD s.val 0

theorem rowValues_ok_18 (s : Fin 14) : rowCount s (18 : ℤ) = rowValues_18 s := by
  fin_cases s
  · exact row_18_0
  · exact row_18_1
  · exact row_18_2
  · exact row_18_3
  · exact row_18_4
  · exact row_18_5
  · exact row_18_6
  · exact row_18_7
  · exact row_18_8
  · exact row_18_9
  · exact row_18_10
  · exact row_18_11
  · exact row_18_12
  · exact row_18_13

theorem S_base30_12 : SN (18 : ℤ) = b 18 := by
  calc
    SN (18 : ℤ) = ∑ s : Fin 14, rowValues_18 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_18 s
    _ = b 18 := by decide +kernel

theorem row_19_0 : rowCount 0 (19 : ℤ) = 8 := by decide +kernel
theorem row_19_1 : rowCount 1 (19 : ℤ) = 7 := by decide +kernel
theorem row_19_2 : rowCount 2 (19 : ℤ) = 10 := by decide +kernel
theorem row_19_3 : rowCount 3 (19 : ℤ) = 4 := by decide +kernel
theorem row_19_4 : rowCount 4 (19 : ℤ) = 8 := by decide +kernel
theorem row_19_5 : rowCount 5 (19 : ℤ) = 10 := by decide +kernel
theorem row_19_6 : rowCount 6 (19 : ℤ) = 9 := by decide +kernel
theorem row_19_7 : rowCount 7 (19 : ℤ) = 8 := by decide +kernel
theorem row_19_8 : rowCount 8 (19 : ℤ) = 11 := by decide +kernel
theorem row_19_9 : rowCount 9 (19 : ℤ) = 9 := by decide +kernel
theorem row_19_10 : rowCount 10 (19 : ℤ) = 5 := by decide +kernel
theorem row_19_11 : rowCount 11 (19 : ℤ) = 5 := by decide +kernel
theorem row_19_12 : rowCount 12 (19 : ℤ) = 9 := by decide +kernel
theorem row_19_13 : rowCount 13 (19 : ℤ) = 4 := by decide +kernel

def rowValues_19 (s : Fin 14) : ℕ := [8, 7, 10, 4, 8, 10, 9, 8, 11, 9, 5, 5, 9, 4].getD s.val 0

theorem rowValues_ok_19 (s : Fin 14) : rowCount s (19 : ℤ) = rowValues_19 s := by
  fin_cases s
  · exact row_19_0
  · exact row_19_1
  · exact row_19_2
  · exact row_19_3
  · exact row_19_4
  · exact row_19_5
  · exact row_19_6
  · exact row_19_7
  · exact row_19_8
  · exact row_19_9
  · exact row_19_10
  · exact row_19_11
  · exact row_19_12
  · exact row_19_13

theorem S_base30_13 : SN (19 : ℤ) = b 19 := by
  calc
    SN (19 : ℤ) = ∑ s : Fin 14, rowValues_19 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_19 s
    _ = b 19 := by decide +kernel

theorem row_20_0 : rowCount 0 (20 : ℤ) = 7 := by decide +kernel
theorem row_20_1 : rowCount 1 (20 : ℤ) = 7 := by decide +kernel
theorem row_20_2 : rowCount 2 (20 : ℤ) = 8 := by decide +kernel
theorem row_20_3 : rowCount 3 (20 : ℤ) = 12 := by decide +kernel
theorem row_20_4 : rowCount 4 (20 : ℤ) = 8 := by decide +kernel
theorem row_20_5 : rowCount 5 (20 : ℤ) = 8 := by decide +kernel
theorem row_20_6 : rowCount 6 (20 : ℤ) = 9 := by decide +kernel
theorem row_20_7 : rowCount 7 (20 : ℤ) = 10 := by decide +kernel
theorem row_20_8 : rowCount 8 (20 : ℤ) = 4 := by decide +kernel
theorem row_20_9 : rowCount 9 (20 : ℤ) = 7 := by decide +kernel
theorem row_20_10 : rowCount 10 (20 : ℤ) = 8 := by decide +kernel
theorem row_20_11 : rowCount 11 (20 : ℤ) = 7 := by decide +kernel
theorem row_20_12 : rowCount 12 (20 : ℤ) = 5 := by decide +kernel
theorem row_20_13 : rowCount 13 (20 : ℤ) = 10 := by decide +kernel

def rowValues_20 (s : Fin 14) : ℕ := [7, 7, 8, 12, 8, 8, 9, 10, 4, 7, 8, 7, 5, 10].getD s.val 0

theorem rowValues_ok_20 (s : Fin 14) : rowCount s (20 : ℤ) = rowValues_20 s := by
  fin_cases s
  · exact row_20_0
  · exact row_20_1
  · exact row_20_2
  · exact row_20_3
  · exact row_20_4
  · exact row_20_5
  · exact row_20_6
  · exact row_20_7
  · exact row_20_8
  · exact row_20_9
  · exact row_20_10
  · exact row_20_11
  · exact row_20_12
  · exact row_20_13

theorem S_base30_14 : SN (20 : ℤ) = b 20 := by
  calc
    SN (20 : ℤ) = ∑ s : Fin 14, rowValues_20 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_20 s
    _ = b 20 := by decide +kernel

theorem row_21_0 : rowCount 0 (21 : ℤ) = 9 := by decide +kernel
theorem row_21_1 : rowCount 1 (21 : ℤ) = 11 := by decide +kernel
theorem row_21_2 : rowCount 2 (21 : ℤ) = 8 := by decide +kernel
theorem row_21_3 : rowCount 3 (21 : ℤ) = 6 := by decide +kernel
theorem row_21_4 : rowCount 4 (21 : ℤ) = 12 := by decide +kernel
theorem row_21_5 : rowCount 5 (21 : ℤ) = 7 := by decide +kernel
theorem row_21_6 : rowCount 6 (21 : ℤ) = 5 := by decide +kernel
theorem row_21_7 : rowCount 7 (21 : ℤ) = 4 := by decide +kernel
theorem row_21_8 : rowCount 8 (21 : ℤ) = 11 := by decide +kernel
theorem row_21_9 : rowCount 9 (21 : ℤ) = 8 := by decide +kernel
theorem row_21_10 : rowCount 10 (21 : ℤ) = 10 := by decide +kernel
theorem row_21_11 : rowCount 11 (21 : ℤ) = 10 := by decide +kernel
theorem row_21_12 : rowCount 12 (21 : ℤ) = 12 := by decide +kernel
theorem row_21_13 : rowCount 13 (21 : ℤ) = 6 := by decide +kernel

def rowValues_21 (s : Fin 14) : ℕ := [9, 11, 8, 6, 12, 7, 5, 4, 11, 8, 10, 10, 12, 6].getD s.val 0

theorem rowValues_ok_21 (s : Fin 14) : rowCount s (21 : ℤ) = rowValues_21 s := by
  fin_cases s
  · exact row_21_0
  · exact row_21_1
  · exact row_21_2
  · exact row_21_3
  · exact row_21_4
  · exact row_21_5
  · exact row_21_6
  · exact row_21_7
  · exact row_21_8
  · exact row_21_9
  · exact row_21_10
  · exact row_21_11
  · exact row_21_12
  · exact row_21_13

theorem S_base30_15 : SN (21 : ℤ) = b 21 := by
  calc
    SN (21 : ℤ) = ∑ s : Fin 14, rowValues_21 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_21 s
    _ = b 21 := by decide +kernel

theorem row_22_0 : rowCount 0 (22 : ℤ) = 9 := by decide +kernel
theorem row_22_1 : rowCount 1 (22 : ℤ) = 8 := by decide +kernel
theorem row_22_2 : rowCount 2 (22 : ℤ) = 8 := by decide +kernel
theorem row_22_3 : rowCount 3 (22 : ℤ) = 10 := by decide +kernel
theorem row_22_4 : rowCount 4 (22 : ℤ) = 0 := by decide +kernel
theorem row_22_5 : rowCount 5 (22 : ℤ) = 9 := by decide +kernel
theorem row_22_6 : rowCount 6 (22 : ℤ) = 11 := by decide +kernel
theorem row_22_7 : rowCount 7 (22 : ℤ) = 13 := by decide +kernel
theorem row_22_8 : rowCount 8 (22 : ℤ) = 8 := by decide +kernel
theorem row_22_9 : rowCount 9 (22 : ℤ) = 10 := by decide +kernel
theorem row_22_10 : rowCount 10 (22 : ℤ) = 9 := by decide +kernel
theorem row_22_11 : rowCount 11 (22 : ℤ) = 9 := by decide +kernel
theorem row_22_12 : rowCount 12 (22 : ℤ) = 7 := by decide +kernel
theorem row_22_13 : rowCount 13 (22 : ℤ) = 12 := by decide +kernel

def rowValues_22 (s : Fin 14) : ℕ := [9, 8, 8, 10, 0, 9, 11, 13, 8, 10, 9, 9, 7, 12].getD s.val 0

theorem rowValues_ok_22 (s : Fin 14) : rowCount s (22 : ℤ) = rowValues_22 s := by
  fin_cases s
  · exact row_22_0
  · exact row_22_1
  · exact row_22_2
  · exact row_22_3
  · exact row_22_4
  · exact row_22_5
  · exact row_22_6
  · exact row_22_7
  · exact row_22_8
  · exact row_22_9
  · exact row_22_10
  · exact row_22_11
  · exact row_22_12
  · exact row_22_13

theorem S_base30_16 : SN (22 : ℤ) = b 22 := by
  calc
    SN (22 : ℤ) = ∑ s : Fin 14, rowValues_22 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_22 s
    _ = b 22 := by decide +kernel

theorem row_23_0 : rowCount 0 (23 : ℤ) = 8 := by decide +kernel
theorem row_23_1 : rowCount 1 (23 : ℤ) = 10 := by decide +kernel
theorem row_23_2 : rowCount 2 (23 : ℤ) = 9 := by decide +kernel
theorem row_23_3 : rowCount 3 (23 : ℤ) = 6 := by decide +kernel
theorem row_23_4 : rowCount 4 (23 : ℤ) = 16 := by decide +kernel
theorem row_23_5 : rowCount 5 (23 : ℤ) = 9 := by decide +kernel
theorem row_23_6 : rowCount 6 (23 : ℤ) = 7 := by decide +kernel
theorem row_23_7 : rowCount 7 (23 : ℤ) = 5 := by decide +kernel
theorem row_23_8 : rowCount 8 (23 : ℤ) = 12 := by decide +kernel
theorem row_23_9 : rowCount 9 (23 : ℤ) = 8 := by decide +kernel
theorem row_23_10 : rowCount 10 (23 : ℤ) = 9 := by decide +kernel
theorem row_23_11 : rowCount 11 (23 : ℤ) = 9 := by decide +kernel
theorem row_23_12 : rowCount 12 (23 : ℤ) = 11 := by decide +kernel
theorem row_23_13 : rowCount 13 (23 : ℤ) = 8 := by decide +kernel

def rowValues_23 (s : Fin 14) : ℕ := [8, 10, 9, 6, 16, 9, 7, 5, 12, 8, 9, 9, 11, 8].getD s.val 0

theorem rowValues_ok_23 (s : Fin 14) : rowCount s (23 : ℤ) = rowValues_23 s := by
  fin_cases s
  · exact row_23_0
  · exact row_23_1
  · exact row_23_2
  · exact row_23_3
  · exact row_23_4
  · exact row_23_5
  · exact row_23_6
  · exact row_23_7
  · exact row_23_8
  · exact row_23_9
  · exact row_23_10
  · exact row_23_11
  · exact row_23_12
  · exact row_23_13

theorem S_base30_17 : SN (23 : ℤ) = b 23 := by
  calc
    SN (23 : ℤ) = ∑ s : Fin 14, rowValues_23 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_23 s
    _ = b 23 := by decide +kernel

theorem row_24_0 : rowCount 0 (24 : ℤ) = 10 := by decide +kernel
theorem row_24_1 : rowCount 1 (24 : ℤ) = 7 := by decide +kernel
theorem row_24_2 : rowCount 2 (24 : ℤ) = 10 := by decide +kernel
theorem row_24_3 : rowCount 3 (24 : ℤ) = 14 := by decide +kernel
theorem row_24_4 : rowCount 4 (24 : ℤ) = 8 := by decide +kernel
theorem row_24_5 : rowCount 5 (24 : ℤ) = 10 := by decide +kernel
theorem row_24_6 : rowCount 6 (24 : ℤ) = 12 := by decide +kernel
theorem row_24_7 : rowCount 7 (24 : ℤ) = 14 := by decide +kernel
theorem row_24_8 : rowCount 8 (24 : ℤ) = 5 := by decide +kernel
theorem row_24_9 : rowCount 9 (24 : ℤ) = 11 := by decide +kernel
theorem row_24_10 : rowCount 10 (24 : ℤ) = 9 := by decide +kernel
theorem row_24_11 : rowCount 11 (24 : ℤ) = 10 := by decide +kernel
theorem row_24_12 : rowCount 12 (24 : ℤ) = 6 := by decide +kernel
theorem row_24_13 : rowCount 13 (24 : ℤ) = 10 := by decide +kernel

def rowValues_24 (s : Fin 14) : ℕ := [10, 7, 10, 14, 8, 10, 12, 14, 5, 11, 9, 10, 6, 10].getD s.val 0

theorem rowValues_ok_24 (s : Fin 14) : rowCount s (24 : ℤ) = rowValues_24 s := by
  fin_cases s
  · exact row_24_0
  · exact row_24_1
  · exact row_24_2
  · exact row_24_3
  · exact row_24_4
  · exact row_24_5
  · exact row_24_6
  · exact row_24_7
  · exact row_24_8
  · exact row_24_9
  · exact row_24_10
  · exact row_24_11
  · exact row_24_12
  · exact row_24_13

theorem S_base30_18 : SN (24 : ℤ) = b 24 := by
  calc
    SN (24 : ℤ) = ∑ s : Fin 14, rowValues_24 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_24 s
    _ = b 24 := by decide +kernel

theorem row_25_0 : rowCount 0 (25 : ℤ) = 10 := by decide +kernel
theorem row_25_1 : rowCount 1 (25 : ℤ) = 11 := by decide +kernel
theorem row_25_2 : rowCount 2 (25 : ℤ) = 11 := by decide +kernel
theorem row_25_3 : rowCount 3 (25 : ℤ) = 6 := by decide +kernel
theorem row_25_4 : rowCount 4 (25 : ℤ) = 12 := by decide +kernel
theorem row_25_5 : rowCount 5 (25 : ℤ) = 11 := by decide +kernel
theorem row_25_6 : rowCount 6 (25 : ℤ) = 10 := by decide +kernel
theorem row_25_7 : rowCount 7 (25 : ℤ) = 8 := by decide +kernel
theorem row_25_8 : rowCount 8 (25 : ℤ) = 14 := by decide +kernel
theorem row_25_9 : rowCount 9 (25 : ℤ) = 10 := by decide +kernel
theorem row_25_10 : rowCount 10 (25 : ℤ) = 9 := by decide +kernel
theorem row_25_11 : rowCount 11 (25 : ℤ) = 8 := by decide +kernel
theorem row_25_12 : rowCount 12 (25 : ℤ) = 13 := by decide +kernel
theorem row_25_13 : rowCount 13 (25 : ℤ) = 6 := by decide +kernel

def rowValues_25 (s : Fin 14) : ℕ := [10, 11, 11, 6, 12, 11, 10, 8, 14, 10, 9, 8, 13, 6].getD s.val 0

theorem rowValues_ok_25 (s : Fin 14) : rowCount s (25 : ℤ) = rowValues_25 s := by
  fin_cases s
  · exact row_25_0
  · exact row_25_1
  · exact row_25_2
  · exact row_25_3
  · exact row_25_4
  · exact row_25_5
  · exact row_25_6
  · exact row_25_7
  · exact row_25_8
  · exact row_25_9
  · exact row_25_10
  · exact row_25_11
  · exact row_25_12
  · exact row_25_13

theorem S_base30_19 : SN (25 : ℤ) = b 25 := by
  calc
    SN (25 : ℤ) = ∑ s : Fin 14, rowValues_25 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_25 s
    _ = b 25 := by decide +kernel

theorem row_26_0 : rowCount 0 (26 : ℤ) = 10 := by decide +kernel
theorem row_26_1 : rowCount 1 (26 : ℤ) = 9 := by decide +kernel
theorem row_26_2 : rowCount 2 (26 : ℤ) = 10 := by decide +kernel
theorem row_26_3 : rowCount 3 (26 : ℤ) = 14 := by decide +kernel
theorem row_26_4 : rowCount 4 (26 : ℤ) = 8 := by decide +kernel
theorem row_26_5 : rowCount 5 (26 : ℤ) = 10 := by decide +kernel
theorem row_26_6 : rowCount 6 (26 : ℤ) = 11 := by decide +kernel
theorem row_26_7 : rowCount 7 (26 : ℤ) = 12 := by decide +kernel
theorem row_26_8 : rowCount 8 (26 : ℤ) = 7 := by decide +kernel
theorem row_26_9 : rowCount 9 (26 : ℤ) = 9 := by decide +kernel
theorem row_26_10 : rowCount 10 (26 : ℤ) = 11 := by decide +kernel
theorem row_26_11 : rowCount 11 (26 : ℤ) = 11 := by decide +kernel
theorem row_26_12 : rowCount 12 (26 : ℤ) = 7 := by decide +kernel
theorem row_26_13 : rowCount 13 (26 : ℤ) = 16 := by decide +kernel

def rowValues_26 (s : Fin 14) : ℕ := [10, 9, 10, 14, 8, 10, 11, 12, 7, 9, 11, 11, 7, 16].getD s.val 0

theorem rowValues_ok_26 (s : Fin 14) : rowCount s (26 : ℤ) = rowValues_26 s := by
  fin_cases s
  · exact row_26_0
  · exact row_26_1
  · exact row_26_2
  · exact row_26_3
  · exact row_26_4
  · exact row_26_5
  · exact row_26_6
  · exact row_26_7
  · exact row_26_8
  · exact row_26_9
  · exact row_26_10
  · exact row_26_11
  · exact row_26_12
  · exact row_26_13

theorem S_base30_20 : SN (26 : ℤ) = b 26 := by
  calc
    SN (26 : ℤ) = ∑ s : Fin 14, rowValues_26 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_26 s
    _ = b 26 := by decide +kernel

theorem row_27_0 : rowCount 0 (27 : ℤ) = 12 := by decide +kernel
theorem row_27_1 : rowCount 1 (27 : ℤ) = 14 := by decide +kernel
theorem row_27_2 : rowCount 2 (27 : ℤ) = 10 := by decide +kernel
theorem row_27_3 : rowCount 3 (27 : ℤ) = 8 := by decide +kernel
theorem row_27_4 : rowCount 4 (27 : ℤ) = 12 := by decide +kernel
theorem row_27_5 : rowCount 5 (27 : ℤ) = 10 := by decide +kernel
theorem row_27_6 : rowCount 6 (27 : ℤ) = 8 := by decide +kernel
theorem row_27_7 : rowCount 7 (27 : ℤ) = 7 := by decide +kernel
theorem row_27_8 : rowCount 8 (27 : ℤ) = 14 := by decide +kernel
theorem row_27_9 : rowCount 9 (27 : ℤ) = 11 := by decide +kernel
theorem row_27_10 : rowCount 10 (27 : ℤ) = 12 := by decide +kernel
theorem row_27_11 : rowCount 11 (27 : ℤ) = 12 := by decide +kernel
theorem row_27_12 : rowCount 12 (27 : ℤ) = 16 := by decide +kernel
theorem row_27_13 : rowCount 13 (27 : ℤ) = 6 := by decide +kernel

def rowValues_27 (s : Fin 14) : ℕ := [12, 14, 10, 8, 12, 10, 8, 7, 14, 11, 12, 12, 16, 6].getD s.val 0

theorem rowValues_ok_27 (s : Fin 14) : rowCount s (27 : ℤ) = rowValues_27 s := by
  fin_cases s
  · exact row_27_0
  · exact row_27_1
  · exact row_27_2
  · exact row_27_3
  · exact row_27_4
  · exact row_27_5
  · exact row_27_6
  · exact row_27_7
  · exact row_27_8
  · exact row_27_9
  · exact row_27_10
  · exact row_27_11
  · exact row_27_12
  · exact row_27_13

theorem S_base30_21 : SN (27 : ℤ) = b 27 := by
  calc
    SN (27 : ℤ) = ∑ s : Fin 14, rowValues_27 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_27 s
    _ = b 27 := by decide +kernel

theorem row_28_0 : rowCount 0 (28 : ℤ) = 11 := by decide +kernel
theorem row_28_1 : rowCount 1 (28 : ℤ) = 9 := by decide +kernel
theorem row_28_2 : rowCount 2 (28 : ℤ) = 11 := by decide +kernel
theorem row_28_3 : rowCount 3 (28 : ℤ) = 14 := by decide +kernel
theorem row_28_4 : rowCount 4 (28 : ℤ) = 8 := by decide +kernel
theorem row_28_5 : rowCount 5 (28 : ℤ) = 11 := by decide +kernel
theorem row_28_6 : rowCount 6 (28 : ℤ) = 13 := by decide +kernel
theorem row_28_7 : rowCount 7 (28 : ℤ) = 15 := by decide +kernel
theorem row_28_8 : rowCount 8 (28 : ℤ) = 8 := by decide +kernel
theorem row_28_9 : rowCount 9 (28 : ℤ) = 11 := by decide +kernel
theorem row_28_10 : rowCount 10 (28 : ℤ) = 11 := by decide +kernel
theorem row_28_11 : rowCount 11 (28 : ℤ) = 11 := by decide +kernel
theorem row_28_12 : rowCount 12 (28 : ℤ) = 7 := by decide +kernel
theorem row_28_13 : rowCount 13 (28 : ℤ) = 16 := by decide +kernel

def rowValues_28 (s : Fin 14) : ℕ := [11, 9, 11, 14, 8, 11, 13, 15, 8, 11, 11, 11, 7, 16].getD s.val 0

theorem rowValues_ok_28 (s : Fin 14) : rowCount s (28 : ℤ) = rowValues_28 s := by
  fin_cases s
  · exact row_28_0
  · exact row_28_1
  · exact row_28_2
  · exact row_28_3
  · exact row_28_4
  · exact row_28_5
  · exact row_28_6
  · exact row_28_7
  · exact row_28_8
  · exact row_28_9
  · exact row_28_10
  · exact row_28_11
  · exact row_28_12
  · exact row_28_13

theorem S_base30_22 : SN (28 : ℤ) = b 28 := by
  calc
    SN (28 : ℤ) = ∑ s : Fin 14, rowValues_28 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_28 s
    _ = b 28 := by decide +kernel

theorem row_29_0 : rowCount 0 (29 : ℤ) = 11 := by decide +kernel
theorem row_29_1 : rowCount 1 (29 : ℤ) = 13 := by decide +kernel
theorem row_29_2 : rowCount 2 (29 : ℤ) = 12 := by decide +kernel
theorem row_29_3 : rowCount 3 (29 : ℤ) = 8 := by decide +kernel
theorem row_29_4 : rowCount 4 (29 : ℤ) = 16 := by decide +kernel
theorem row_29_5 : rowCount 5 (29 : ℤ) = 12 := by decide +kernel
theorem row_29_6 : rowCount 6 (29 : ℤ) = 10 := by decide +kernel
theorem row_29_7 : rowCount 7 (29 : ℤ) = 8 := by decide +kernel
theorem row_29_8 : rowCount 8 (29 : ℤ) = 15 := by decide +kernel
theorem row_29_9 : rowCount 9 (29 : ℤ) = 12 := by decide +kernel
theorem row_29_10 : rowCount 10 (29 : ℤ) = 11 := by decide +kernel
theorem row_29_11 : rowCount 11 (29 : ℤ) = 11 := by decide +kernel
theorem row_29_12 : rowCount 12 (29 : ℤ) = 15 := by decide +kernel
theorem row_29_13 : rowCount 13 (29 : ℤ) = 8 := by decide +kernel

def rowValues_29 (s : Fin 14) : ℕ := [11, 13, 12, 8, 16, 12, 10, 8, 15, 12, 11, 11, 15, 8].getD s.val 0

theorem rowValues_ok_29 (s : Fin 14) : rowCount s (29 : ℤ) = rowValues_29 s := by
  fin_cases s
  · exact row_29_0
  · exact row_29_1
  · exact row_29_2
  · exact row_29_3
  · exact row_29_4
  · exact row_29_5
  · exact row_29_6
  · exact row_29_7
  · exact row_29_8
  · exact row_29_9
  · exact row_29_10
  · exact row_29_11
  · exact row_29_12
  · exact row_29_13

theorem S_base30_23 : SN (29 : ℤ) = b 29 := by
  calc
    SN (29 : ℤ) = ∑ s : Fin 14, rowValues_29 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_29 s
    _ = b 29 := by decide +kernel

theorem row_30_0 : rowCount 0 (30 : ℤ) = 12 := by decide +kernel
theorem row_30_1 : rowCount 1 (30 : ℤ) = 10 := by decide +kernel
theorem row_30_2 : rowCount 2 (30 : ℤ) = 12 := by decide +kernel
theorem row_30_3 : rowCount 3 (30 : ℤ) = 16 := by decide +kernel
theorem row_30_4 : rowCount 4 (30 : ℤ) = 8 := by decide +kernel
theorem row_30_5 : rowCount 5 (30 : ℤ) = 12 := by decide +kernel
theorem row_30_6 : rowCount 6 (30 : ℤ) = 14 := by decide +kernel
theorem row_30_7 : rowCount 7 (30 : ℤ) = 16 := by decide +kernel
theorem row_30_8 : rowCount 8 (30 : ℤ) = 8 := by decide +kernel
theorem row_30_9 : rowCount 9 (30 : ℤ) = 12 := by decide +kernel
theorem row_30_10 : rowCount 10 (30 : ℤ) = 12 := by decide +kernel
theorem row_30_11 : rowCount 11 (30 : ℤ) = 12 := by decide +kernel
theorem row_30_12 : rowCount 12 (30 : ℤ) = 8 := by decide +kernel
theorem row_30_13 : rowCount 13 (30 : ℤ) = 16 := by decide +kernel

def rowValues_30 (s : Fin 14) : ℕ := [12, 10, 12, 16, 8, 12, 14, 16, 8, 12, 12, 12, 8, 16].getD s.val 0

theorem rowValues_ok_30 (s : Fin 14) : rowCount s (30 : ℤ) = rowValues_30 s := by
  fin_cases s
  · exact row_30_0
  · exact row_30_1
  · exact row_30_2
  · exact row_30_3
  · exact row_30_4
  · exact row_30_5
  · exact row_30_6
  · exact row_30_7
  · exact row_30_8
  · exact row_30_9
  · exact row_30_10
  · exact row_30_11
  · exact row_30_12
  · exact row_30_13

theorem S_base30_24 : SN (30 : ℤ) = b 30 := by
  calc
    SN (30 : ℤ) = ∑ s : Fin 14, rowValues_30 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_30 s
    _ = b 30 := by decide +kernel

theorem row_31_0 : rowCount 0 (31 : ℤ) = 13 := by decide +kernel
theorem row_31_1 : rowCount 1 (31 : ℤ) = 15 := by decide +kernel
theorem row_31_2 : rowCount 2 (31 : ℤ) = 12 := by decide +kernel
theorem row_31_3 : rowCount 3 (31 : ℤ) = 8 := by decide +kernel
theorem row_31_4 : rowCount 4 (31 : ℤ) = 16 := by decide +kernel
theorem row_31_5 : rowCount 5 (31 : ℤ) = 12 := by decide +kernel
theorem row_31_6 : rowCount 6 (31 : ℤ) = 10 := by decide +kernel
theorem row_31_7 : rowCount 7 (31 : ℤ) = 8 := by decide +kernel
theorem row_31_8 : rowCount 8 (31 : ℤ) = 17 := by decide +kernel
theorem row_31_9 : rowCount 9 (31 : ℤ) = 12 := by decide +kernel
theorem row_31_10 : rowCount 10 (31 : ℤ) = 13 := by decide +kernel
theorem row_31_11 : rowCount 11 (31 : ℤ) = 13 := by decide +kernel
theorem row_31_12 : rowCount 12 (31 : ℤ) = 17 := by decide +kernel
theorem row_31_13 : rowCount 13 (31 : ℤ) = 8 := by decide +kernel

def rowValues_31 (s : Fin 14) : ℕ := [13, 15, 12, 8, 16, 12, 10, 8, 17, 12, 13, 13, 17, 8].getD s.val 0

theorem rowValues_ok_31 (s : Fin 14) : rowCount s (31 : ℤ) = rowValues_31 s := by
  fin_cases s
  · exact row_31_0
  · exact row_31_1
  · exact row_31_2
  · exact row_31_3
  · exact row_31_4
  · exact row_31_5
  · exact row_31_6
  · exact row_31_7
  · exact row_31_8
  · exact row_31_9
  · exact row_31_10
  · exact row_31_11
  · exact row_31_12
  · exact row_31_13

theorem S_base30_25 : SN (31 : ℤ) = b 31 := by
  calc
    SN (31 : ℤ) = ∑ s : Fin 14, rowValues_31 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_31 s
    _ = b 31 := by decide +kernel

theorem row_32_0 : rowCount 0 (32 : ℤ) = 12 := by decide +kernel
theorem row_32_1 : rowCount 1 (32 : ℤ) = 11 := by decide +kernel
theorem row_32_2 : rowCount 2 (32 : ℤ) = 12 := by decide +kernel
theorem row_32_3 : rowCount 3 (32 : ℤ) = 18 := by decide +kernel
theorem row_32_4 : rowCount 4 (32 : ℤ) = 8 := by decide +kernel
theorem row_32_5 : rowCount 5 (32 : ℤ) = 13 := by decide +kernel
theorem row_32_6 : rowCount 6 (32 : ℤ) = 15 := by decide +kernel
theorem row_32_7 : rowCount 7 (32 : ℤ) = 17 := by decide +kernel
theorem row_32_8 : rowCount 8 (32 : ℤ) = 8 := by decide +kernel
theorem row_32_9 : rowCount 9 (32 : ℤ) = 13 := by decide +kernel
theorem row_32_10 : rowCount 10 (32 : ℤ) = 13 := by decide +kernel
theorem row_32_11 : rowCount 11 (32 : ℤ) = 13 := by decide +kernel
theorem row_32_12 : rowCount 12 (32 : ℤ) = 9 := by decide +kernel
theorem row_32_13 : rowCount 13 (32 : ℤ) = 16 := by decide +kernel

def rowValues_32 (s : Fin 14) : ℕ := [12, 11, 12, 18, 8, 13, 15, 17, 8, 13, 13, 13, 9, 16].getD s.val 0

theorem rowValues_ok_32 (s : Fin 14) : rowCount s (32 : ℤ) = rowValues_32 s := by
  fin_cases s
  · exact row_32_0
  · exact row_32_1
  · exact row_32_2
  · exact row_32_3
  · exact row_32_4
  · exact row_32_5
  · exact row_32_6
  · exact row_32_7
  · exact row_32_8
  · exact row_32_9
  · exact row_32_10
  · exact row_32_11
  · exact row_32_12
  · exact row_32_13

theorem S_base30_26 : SN (32 : ℤ) = b 32 := by
  calc
    SN (32 : ℤ) = ∑ s : Fin 14, rowValues_32 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_32 s
    _ = b 32 := by decide +kernel

theorem row_33_0 : rowCount 0 (33 : ℤ) = 13 := by decide +kernel
theorem row_33_1 : rowCount 1 (33 : ℤ) = 14 := by decide +kernel
theorem row_33_2 : rowCount 2 (33 : ℤ) = 15 := by decide +kernel
theorem row_33_3 : rowCount 3 (33 : ℤ) = 8 := by decide +kernel
theorem row_33_4 : rowCount 4 (33 : ℤ) = 20 := by decide +kernel
theorem row_33_5 : rowCount 5 (33 : ℤ) = 14 := by decide +kernel
theorem row_33_6 : rowCount 6 (33 : ℤ) = 11 := by decide +kernel
theorem row_33_7 : rowCount 7 (33 : ℤ) = 9 := by decide +kernel
theorem row_33_8 : rowCount 8 (33 : ℤ) = 18 := by decide +kernel
theorem row_33_9 : rowCount 9 (33 : ℤ) = 13 := by decide +kernel
theorem row_33_10 : rowCount 10 (33 : ℤ) = 12 := by decide +kernel
theorem row_33_11 : rowCount 11 (33 : ℤ) = 12 := by decide +kernel
theorem row_33_12 : rowCount 12 (33 : ℤ) = 16 := by decide +kernel
theorem row_33_13 : rowCount 13 (33 : ℤ) = 10 := by decide +kernel

def rowValues_33 (s : Fin 14) : ℕ := [13, 14, 15, 8, 20, 14, 11, 9, 18, 13, 12, 12, 16, 10].getD s.val 0

theorem rowValues_ok_33 (s : Fin 14) : rowCount s (33 : ℤ) = rowValues_33 s := by
  fin_cases s
  · exact row_33_0
  · exact row_33_1
  · exact row_33_2
  · exact row_33_3
  · exact row_33_4
  · exact row_33_5
  · exact row_33_6
  · exact row_33_7
  · exact row_33_8
  · exact row_33_9
  · exact row_33_10
  · exact row_33_11
  · exact row_33_12
  · exact row_33_13

theorem S_base30_27 : SN (33 : ℤ) = b 33 := by
  calc
    SN (33 : ℤ) = ∑ s : Fin 14, rowValues_33 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_33 s
    _ = b 33 := by decide +kernel

theorem row_34_0 : rowCount 0 (34 : ℤ) = 14 := by decide +kernel
theorem row_34_1 : rowCount 1 (34 : ℤ) = 11 := by decide +kernel
theorem row_34_2 : rowCount 2 (34 : ℤ) = 14 := by decide +kernel
theorem row_34_3 : rowCount 3 (34 : ℤ) = 18 := by decide +kernel
theorem row_34_4 : rowCount 4 (34 : ℤ) = 8 := by decide +kernel
theorem row_34_5 : rowCount 5 (34 : ℤ) = 14 := by decide +kernel
theorem row_34_6 : rowCount 6 (34 : ℤ) = 17 := by decide +kernel
theorem row_34_7 : rowCount 7 (34 : ℤ) = 20 := by decide +kernel
theorem row_34_8 : rowCount 8 (34 : ℤ) = 9 := by decide +kernel
theorem row_34_9 : rowCount 9 (34 : ℤ) = 15 := by decide +kernel
theorem row_34_10 : rowCount 10 (34 : ℤ) = 13 := by decide +kernel
theorem row_34_11 : rowCount 11 (34 : ℤ) = 13 := by decide +kernel
theorem row_34_12 : rowCount 12 (34 : ℤ) = 9 := by decide +kernel
theorem row_34_13 : rowCount 13 (34 : ℤ) = 16 := by decide +kernel

def rowValues_34 (s : Fin 14) : ℕ := [14, 11, 14, 18, 8, 14, 17, 20, 9, 15, 13, 13, 9, 16].getD s.val 0

theorem rowValues_ok_34 (s : Fin 14) : rowCount s (34 : ℤ) = rowValues_34 s := by
  fin_cases s
  · exact row_34_0
  · exact row_34_1
  · exact row_34_2
  · exact row_34_3
  · exact row_34_4
  · exact row_34_5
  · exact row_34_6
  · exact row_34_7
  · exact row_34_8
  · exact row_34_9
  · exact row_34_10
  · exact row_34_11
  · exact row_34_12
  · exact row_34_13

theorem S_base30_28 : SN (34 : ℤ) = b 34 := by
  calc
    SN (34 : ℤ) = ∑ s : Fin 14, rowValues_34 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_34 s
    _ = b 34 := by decide +kernel

theorem row_35_0 : rowCount 0 (35 : ℤ) = 13 := by decide +kernel
theorem row_35_1 : rowCount 1 (35 : ℤ) = 17 := by decide +kernel
theorem row_35_2 : rowCount 2 (35 : ℤ) = 13 := by decide +kernel
theorem row_35_3 : rowCount 3 (35 : ℤ) = 10 := by decide +kernel
theorem row_35_4 : rowCount 4 (35 : ℤ) = 20 := by decide +kernel
theorem row_35_5 : rowCount 5 (35 : ℤ) = 13 := by decide +kernel
theorem row_35_6 : rowCount 6 (35 : ℤ) = 11 := by decide +kernel
theorem row_35_7 : rowCount 7 (35 : ℤ) = 8 := by decide +kernel
theorem row_35_8 : rowCount 8 (35 : ℤ) = 18 := by decide +kernel
theorem row_35_9 : rowCount 9 (35 : ℤ) = 13 := by decide +kernel
theorem row_35_10 : rowCount 10 (35 : ℤ) = 15 := by decide +kernel
theorem row_35_11 : rowCount 11 (35 : ℤ) = 14 := by decide +kernel
theorem row_35_12 : rowCount 12 (35 : ℤ) = 19 := by decide +kernel
theorem row_35_13 : rowCount 13 (35 : ℤ) = 10 := by decide +kernel

def rowValues_35 (s : Fin 14) : ℕ := [13, 17, 13, 10, 20, 13, 11, 8, 18, 13, 15, 14, 19, 10].getD s.val 0

theorem rowValues_ok_35 (s : Fin 14) : rowCount s (35 : ℤ) = rowValues_35 s := by
  fin_cases s
  · exact row_35_0
  · exact row_35_1
  · exact row_35_2
  · exact row_35_3
  · exact row_35_4
  · exact row_35_5
  · exact row_35_6
  · exact row_35_7
  · exact row_35_8
  · exact row_35_9
  · exact row_35_10
  · exact row_35_11
  · exact row_35_12
  · exact row_35_13

theorem S_base30_29 : SN (35 : ℤ) = b 35 := by
  calc
    SN (35 : ℤ) = ∑ s : Fin 14, rowValues_35 s := by
      apply Finset.sum_congr rfl
      intro s _
      exact rowValues_ok_35 s
    _ = b 35 := by decide +kernel

theorem S_base30 : ∀ r : Fin 30, SN ((r.val + 6 : ℕ) : ℤ) = b (r.val + 6) := by
  intro r
  fin_cases r
  · exact S_base30_0
  · exact S_base30_1
  · exact S_base30_2
  · exact S_base30_3
  · exact S_base30_4
  · exact S_base30_5
  · exact S_base30_6
  · exact S_base30_7
  · exact S_base30_8
  · exact S_base30_9
  · exact S_base30_10
  · exact S_base30_11
  · exact S_base30_12
  · exact S_base30_13
  · exact S_base30_14
  · exact S_base30_15
  · exact S_base30_16
  · exact S_base30_17
  · exact S_base30_18
  · exact S_base30_19
  · exact S_base30_20
  · exact S_base30_21
  · exact S_base30_22
  · exact S_base30_23
  · exact S_base30_24
  · exact S_base30_25
  · exact S_base30_26
  · exact S_base30_27
  · exact S_base30_28
  · exact S_base30_29

