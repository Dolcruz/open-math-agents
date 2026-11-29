/- UNCHECKED DRAFT: workspace failed before compile. Not submission-ready. -/
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HarshadCertificate

def ds (n : ℕ) : ℕ := (Nat.digits 10 n).sum
def dl (n : ℕ) : ℕ := (Nat.digits 10 n).length

theorem ofDigits_le_sum_mul_pow {b : ℕ} (hb : 1 ≤ b) (L : List ℕ) :
    Nat.ofDigits b L ≤ L.sum * b ^ (L.length - 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons c L =>
      have hp : 0 < b ^ (L.length + 1) := pow_pos (by omega) _
      have ha : a ≤ a * b ^ (L.length + 1) := Nat.le_mul_of_pos_right a hp
      have ht : b * Nat.ofDigits b (c :: L) ≤ (c :: L).sum * b ^ (L.length + 1) := by
        calc
          _ ≤ b * ((c :: L).sum * b ^ ((c :: L).length - 1)) := Nat.mul_le_mul_left b ih
          _ = _ := by simp only [List.length_cons, Nat.add_sub_cancel, pow_succ]; ring
      calc
        Nat.ofDigits b (a :: c :: L) = a + b * Nat.ofDigits b (c :: L) := rfl
        _ ≤ a * b ^ (L.length + 1) + (c :: L).sum * b ^ (L.length + 1) :=
          Nat.add_le_add ha ht
        _ = (a :: c :: L).sum * b ^ ((a :: c :: L).length - 1) := by
          simp only [List.sum_cons, List.length_cons, Nat.add_sub_cancel]
          ring

theorem weighted_digit_bound (b n : ℕ) (hb : 1 ≤ b) :
    n ≤ (Nat.digits b n).sum * b ^ ((Nat.digits b n).length - 1) := by
  simpa only [Nat.ofDigits_digits] using ofDigits_le_sum_mul_pow hb (Nat.digits b n)

theorem digit_sum_pos {b n : ℕ} (hb : 1 ≤ b) (hn : 0 < n) :
    0 < (Nat.digits b n).sum := by
  have h := weighted_digit_bound b n hb
  by_contra hs
  have hz : (Nat.digits b n).sum = 0 := by omega
  simp only [hz, zero_mul] at h
  omega

theorem digit_sum_base_pow {b : ℕ} (hb : 1 < b) (k : ℕ) :
    (Nat.digits b (b ^ k)).sum = 1 := by
  have h := Nat.digits_base_pow_mul (b := b) (k := k) hb (m := 1) (by decide)
  simpa [Nat.digits_of_lt b 1 (by decide) hb, List.sum_append] using congrArg List.sum h

theorem ds_pos {n : ℕ} (hn : 0 < n) : 0 < ds n :=
  digit_sum_pos (by decide) hn

theorem weighted_bound (n : ℕ) : n ≤ ds n * 10 ^ (dl n - 1) :=
  weighted_digit_bound 10 n (by decide)

@[simp] theorem ds_pow_ten (k : ℕ) : ds (10 ^ k) = 1 :=
  digit_sum_base_pow (by decide) k

theorem step_dl_lt {n m : ℕ} (hn : 0 < n) (hstep : n = m * ds n)
    (hm : 1 < ds m) : dl m < dl n := by
  have hds : 0 < ds n := ds_pos hn
  have hbound : m * ds n ≤ ds n * 10 ^ (dl n - 1) := by
    calc
      _ = n := hstep.symm
      _ ≤ _ := weighted_bound n
  have hmle : m ≤ 10 ^ (dl n - 1) := by nlinarith
  have hmlt : m < 10 ^ (dl n - 1) := by
    by_contra h
    have heq : m = 10 ^ (dl n - 1) := by omega
    rw [heq, ds_pow_ten] at hm
    omega
  have hd : dl m ≤ dl n - 1 :=
    (Nat.digits_length_le_iff (b := 10) (k := dl n - 1) (by decide) m).2 hmlt
  have hdn : 0 < dl n := by
    change 0 < (Nat.digits 10 n).length
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  omega

theorem ds_mul_pow10 (n k : ℕ) : ds (n * 10 ^ k) = ds n := by
  by_cases hn : n = 0
  · simp [hn, ds]
  have h := Nat.digits_base_pow_mul (b := 10) (k := k) (by decide)
    (m := n) (by omega)
  simpa [ds, Nat.mul_comm, List.sum_append] using congrArg List.sum h

theorem dl_mul_pow10 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    dl (n * 10 ^ k) = dl n + k := by
  have h := Nat.digits_base_pow_mul (b := 10) (k := k) (by decide) hn
  simpa [dl, Nat.mul_comm, Nat.add_comm] using congrArg List.length h

end HarshadCertificate

#print axioms HarshadCertificate.step_dl_lt
