import Mathlib

/-! Carry obstructions at the linear cyclotomic factors of a monomial family. -/

namespace Erdos396Cyclotomic

open Finset

private theorem half_sum {p : ℕ} (d : ℕ → ℕ) (s : ℕ)
    (small : ∀ i < s, 2*d i < p) :
    2*(∑ i ∈ range s, d i*p^i) < p^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have old := ih (fun i hi => small i (Nat.lt_succ_of_lt hi))
    have digit := Nat.mul_le_mul_right (p^s) (Nat.succ_le_of_lt (small s (by omega)))
    rw [sum_range_succ, pow_succ]
    nlinarith only [old,digit]

theorem no_carry_of_small_digits {p : ℕ} (hp : 0 < p) (d : ℕ → ℕ) (s : ℕ)
    (small : ∀ i < s, 2*d i < p) (a : ℕ) :
    2*((∑ i ∈ range s, d i*p^i) % p^a) < p^a := by
  induction s with
  | zero => simpa using pow_pos hp a
  | succ s ih =>
    by_cases ha : a ≤ s
    · have dvd : p^a ∣ d s*p^s := dvd_mul_of_dvd_right (pow_dvd_pow p ha) _
      rw [sum_range_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, add_zero, Nat.mod_mod]
      exact ih (fun i hi => small i (by omega))
    · have bound := half_sum d (s+1) small
      have trunc := Nat.mul_le_mul_left 2 (Nat.mod_le (∑ i ∈ range (s+1), d i*p^i) (p^a))
      exact (lt_of_le_of_lt trunc bound).trans_le (Nat.pow_le_pow_right hp (by omega))

private theorem expansion (j b p m : ℕ) :
    (∑ i ∈ range (m+1), (j*m.choose i*b^i)*p^i) = j*(b*p+1)^m := by
  rw [add_pow, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [one_pow,mul_one,mul_pow,Nat.cast_id]
  ring

private theorem minus_one_expansion {j : ℕ} (hj : 0 < j) (b p m : ℕ) :
    (∑ i ∈ range (m+1), (if i=0 then j-1 else j*m.choose i*b^i)*p^i) =
    j*(b*p+1)^m-1 := by
  rw [← expansion, sum_range_succ', sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, pow_zero, Nat.choose_zero_right, mul_one]
  omega

theorem no_carry_at_plus_one {j b p m : ℕ} (hj : 0 < j) (hp : 0 < p)
    (small : ∀ i ≤ m, 2*(j*m.choose i*b^i) < p) (a : ℕ) :
    2*((j*(b*p+1)^m-1)%p^a) < p^a := by
  rw [← minus_one_expansion hj]
  apply no_carry_of_small_digits hp
  intro i hi
  split_ifs with hz
  · subst i
    have h := small 0 (Nat.zero_le _)
    simp at h
    omega
  · exact small i (by omega)

theorem large_cofactor_obstruction {j b p m : ℕ} (hj : 0 < j)
    (hmb : m ≤ b) (large : 2*j*b^m < p) (a : ℕ) :
    2*((j*(b*p+1)^m-1)%p^a) < p^a := by
  apply no_carry_at_plus_one hj (by omega)
  intro i hi
  have hchoose : m.choose i ≤ b^(m-i) := by
    rw [← Nat.choose_symm hi]
    exact (Nat.choose_le_pow m (m-i)).trans (Nat.pow_le_pow_left hmb _)
  have hpow := Nat.mul_le_mul_right (b^i) hchoose
  rw [← pow_add, Nat.sub_add_cancel hi] at hpow
  calc
    2*(j*m.choose i*b^i) = (2*j)*(m.choose i*b^i) := by ring
    _ ≤ (2*j)*b^m := Nat.mul_le_mul_left _ hpow
    _ < p := large

theorem central_valuation_zero {n p : ℕ} (hp : p.Prime)
    (free : ∀ a : ℕ, 2*(n%p^a) < p^a) : n.centralBinom.factorization p = 0 := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose hp (show n ≤ n+n by omega) (Nat.lt_succ_self _)]
  simp only [Nat.add_sub_cancel_left]
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro a _
  have := free a
  omega

theorem predecessor_prime_blocks_window {j b p m L : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hjL : j ≤ L) (hmb : m ≤ b) (large : 2*j*b^m < p) :
    let n := j*(b*p+1)^m-1
    ¬ n.descFactorial L ∣ n.centralBinom := by
  intro n div
  have positive : 0 < j*(b*p+1)^m := Nat.mul_pos hj (pow_pos (by omega) _)
  have mod_one : (b*p+1)^m ≡ 1 [MOD p] := by
    have h : b*p+1 ≡ 1 [MOD p] := by simp [Nat.ModEq]
    simpa using h.pow m
  have congr := mod_one.mul_left j
  have shift : n-(j-1) = j*(b*p+1)^m-j := by dsimp [n]; omega
  have jle : j ≤ j*(b*p+1)^m := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hd : p ∣ n-(j-1) := by
    rw [shift]
    apply (Nat.modEq_iff_dvd' jle).mp
    simpa using congr.symm
  have member : n-(j-1) ∣ n.descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun i => n-i) (mem_range.mpr (by omega))
  have bad := hd.trans (member.trans div)
  have hval := hp.factorization_pos_of_dvd (Nat.centralBinom_pos _).ne' bad
  have hz := central_valuation_zero hp (large_cofactor_obstruction hj hmb large)
  change n.centralBinom.factorization p = 0 at hz
  omega

private theorem taylor (x : ℤ) (m : ℕ) :
    ∃ z : ℤ, (1-x)^m = 1-(m:ℤ)*x+x^2*z := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨z*(1-x)+m, by rw [pow_succ,hz]; push_cast; ring⟩

private theorem carry_of_borrow {n Q v r : ℕ} (gap : r < v) (small : 2*v ≤ Q)
    (con : n+v ≡ r [MOD Q]) : Q ≤ 2*(n%Q) := by
  change (n+v)%Q = r%Q at con
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show v<Q by omega),
    Nat.mod_eq_of_lt (show r<Q by omega)] at con
  by_contra! low
  rw [Nat.mod_eq_of_lt (show n%Q+v<Q by omega)] at con
  omega

private theorem reduce_square {n v r B C : ℕ} (dvd : C ∣ B)
    (h : ∃ w : ℤ, ((n+v : ℕ) : ℤ) = (r : ℤ)+(B:ℤ)^2*w) :
    n+v ≡ r [MOD B*C] := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨k,hk⟩ := dvd
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨-(k:ℤ)*w, ?_⟩
  rw [hw,hk]
  push_cast
  ring

/-- Every cut in the next e positions carries at a prime power dividing Y+1. -/
theorem even_power_successor_carries {p e s j b h : ℕ}
    (hj : 0<j) (hb : 0<b) (hh : 0<h) (hs : 0<s) (hse : s≤e)
    (small : 2*(j*(2*h)*b) ≤ p) :
    let n := j*(b*p^e-1)^(2*h)-1
    p^(e+s) ≤ 2*(n%p^(e+s)) := by
  intro n
  let B := p^e
  let v := j*(2*h)*b
  have hv : 0 < v := Nat.mul_pos (Nat.mul_pos hj (by omega)) hb
  change 2*v ≤ p at small
  have hp : 1 < p := by omega
  have hB : 0 < B := pow_pos (by omega) _
  have jv : j ≤ v := (Nat.le_mul_of_pos_right j (by omega : 0<2*h)).trans
    (Nat.le_mul_of_pos_right _ hb)
  have ps : p ≤ p^s := by simpa using Nat.pow_le_pow_right hp.le (show 1 ≤ s by omega)
  have pB : p ≤ B := ps.trans (Nat.pow_le_pow_right hp.le hse)
  have bB : 1 < b*B := (show 1<B by omega).trans_le (Nat.le_mul_of_pos_left B hb)
  have pos : 0 < j*(b*B-1)^(2*h) := Nat.mul_pos hj (pow_pos (by omega) _)
  have square : ∃ w : ℤ, ((n+v*B : ℕ) : ℤ) = ((j-1:ℕ):ℤ)+(B:ℤ)^2*w := by
    obtain ⟨z,hz⟩ := taylor ((b:ℤ)*B) (2*h)
    have same : ((b:ℤ)*B-1)^(2*h) = (1-(b:ℤ)*B)^(2*h) := by
      rw [pow_mul,pow_mul]
      congr 1
      ring
    refine ⟨(j:ℤ)*b^2*z, ?_⟩
    change (((j*(b*B-1)^(2*h)-1+v*B : ℕ) : ℤ)) = _
    push_cast [Nat.cast_sub pos, Nat.cast_sub hj, Nat.cast_sub bB.le]
    dsimp [v]
    rw [same,hz]
    push_cast
    ring
  rw [pow_add]
  apply carry_of_borrow (v := v*B) (r := j-1)
  · have := Nat.le_mul_of_pos_right v hB
    omega
  · have := Nat.mul_le_mul_right B (small.trans ps)
    change 2*(v*B) ≤ B*p^s
    nlinarith only [this]
  · exact reduce_square (pow_dvd_pow p hse) square

theorem even_power_pays {p e j b h : ℕ}
    (hp : p.Prime) (hj : 0<j) (hb : 0<b) (hh : 0<h)
    (small : 2*(j*(2*h)*b) ≤ p) :
    p^e ∣ (j*(b*p^e-1)^(2*h)-1).centralBinom := by
  let n := j*(b*p^e-1)^(2*h)-1
  change p^e ∣ n.centralBinom
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose hp (show n ≤ n+n by omega) (Nat.lt_succ_self _)]
  simp only [Nat.add_sub_cancel_left]
  calc
    e = (Ico (e+1) (2*e+1)).card := by rw [Nat.card_Ico]; omega
    _ ≤ _ := by
      apply card_le_card
      intro a ha
      obtain ⟨lo,hi⟩ := mem_Ico.mp ha
      have carry := even_power_successor_carries (s := a-e) hj hb hh
        (show 0<a-e by omega) (show a-e≤e by omega) small
      change p^(e+(a-e)) ≤ 2*(n%p^(e+(a-e))) at carry
      rw [show e+(a-e)=a by omega] at carry
      have big : p^a ≤ n+n := by
        have := Nat.mod_le n (p^a)
        omega
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le
        (Nat.le_log_of_pow_le hp.one_lt big)⟩, by simpa [two_mul] using carry⟩

#print axioms predecessor_prime_blocks_window
#print axioms even_power_pays

end Erdos396Cyclotomic
