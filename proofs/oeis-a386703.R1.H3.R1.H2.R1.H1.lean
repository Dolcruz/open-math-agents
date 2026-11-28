import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# A modulo-eight obstruction for partitions into distinct parts

Source: https://oeis.org/A386703
Credit: @Dolcruz

The finite Gaussian-binomial and balanced Jacobi lemmas below are extracted
from @ysanatomic's Tunnell proof, merged in project PR #1923. Apply them
in a truncated power-series ring to get the distinct-partition coefficients
modulo eight. In the square of the signed square series, off-diagonal terms
cancel after multiplication by four. Euler's pentagonal support then leaves
only the binary quadratic forms x² + 24y² and x² + 48y².
-/

section
namespace TunnellQBin

open Polynomial Finset

variable {R : Type*} [CommRing R]

def choose (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose q n (k+1) + q^(n-k)*choose q n k

def fac (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))

lemma choose_zero (q : R) (n : ℕ) : choose q n 0 = 1 := by cases n <;> rfl

lemma choose_above (q : R) {n k : ℕ} (h : n < k) : choose q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [choose, ih (by omega), ih (by omega), mul_zero, add_zero]

lemma choose_self (q : R) (n : ℕ) : choose q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, choose_above _ (by omega), Nat.sub_self, pow_zero, one_mul, ih, zero_add]

lemma fac_succ (q : R) (n : ℕ) : fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..

theorem factorial_formula (q : R) (n k : ℕ) (hk : k ≤ n) :
    choose q n k * fac q k * fac q (n-k) = fac q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
    simp [choose,fac]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [choose_zero,fac]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    by_cases h : l=n
    · subst l; simp [choose_self,fac]
    have hl : l+1 ≤ n := by omega
    have ha := ih (l+1) hl
    have hb := ih l (by omega)
    have step : n - l = n - (l+1) + 1 := by omega
    have ep : n-l + (l+1) = n+1 := by omega
    rw [choose, Nat.succ_sub_succ_eq_sub]
    calc
      _ = (choose q n (l+1)*fac q (l+1)*fac q (n-(l+1))) * (1-q^(n-l)) +
          q^(n-l) * (choose q n l*fac q l*fac q (n-l)) * (1-q^(l+1)) := by
          have hfac : fac q (n-l) = fac q (n-(l+1))*(1-q^(n-l)) := by
            simpa only [← step] using fac_succ q (n-(l+1))
          rw [hfac,fac_succ q l]
          ring
      _ = _ := by rw [ha,hb,fac_succ,← ep,pow_add]; ring

noncomputable def product (q : R) (n : ℕ) : R[X] :=
  ∏ i ∈ range n, (1 + C (q^i) * X)

lemma product_coeff (q : R) (n k : ℕ) :
    (product q n).coeff k = q^(k.choose 2)*choose q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [product,choose,Polynomial.coeff_one]
  | succ n ih =>
    have e : product q (n+1) = product q n + C (q^n)*(product q n*X) := by
      rw [product,prod_range_succ]
      change product q n*(1+C (q^n)*X) = _
      ring
    rw [e,coeff_add,coeff_C_mul]
    cases k with
    | zero => simp [choose_zero,ih]
    | succ k =>
      rw [Polynomial.coeff_mul_X,ih,ih,choose]
      by_cases h : k ≤ n
      · have htri : (k+1).choose 2 = k.choose 2 + k := by rw [Nat.choose_succ_succ]; simp [add_comm]
        have hexp : n + k.choose 2 = (k+1).choose 2 + (n-k) := by omega
        rw [mul_add]
        congr 1
        rw [← mul_assoc,← pow_add,hexp,pow_add,mul_assoc]
      · rw [choose_above _ (by omega : n < k)]
        simp

theorem expansion (q : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k := by
  ext k
  change (product q n).coeff k = _
  rw [product_coeff, finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases hk : k < n+1
  · simp [hk]
  · simp [hk, choose_above q (show n < k by omega)]

lemma fac_unit (q : R) (hq : IsNilpotent q) (n : ℕ) : IsUnit (fac q n) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ]
    exact ih.mul ((hq.pow_of_pos (by omega : n+1 ≠ 0)).isUnit_one_sub)

lemma fac_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
    fac q n = fac q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,fac_succ,show d+k+1 = d+1+k by omega,pow_add,hq,zero_mul,
      sub_zero,mul_one,ih (by omega)]

theorem choose_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) (n k : ℕ)
    (hk : k ≤ n) (hd : d ≤ k) (ht : d ≤ n-k) : choose q n k * fac q d = 1 := by
  apply (fac_unit q ⟨_,hq⟩ d).mul_left_injective
  have h := factorial_formula q n k hk
  rw [fac_stable q hq hd,fac_stable q hq ht,fac_stable q hq (hd.trans hk)] at h
  simpa only [one_mul] using h

theorem map_choose {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (choose q n k) = choose (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih => cases k <;> simp [choose,ih]

theorem expansion_eval (q t : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k := by
  have h := congrArg (Polynomial.evalRingHom t) (expansion q n)
  simpa only [map_prod,map_sum,map_add,map_one,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] using h

end TunnellQBin

/- A finite balanced specialization of the Gaussian binomial theorem. -/

namespace TunnellBalanced

open Finset
variable {K : Type*} [Field K]

private lemma normalizer (t : K) (N : ℕ) :
    ∏ i ∈ range N, (-t^(2*i+1)) = (-1 : K)^N * t^(N^2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, show (n+1)^2 = n^2 + (2*n+1) by ring, pow_add, pow_succ (-1 : K)]
    ring

private lemma product_side (t : K) (ht : t ≠ 0) (N : ℕ) :
    ((-1 : K)^N * t^(N^2)) *
        (∏ j ∈ range (2*N), (1+(t^2)^j * (-t^(1-2*(N:ℤ))))) =
      ∏ i ∈ range N, (1-t^(2*i+1))^2 := by
  let F (j : ℕ) := 1 - t^(2*(j:ℤ)+1-2*(N:ℤ))
  have he (j : ℕ) : 1+(t^2)^j*(-t^(1-2*(N:ℤ))) = F j := by
    dsimp [F]
    rw [← pow_mul, ← zpow_natCast t (2*j), mul_neg, ← zpow_add₀ ht, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  have hs : (∏ j ∈ range (2*N), F j) =
      (∏ j ∈ range N, F (N-1-j)) * ∏ j ∈ range N, F (N+j) := by
    rw [Finset.prod_range_reflect, ←prod_range_add, two_mul]
  simp only [he]
  rw [hs, ←normalizer, ←mul_assoc, ←prod_mul_distrib, ←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hneg : (2*((N-1-i:ℕ):ℤ)+1-2*(N:ℤ)) = -((2*i+1:ℕ):ℤ) := by omega
  have hpos : (2*((N+i:ℕ):ℤ)+1-2*(N:ℤ)) = ((2*i+1:ℕ):ℤ) := by omega
  dsimp only [F]
  rw [hneg, hpos, zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma triangular (k : ℕ) : 2*k.choose 2 + k = k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma power_side (t : K) (ht : t ≠ 0) (N k : ℕ) :
    t^(N^2) * (t^2)^k.choose 2 * (t^(1-2*(N:ℤ)))^k
      = t^(((k:ℤ)-(N:ℤ)).natAbs^2) := by
  rw [← pow_mul, ← zpow_natCast t (N^2), ← zpow_natCast t (2*k.choose 2),
      ← zpow_natCast (t^(1-2*(N:ℤ))) k, ← zpow_mul, ← zpow_add₀ ht, ← zpow_add₀ ht,
      ← zpow_natCast t (((k:ℤ)-(N:ℤ)).natAbs^2)]
  congr 1
  push_cast
  rw [sq_abs]
  have h : (2:ℤ)*(k.choose 2:ℕ) + (k:ℤ) = (k:ℤ)^2 := by exact_mod_cast triangular k
  linarith only [h]

private theorem balanced_field (t : K) (ht : t ≠ 0) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs ^ 2) * TunnellQBin.choose (t^2) (2*N) k := by
  rw [←product_side t ht N, TunnellQBin.expansion_eval, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hs : ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) =
      (-1:K)^k * (-1:K)^N := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
      Int.cast_negOnePow_natCast]
  rw [hs, ← power_side t ht, neg_eq_neg_one_mul (t^(1-2*(N:ℤ))), mul_pow]
  ring

open Polynomial in
theorem balanced {R : Type*} [CommRing R] (t : R) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : R) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (t^2) (2*N) k := by
  let x : ℤ[X] := X
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hx : f x ≠ 0 := by
    rw [← map_zero f]
    exact fun h ↦ Polynomial.X_ne_zero (hf h)
  have hpoly : (∏ i ∈ range N, (1-x^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : ℤ[X]) *
        x ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (x^2) (2*N) k := by
    apply hf
    simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
      TunnellQBin.map_choose] using balanced_field (f x) hx N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hxt : g x = t := by simp [g,x]
  simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
    TunnellQBin.map_choose,hxt] using congrArg g hpoly

end TunnellBalanced
namespace TunnellTruncated

open TunnellQBin Polynomial Finset

variable {R : Type*} [CommRing R]

lemma fac_even_odd (t : R) (N : ℕ) :
    fac t (2*N) = fac (t^2) N * (∏ i ∈ range N, (1-t^(2*i+1))) := by
  induction N with
  | zero => simp [fac]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,fac_succ,fac_succ,ih,fac_succ,prod_range_succ,
      ← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
    ring

lemma centered_sum (N : ℕ) (f : ℤ → R) :
    ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) = ∑ j ∈ Icc (-(N:ℤ)) (N:ℤ), f j := by
  apply sum_bij (fun (k : ℕ) _ => (k:ℤ)-(N:ℤ))
  · intro k hk
    simp only [mem_range] at hk
    rw [mem_Icc]; omega
  · intro k _ l _ he; omega
  · intro j hj
    rw [mem_Icc] at hj
    refine ⟨(j+N).toNat,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

theorem theta_stabilized (t : R) (d N : ℕ) (hN : 2*d ≤ N) (ht : t^(d+1)=0)
    (h : (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
      (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : R) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
        choose (t^2) (2*N) k) :
    fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
      ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)) * fac (t^2) d := by
  let f (j : ℤ) := ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)
  change fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), f j) * fac (t^2) d
  have hq : (t^2)^(d+1)=0 := by rw [← pow_mul,mul_comm,pow_mul,ht,zero_pow (by decide : 2≠0)]
  have htail (j : ℤ) (hj : ¬ j ∈ Icc (-(d:ℤ)) (d:ℤ)) : f j = 0 := by
    have habs := Int.natAbs_eq j
    simp only [mem_Icc,not_and_or,not_le] at hj
    have hjd : d+1 ≤ j.natAbs := by omega
    have hd : d+1 ≤ j.natAbs^2 := by nlinarith [Nat.le_mul_self j.natAbs]
    simp [f,pow_eq_zero_of_le hd ht]
  have hside : fac t d ^ 2 = (∏ i ∈ range N, (1-t^(2*i+1))^2) * fac (t^2) d ^ 2 := by
    have hfac := fac_even_odd t N
    rw [fac_stable t ht (n:=2*N) (by omega),fac_stable (t^2) hq (n:=N) (by omega)] at hfac
    rw [hfac,prod_pow]; ring
  rw [hside,h,pow_two (fac (t^2) d),← mul_assoc]
  congr 1
  rw [sum_mul]
  calc
    _ = ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) := by
      apply sum_congr rfl
      intro k hk
      change f ((k:ℤ)-N) * _ * _ = _
      by_cases hj : ((k:ℤ)-N) ∈ Icc (-(d:ℤ)) (d:ℤ)
      · rw [mem_Icc] at hj
        rw [mul_assoc,choose_stable (t^2) hq _ _ (by omega) (by omega) (by omega),mul_one]
      · rw [htail _ hj,zero_mul,zero_mul]
    _ = _ := by
      rw [centered_sum]
      symm
      apply sum_subset (fun j hj => ?_) (fun j _ hj => htail j hj)
      simp only [mem_Icc] at hj ⊢
      omega
end TunnellTruncated
end

open Finset Filter PowerSeries PowerSeries.WithPiTopology
open scoped Topology
open OMA.S_oeis_a386703 TunnellQBin

namespace PartitionThetaSeries

variable {R : Type*} [CommRing R]

def plus (t : R) (N : ℕ) : R := ∏ i ∈ range N, (1 + t ^ (i + 1))

def term (t : R) (j : ℤ) : R := ((j.negOnePow : ℤ) : R) * t ^ (j.natAbs ^ 2)

def half (t : R) (d : ℕ) : R := ∑ i ∈ range d, term t ((i : ℤ) + 1)

lemma symmetric_sum (t : R) (d : ℕ) :
    ∑ j ∈ Icc (-(d : ℤ)) (d : ℤ), term t j = 1 + 2 * half t d := by
  induction d with
  | zero => simp [half, term]
  | succ d ih =>
    push_cast
    have split : Icc (-((d : ℤ) + 1)) (d + 1) =
        insert (-((d : ℤ) + 1)) (insert ((d : ℤ) + 1) (Icc (-d : ℤ) d)) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have lo : -((d : ℤ) + 1) ∉ insert ((d : ℤ) + 1) (Icc (-d : ℤ) d) := by
      simp only [mem_insert, mem_Icc]; omega
    have hi : (d : ℤ) + 1 ∉ Icc (-d : ℤ) d := by simp
    rw [split, sum_insert lo, sum_insert hi, ih]
    have evenTerm (i : ℤ) : term t (-i) = term t i := by simp [term, Int.negOnePow_neg]
    rw [evenTerm, half, half, sum_range_succ]
    ring

lemma pair_prod (t : R) (N : ℕ) : fac (t ^ 2) N = fac t N * plus t N := by
  unfold fac plus
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  ring

theorem finite_theta (t : R) {d : ℕ} (ht : t ^ (d+1) = 0) (N : ℕ) (hN : d ≤ N) :
    plus t N * (1 + 2 * half t d) = fac t N := by
  have ht2 : (t ^ 2) ^ (d + 1) = 0 := by rw [← pow_mul, Nat.mul_comm, pow_mul, ht]; simp
  have hh := TunnellTruncated.theta_stabilized t d (2*d) le_rfl ht
    (TunnellBalanced.balanced t (2*d))
  change fac t d ^ 2 = (∑ j ∈ Icc (-(d : ℤ)) d, term t j) * fac (t ^ 2) d at hh
  rw [symmetric_sum, ← fac_stable t ht hN, ← fac_stable (t^2) ht2 hN, pair_prod] at hh
  apply (fac_unit t ⟨_, ht⟩ N).mul_right_inj.mp
  linear_combination -hh

def inversePoly (t : R) (d : ℕ) : R := 1 - 2 * half t d + 4 * (half t d)^2

lemma map_half {B : Type*} [CommRing B] (f : R →+* B) (t : R) (d : ℕ) :
    f (half t d) = half (f t) d := by simp [half, term]

abbrev Series := PowerSeries (ZMod 8)

theorem finite_coeff (n N : ℕ) (hN : n ≤ N) :
    coeff n (plus (X : Series) N) =
      coeff n (fac (X : Series) N * inversePoly X n) := by
  let I : Ideal Series := Ideal.span {X ^ (n+1)}
  let f := Ideal.Quotient.mk I
  have ht : (f X) ^ (n+1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he := finite_theta (f X) ht N hN
  have zero8 : (8 : Series) = 0 := by
    have h : (8 : ZMod 8) = 0 := by decide
    rw [← map_ofNat (PowerSeries.C : ZMod 8 →+* Series) 8, h, map_zero]
  have h8 : (8 : Series ⧸ I) = 0 := by simpa only [map_ofNat, map_zero] using congrArg f zero8
  have same : f (plus X N) = f (fac X N * inversePoly X n) := by
    simp only [plus, fac, map_prod, map_add, map_sub, map_one, map_pow, map_mul,
      inversePoly, map_sub, map_ofNat, map_half]
    change plus (f X) N = fac (f X) N * _
    rw [← he]
    linear_combination -(plus (f X) N * half (f X) n ^ 3) * h8
  have mem := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp same
  have dv := Ideal.mem_span_singleton.mp mem
  exact sub_eq_zero.mp (by simpa using (PowerSeries.X_pow_dvd_iff.mp dv n (by omega)))

theorem strict_coeff (n : ℕ) :
    (q n : ZMod 8) = coeff n (pentagonalSeries (ZMod 8) * inversePoly X n) := by
  let : TopologicalSpace (ZMod 8) := ⊥
  let : DiscreteTopology (ZMod 8) := ⟨rfl⟩
  have hp := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 8) (m := 2) (by decide)
  simp_rw [Nat.Partition.countRestricted_two] at hp
  have pair (i : ℕ) : (∑ j ∈ range 2, (X : Series)^((i+1)*j)) = 1 + X^(i+1) := by
    rw [sum_range_succ, sum_range_one]; simp
  simp_rw [pair] at hp
  have hp' : Tendsto (fun N => plus (X : Series) N) atTop
      (nhds (PowerSeries.mk fun i => (q i : ZMod 8))) := hp.tendsto_prod_nat
  have he : Tendsto (fun N => fac (X : Series) N) atTop
      (nhds (pentagonalSeries (ZMod 8))) := (hasProd_one_sub_X_pow (ZMod 8)).tendsto_prod_nat
  have bound := he.mul (tendsto_const_nhds (x := inversePoly (X : Series) n))
  have h := tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_iff_coeff_tendsto ..).mp hp' n) ((tendsto_iff_coeff_tendsto ..).mp bound n)
    (eventually_atTop.2 ⟨n, fun N hN => finite_coeff n N hN⟩)
  simpa using h

end PartitionThetaSeries

namespace PartitionModEight

theorem no_norm_at_seventeen {n c : ℕ} (hn : n % 17 = 12) (hl : n % 289 ≠ 12)
    (hc : c = 24 ∨ c = 48) : ¬ ∃ u v : ℕ, 24 * n + 1 = u ^ 2 + c * v ^ 2 := by
  rintro ⟨u, v, eq⟩
  have hd : 17 ∣ u ^ 2 + c * v ^ 2 := by rw [← eq]; omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have inert : ∀ x y : ZMod 17, x^2 + 24*y^2 = 0 ∨ x^2 + 48*y^2 = 0 →
      x = 0 ∧ y = 0 := by decide
  have hxy : (u : ZMod 17) = 0 ∧ (v : ZMod 17) = 0 := by
    apply inert
    rcases hc with rfl | rfl
    · exact Or.inl (by simpa using hz)
    · exact Or.inr (by simpa using hz)
  obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hxy.1
  obtain ⟨b, hb⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hxy.2
  have hd2 : 289 ∣ 24 * n + 1 := ⟨a ^ 2 + c * b ^ 2, by rw [eq, ha, hb]; ring⟩
  omega

theorem excludes_one {p q : ℕ} (hp : p % 8 = 5) (hq : 8 ∣ q) :
    ¬ (q : ℤ) ∣ (p : ℤ) - 1 := by
  intro h
  have hq' : (8 : ℤ) ∣ (q : ℤ) := by exact_mod_cast hq
  have := dvd_trans hq' h
  omega

end PartitionModEight

namespace PartitionEightProgression

open PowerSeries PartitionThetaSeries OMA.S_oeis_a386703

private lemma pentagonal_square (m : ℕ) (h : m ∈ Set.range pentagonal) :
    ∃ u : ℕ, 24 * m + 1 = u ^ 2 := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(6*k-1).natAbs, ?_⟩
  have disc : (((24 * pentagonal k + 1 : ℕ) : ℤ)) = (6*k-1)^2 := by
    push_cast
    nlinarith only [two_mul_natCast_pentagonal k]
  simpa only [Int.natAbs_natCast, Int.natAbs_pow] using congrArg Int.natAbs disc

private lemma zero_shift (n b j : ℕ)
    (avoid : ¬ ∃ u v : ℕ, 24*n+1 = u^2 + (24*b)*v^2) :
    coeff n (pentagonalSeries (ZMod 8) * X^(b*j^2)) = 0 := by
  rw [coeff_mul_X_pow']
  split_ifs with h
  · apply coeff_pentagonalSeries_eq_zero
    intro hpen
    obtain ⟨u, hu⟩ := pentagonal_square _ hpen
    apply avoid
    refine ⟨u, j, ?_⟩
    have e := Nat.sub_add_cancel h
    calc
      24*n+1 = 24*(n-b*j^2)+1+24*(b*j^2) := by omega
      _ = _ := by rw [hu]; ring
  · rfl

private lemma inverse_step (t : Series) (j : ℕ) :
    inversePoly t (j+1) = inversePoly t j - 2*term t ((j:ℤ)+1) +
      4*term t ((j:ℤ)+1)^2 := by
  have h8 : (8 : Series) = 0 := by
    have h : (8 : ZMod 8) = 0 := by decide
    rw [← map_ofNat (PowerSeries.C : ZMod 8 →+* Series) 8, h, map_zero]
  have step : half t (j+1) = half t j + term t ((j:ℤ)+1) := Finset.sum_range_succ ..
  simp only [inversePoly, step]
  linear_combination half t j * term t ((j:ℤ)+1) * h8

theorem eight_dvd_of_no_norm (n : ℕ)
    (h24 : ¬ ∃ u v : ℕ, 24*n+1 = u^2 + 24*v^2)
    (h48 : ¬ ∃ u v : ℕ, 24*n+1 = u^2 + 48*v^2) : 8 ∣ q n := by
  let E := pentagonalSeries (ZMod 8)
  have e0 : coeff n E = 0 := by simpa [E] using zero_shift n 1 0 (by simpa using h24)
  have all_zero (d : ℕ) : coeff n (E * inversePoly X d) = 0 := by
    induction d with
    | zero => simpa [inversePoly, half] using e0
    | succ j ih =>
      let a := term (X : Series) ((j:ℤ)+1)
      have h1 : coeff n (E * X^((j+1)^2)) = 0 := by
        simpa [E] using zero_shift n 1 (j+1) (by simpa using h24)
      have h2 : coeff n (E * (X^((j+1)^2))^2) = 0 := by
        simpa [E, ← pow_mul, Nat.mul_comm 2] using zero_shift n 2 (j+1) h48
      have sign : a = X^((j+1)^2) ∨ a = -X^((j+1)^2) := by
        have absj : ((j : ℤ) + 1).natAbs = j + 1 := rfl
        rcases Int.even_or_odd ((j:ℤ)+1) with he | ho
        · left
          simp [a, term, Int.negOnePow_even _ he, absj]
        · right
          simp [a, term, Int.negOnePow_odd _ ho, absj]
      have ha : coeff n (E*a) = 0 ∧ coeff n (E*a^2) = 0 := by
        rcases sign with h | h <;> simp [h, h1, h2]
      have expand : E * inversePoly X (j+1) = E * inversePoly X j - (E*a + E*a) +
          ((E*a^2 + E*a^2) + (E*a^2 + E*a^2)) := by
        rw [inverse_step]; dsimp [a]; ring
      simp only [expand, map_add, map_sub, ih, ha.1, ha.2, add_zero, sub_zero]
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((strict_coeff n).trans (all_zero n))

theorem eight_dvd_at_seventeen (n : ℕ) (hn : n % 17 = 12) (hl : n % 289 ≠ 12) :
    8 ∣ q n := eight_dvd_of_no_norm n
      (PartitionModEight.no_norm_at_seventeen hn hl (Or.inl rfl))
      (PartitionModEight.no_norm_at_seventeen hn hl (Or.inr rfl))

theorem excludes_residue_one (n : ℕ) (hn : n % 17 = 12) (hl : n % 289 ≠ 12)
    (hp : p n % 8 = 5) : ¬ (q n : ℤ) ∣ (p n : ℤ) - 1 :=
  PartitionModEight.excludes_one hp (eight_dvd_at_seventeen n hn hl)

end PartitionEightProgression

theorem OMA.solution : OMA.R_oeis_a386703_R1_H3_R1_H2_R1.H1 := by
  exact PartitionEightProgression.eight_dvd_of_no_norm
