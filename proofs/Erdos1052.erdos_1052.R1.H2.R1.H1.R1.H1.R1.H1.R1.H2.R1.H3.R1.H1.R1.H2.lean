import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib
/-!
An odd prime cannot occur to arbitrarily high power in the odd part of the binary
exponent at dyadic level 20. The residual balance for exponent seven is the one
in root desk note 237767. The simple-prime group construction, path bound and
dyadic comparison below use the arguments of competition PR 52757.
-/
namespace DyadicTwenty
namespace FiveSevenCore
open Erdos1052 OMA.R_Erdos1052_erdos_1052_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma simple {n z p : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hp : p.Prime) (hd : p ∣ n) (h2 : p ≠ 2) (hz : p ≠ z) : n.factorization p = 1 := by
  have hlo := hp.factorization_pos_of_dvd hn.2.ne' hd
  have hhi : ¬ 2 ≤ n.factorization p := fun h =>
    hz ((hs p).mp ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma odd_component {n q r : ℕ} (hn : IsUnitaryPerfect n)
    (hq : q.Prime) (hqN : q ∣ n) (hr : Odd r) (hd : r ∣ q^n.factorization q + 1) :
    r ∣ n := by
  apply hr.coprime_two_right.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  exact (show r ∣ 1+q^n.factorization q by simpa only [Nat.add_comm 1] using hd).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq,hqN,hn.2.ne'⟩))


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma split {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    {C : Finset ℕ} (hc : C ⊆ n.primeFactors) (h2 : 2 ∈ C) (h3 : 3 ∈ C) :
    let P := n.primeFactors \ C
    (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (∏ p ∈ P, (p+1)) * (∏ q ∈ C, (1+q^n.factorization q)) =
      2 * ((∏ p ∈ P, p) * (∏ q ∈ C, q^n.factorization q)) := by
  dsimp only
  have facts {p} (h : p ∈ n.primeFactors \ C) :=
    And.intro (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp h).1) (Finset.mem_sdiff.mp h).2
  have big {p} (h : p ∈ n.primeFactors \ C) : 3 < p := by
    obtain ⟨⟨hp,_,_⟩,hnc⟩ := facts h
    have hne2 : p ≠ 2 := fun eq => hnc (eq ▸ h2)
    have hne3 : p ≠ 3 := fun eq => hnc (eq ▸ h3)
    have := hp.two_le
    omega
  have exp1 {p} (h : p ∈ n.primeFactors \ C) : n.factorization p = 1 := by
    obtain ⟨⟨hp,hd,_⟩,_⟩ := facts h
    have := big h
    exact simple hn hs hp hd (by omega) (by omega)
  refine ⟨fun p h => ⟨(facts h).1.1,big h⟩, ?_⟩
  have eq := prod_eq_two_mul hn
  conv_rhs at eq => rw [← prod_primeFactors_pow_self hn.2.ne']
  rw [← Finset.prod_sdiff hc (f := fun p => 1+p^n.factorization p),
      ← Finset.prod_sdiff hc (f := fun p => p^n.factorization p)] at eq
  have A := Finset.prod_congr (s₁ := n.primeFactors \ C) rfl
    (fun p hp => show 1+p^n.factorization p = p+1 by rw [exp1 hp,pow_one,Nat.add_comm])
  have B := Finset.prod_congr (s₁ := n.primeFactors \ C) rfl
    (fun p hp => show p^n.factorization p = p by rw [exp1 hp,pow_one])
  rwa [A,B] at eq

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem strip_7 {n a : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : n.factorization 2 = a) (hpos : 0 < a) (he : n.factorization 3 = 7) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      547 ∉ P ∧ 137 ∉ P ∧ 23 ∉ P ∧
      (2^a+1)*128*(∏ p ∈ P, (p+1)) = 2^a*243*(∏ p ∈ P,p) := by
  have d2 : 2 ∣ n := Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.2.ne' |>.mpr (by omega)
  have d3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2
  have d547 : 547 ∣ n := odd_component hn (q := 3) (by decide) d3 (by decide) (by rw [he]; decide)
  have e547 : n.factorization 547 = 1 := simple hn hs (by norm_num1) d547 (by decide) (by decide)
  have d137 : 137 ∣ n := odd_component hn (q := 547) (by norm_num1) d547 (by decide) (by rw [e547]; decide)
  have e137 : n.factorization 137 = 1 := simple hn hs (by decide) d137 (by decide) (by decide)
  have d23 : 23 ∣ n := odd_component hn (q := 137) (by decide) d137 (by decide) (by rw [e137]; decide)
  have e23 : n.factorization 23 = 1 := simple hn hs (by decide) d23 (by decide) (by decide)
  let C : Finset ℕ := {2,3,547,137,23}
  have hc : C ⊆ n.primeFactors := by
    intro p h
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> apply Nat.mem_primeFactors.mpr <;> exact ⟨by norm_num1,by assumption,hn.2.ne'⟩
  obtain ⟨hf,eq⟩ := split hn hs hc (by decide) (by decide)
  refine ⟨n.primeFactors \ C,hf,by simp [C],by simp [C],by simp [C],?_⟩
  let P := n.primeFactors \ C
  change (∏ p ∈ P, (p+1)) * (∏ q ∈ C, (1+q^n.factorization q)) =
      2 * ((∏ p ∈ P, p) * (∏ q ∈ C, q^n.factorization q)) at eq
  change (2^a+1)*128*(∏ p ∈ P,(p+1)) = 2^a*243*(∏ p ∈ P,p)
  norm_num [C,ha,he,e547,e137,e23] at eq
  nlinarith only [eq]



end FiveSevenCore
namespace BinarySourceComponent

open Finset

/- Group the simple primes descending from one divisor C of the binary source. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

/- After grouping, only two and three can occur outside the simple component. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

/- Factor a component product into its powers of two and three and its simple primes. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

namespace ForestMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

/- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

/- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_component {b u : ℕ} (hb : Even b) (hc : ¬(b+1).Prime) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have next (q : ℕ) (hq : q∈L) : 2^(b+1) < q := by
    obtain ⟨e,he⟩ := (leaves q hq).2
    have big := hlarge q hq
    have epos : b < e := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have ep : e.Prime := Nat.Prime.of_mersenne (show (mersenne e).Prime by
      have eq : mersenne e=q := by unfold mersenne; omega
      rw [eq]; exact (leaves q hq).1)
    have ele : b+1 < e := by
      by_contra! le
      apply hc
      rwa [show b+1=e by omega]
    have powle := Nat.pow_le_pow_right (by decide : 0<2) (show b+2≤e by omega)
    rw [show b+2=(b+1)+1 by omega,pow_succ] at powle
    have twole : 2≤2^(b+1) := by rw [pow_succ]; have := Nat.one_le_pow b 2 (by decide); omega
    omega
  have ho : Odd (b+1) := by simpa using hb.add_odd (by decide : Odd 1)
  have ht := leaf_bound ho (by omega) L (fun q hq =>
    ⟨(leaves q hq).1,next q hq,(leaves q hq).2⟩)
  have weaker : (4*(2:ℚ)^(b+1))/(4*(2:ℚ)^(b+1)-3) ≤ 4*B/(4*B-3) := by
    rw [pow_succ]
    change 4*(B*2)/(4*(B*2)-3) ≤ 4*B/(4*B-3)
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hA := graham.trans (ht.trans weaker)
  linarith [required_exceeds B hB u hu]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

/- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_forest {b u : ℕ} (hb : Even b) (hc : ¬(b+1).Prime) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hb hc hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end ForestMersenneTail
open scoped BigOperators

namespace FourGeometricBlocks

/- A block of zero charge would have the reciprocal of its correction as its
abundance. The Mersenne-tail bound excludes precisely that value. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem positive_charge {v t d : ℕ} {A F : ℚ} (hA : 1 ≤ A) (hAs : A < 2)
    (hF : 1/2 < F) (hFs : F ≤ 1)
    (value : A*F*(2:ℚ)^d=3^v*2^t) (obstruction : A ≠ 1/F) : 1 ≤ v := by
  by_contra! hzero
  have hv : v=0 := by omega
  rw [hv,pow_zero,one_mul] at value
  have hFp : 0 < F := by linarith
  have hupper : A*F < 2 := by
    have h := mul_le_mul_of_nonneg_left hFs (show 0 ≤ A by linarith)
    linarith
  have hlower : 1/2 < A*F := hF.trans_le (le_mul_of_one_le_left hFp.le hA)
  have he : d=t := by
    rcases lt_trichotomy d t with h | e | h
    · have hpow : (2:ℚ)^(d+1) ≤ 2^t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ←value] at hpow
      have hlt := mul_lt_mul_of_pos_right hupper (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow]
    · exact e
    · have hpow : (2:ℚ)^(t+1) ≤ 2^d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hpow
      have hlt := mul_lt_mul_of_pos_right hlower (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow,value]
  rw [he] at value
  apply obstruction
  apply (eq_div_iff hFp.ne').mpr
  apply mul_right_cancel₀ (show (2:ℚ)^t ≠ 0 by positivity)
  simpa using value

end FourGeometricBlocks
namespace E11ThreeTowerData

def bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_pos (n : ℕ) : 0 < bump n := by
  unfold bump
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_one (n : ℕ) : 1 ≤ bump n := by
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_spec (n : ℕ) : bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  unfold bump
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_anti {a b : ℕ} (h : a ≤ b) : bump b ≤ bump a := by
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

def corr (b u : ℕ) : ℚ := bump (b * u) / bump b

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corr_bounds {b u : ℕ} (hb : 5 ≤ b) (hu : 2 ≤ u) :
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal (b u : ℕ) :
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  simp [corr, bump, pow_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stage_data {b u : ℕ} (hb : 5 ≤ b) (hu : 2 ≤ u) (ob : Odd b) :
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') :=
  ⟨(corr_bounds hb hu).2, b, u, ob, by omega, hu, reciprocal b u⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem step_scalar {b u c : ℕ} (hu : 2 ≤ u)
    (hc : 2^(b*u)+1 = (2^b+1)*c) :
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    simpa only [bump_spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end E11ThreeTowerData
namespace Groups
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent (component_set component_primes component_factorization)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem unique_root {I : Type*} [Fintype I] [DecidableEq I] {S q : ℕ}
    (C : I → ℕ) (hprod : ∏ i,C i = S) (hq : q.Prime)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS hsq
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hS
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hd := Finset.prod_dvd_prod_of_subset {j,i} Finset.univ C (Finset.subset_univ _)
  rw [Finset.prod_pair hji] at hd
  exact hsq ((mul_dvd_mul hj hi).trans hd)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem membership_partition {I : Type*} {Q : Finset ℕ} {S : ℕ} (T : I → Finset ℕ)
    (up : ∀ q∈Q, q∣S ∨ ∃ r∈Q, q∣r+1 ∧ q<r)
    (root : ∀ q∈Q, q∣S → ∃! i, q∈T i)
    (edge : ∀ i, ∀ q∈Q, ∀ r∈Q, q∣r+1 → (q∈T i ↔ r∈T i)) :
    ∀ q∈Q, ∃! i, q∈T i := by
  classical
  intro q hq
  by_contra bad
  let Z := Q.filter (fun x => ¬∃! i, x∈T i)
  have hZ : Z.Nonempty := ⟨q,mem_filter.mpr ⟨hq,bad⟩⟩
  let m := Z.max' hZ
  obtain ⟨hmQ,hm⟩ := mem_filter.mp (Z.max'_mem hZ)
  change ¬∃! i,m∈T i at hm
  rcases up m hmQ with hs | ⟨r,hr,hd,hmr⟩
  · exact hm (root m hmQ hs)
  have hgood : ∃! i,r∈T i := by
    by_contra hn
    have hrZ : r∈Z := mem_filter.mpr ⟨hr,hn⟩
    exact (not_le_of_gt hmr) (Z.le_max' r hrZ)
  obtain ⟨i,hi,uniq⟩ := hgood
  exact hm ⟨i,(edge i m hmQ r hr hd).mpr hi,
    fun j hj => uniq j ((edge j m hmQ r hr hd).mp hj)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem grouped {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1))=2^(a+1)*243*(∏ q∈Q,q))
    (C : Fin 7 → ℕ) (src : ∏ i,C i=2^a+1) :
    ∃ T : Fin 7 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) := by
  classical
  let S := 2^a+1
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣243 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,_,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 7) : C i∣S := by
    change C i∣2^a+1
    rw [←src]
    exact dvd_prod_of_mem C (mem_univ i)
  have groups (i : Fin 7) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*243*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^8 at hh
        exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow hh)))
    · obtain ⟨r,hr,hd⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have h2 := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ r hr).1 (hQ r hr).2.1 hd
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨r,hr,hd,by omega⟩
  have ru (q : ℕ) (hq : q∈Q) (hs : q∣S) : ∃! i, q∈T i := by
    obtain ⟨i,hi,hu⟩ := unique_root C src (hQ q hq).1 hs
      (sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2))
    exact ⟨i,(rootT i q hq hs).mpr hi,fun j hj => hu j ((rootT j q hq hs).mp hj)⟩
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),?_,?_,qU⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by dsimp [S]; positivity)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣(2^a+1)*256*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨256,by change (2^a+1)*256*(∏ q∈Q,(q+1))=((2^a+1)*(∏ q∈Q,(q+1)))*256; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem split_product {Q : Finset ℕ} {T : Fin 7 → Finset ℕ}
    (sub : ∀ i,T i ⊆ Q) (part : ∀ q∈Q, ∃! i,q∈T i) (f : ℕ → ℕ) :
    (∏ i, ∏ q∈T i,f q) = ∏ q∈Q,f q := by
  classical
  let color (q : ℕ) := if h : q∈Q then (part q h).choose else (0:Fin 7)
  have hc (q : ℕ) (hq : q∈Q) : q∈T (color q) := by simpa [color,hq] using (part q hq).choose_spec.1
  have fiber (i : Fin 7) : T i=Q.filter (fun q => color q=i) := by
    ext q
    constructor
    · intro hq
      have hQ := sub i hq
      exact mem_filter.mpr ⟨hQ,(part q hQ).unique (hc q hQ) hq⟩
    · intro h
      obtain ⟨hQ,e⟩ := mem_filter.mp h
      exact e ▸ hc q hQ
  simp_rw [fiber]
  exact Finset.prod_fiberwise_of_maps_to (g:=color) (t:=univ) (fun q _ => mem_univ _) f

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem val_mul {x y : ℕ} (h : 0<x) (k : 0<y) (p : ℕ) :
    (x*y).factorization p=x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul h.ne' k.ne',Finsupp.add_apply]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance_lt_two {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1))=2^(a+1)*243*(∏ q∈Q,q)) :
    (∏ q∈Q,(1+1/(q:ℚ)))<2 := by
  have hp : 0<∏ q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).pos
  rw [abundance hQ]
  apply (div_lt_iff₀ (by exact_mod_cast hp)).mpr
  suffices hn : (∏ q∈Q,(q+1)) < 2*(∏ q∈Q,q) by exact_mod_cast hn
  by_contra! h
  have small : 2^(a+1)*243 < (2^a+1)*256*2 := by rw [pow_succ]; omega
  have hlt := Nat.mul_lt_mul_of_pos_right small hp
  have hle := Nat.mul_le_mul_left ((2^a+1)*256) h
  rw [E] at hle
  nlinarith only [hlt,hle]



open E11ThreeTowerData (corr corr_bounds reciprocal step_scalar)

/-- Six disjoint geometric quotients with composite first Mersenne exponent
cannot fit in the five remaining ternary valuations. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem six_blocks {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1))=2^(a+1)*243*(∏ q∈Q,q))
    (C : Fin 7 → ℕ) (src : (∏i,C i)=2^a+1) (m : Fin 6 → ℕ)
    {u : ℕ} (hu : 2≤u) (hm : ∀ i : Fin 6, 5 ≤ m i ∧ Even (m i) ∧ ¬(m i+1).Prime)
    (step : ∀i, 2^(m i*u)+1=(2^(m i)+1)*C i.succ) : False := by
  classical
  obtain ⟨T,sub,part,fac,closed,unique⟩ := grouped hQ E C src
  let X (i : Fin 7) := C i * ∏ q∈T i,(q+1)
  let g (i : Fin 7) := (X i).factorization 3
  let A (i : Fin 7) : ℚ := ∏ q∈T i,(1+1/(q:ℚ))
  have cp (i : Fin 7) : 0<C i := Nat.pos_of_dvd_of_pos
    (show C i∣2^a+1 by rw [←src]; exact dvd_prod_of_mem _ (mem_univ _)) (by positivity)
  have xp (i : Fin 7) : 0<X i := Nat.mul_pos (cp i) (prod_pos fun q _ => by omega)
  have allprod : (∏i,X i)*256=2^(a+1)*243*(∏q∈Q,q) := by
    have hd : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,prod_mul_distrib,split_product sub part]
    rw [hd,src,←E]; ring
  have no3 : (∏q∈Q,q).factorization 3=0 := by
    rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
    apply sum_eq_zero
    intro q hq
    exact Nat.factorization_eq_zero_of_not_dvd (fun d =>
      (hQ q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp d).symm)
  have sumg : (∑i,g i)=5 := by
    have hd := congrArg (fun x : ℕ => x.factorization 3) allprod
    change ((∏i,X i)*256).factorization 3=(2^(a+1)*243*(∏q∈Q,q)).factorization 3 at hd
    have px : 0<∏i,X i := prod_pos (fun i _ => xp i)
    have pq : 0<∏q∈Q,q := prod_pos (fun q hq => (hQ q hq).1.pos)
    rw [val_mul px (by decide),val_mul (by positivity) pq,val_mul (by positivity) (by decide),
      no3,Nat.factorization_prod_apply (fun i _ => (xp i).ne')] at hd
    simpa [g,Nat.factorization_pow,show (2:ℕ).factorization 3=0 by decide +kernel,
      show (256:ℕ).factorization 3=0 by decide +kernel,
      show (243:ℕ).factorization 3=5 by decide +kernel] using hd
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have positive (i : Fin 6) : 1≤g i.succ := by
    let j := i.succ
    obtain ⟨hb,even,composite⟩ := hm i
    by_contra! hn
    have hz : (X j).factorization 3=0 := by change g i.succ=0; omega
    have hclosed : ∀p∈T j,∀q,q.Prime → q≠2 → q∣p+1 → q∈T j := by
      intro p hp q pr h2 hd
      by_cases h3 : q=3
      · subst q
        have dvd : 3∣X j := (hd.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)).mul_left (C j)
        have := Nat.prime_three.factorization_pos_of_dvd (xp j).ne' dvd
        omega
      · exact closed j p hp q pr h2 h3 hd
    have obs : A j ≠ 1/corr (m i) u := by
      rw [reciprocal]
      exact ForestMersenneTail.no_zero_forest even composite (by omega) hu (T j)
        (fun q hq => ⟨(hQ q (sub j hq)).1,(hQ q (sub j hq)).2.1⟩) hclosed
        (fun q hq p hp r hr => unique q (sub j hq) p (sub j hp) r (sub j hr))
    have raw : A j*(C j:ℚ)=3^(g j)*(2:ℚ)^((X j).factorization 2) := by
      have hp : 0<∏q∈T j,q := prod_pos (fun q hq => (hQ q (sub j hq)).1.pos)
      have he : (C j:ℚ)*((∏q∈T j,(q+1) : ℕ):ℚ)=
          (2:ℚ)^((X j).factorization 2)*3^(g j)*((∏q∈T j,q : ℕ):ℚ) := by exact_mod_cast fac j
      dsimp only [A]
      rw [abundance (fun q hq => (hQ q (sub j hq)).1)]
      field_simp
      nlinarith only [he]
    have value : A j*corr (m i) u*(2:ℚ)^(m i*u-m i)=3^(g j)*2^((X j).factorization 2) := by
      rw [mul_assoc,←step_scalar hu (step i)]
      exact raw
    have low : 1≤A j := one_le_prod (fun q _ => one q)
    have high : A j<2 := (prod_le_prod_of_subset_of_one_le
      (f:=fun q : ℕ => 1+1/(q:ℚ)) (sub j) (fun q _ => by positivity) (fun q _ _ => one q)).trans_lt
        (abundance_lt_two (fun q hq => (hQ q hq).1) E)
    have bounds := corr_bounds hb hu
    exact (not_le_of_gt hn) (FourGeometricBlocks.positive_charge low high
      (by linarith [bounds.1]) bounds.2 value obs)
  have six : (6:ℕ) ≤ ∑i : Fin 6,g i.succ := by
    calc 6 = ∑_ : Fin 6, (1:ℕ) := by simp
         _ ≤ _ := sum_le_sum (fun i _ => positive i)
  rw [Fin.sum_univ_succ] at sumg
  omega

end Groups


open Finset
open E11ThreeTowerData (extract_step)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem fifth_plus {x : ℕ} (hx : 2≤x) : ¬(x^5+1).Prime := by
  intro pr
  have dvd : x+1∣x^5+1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow x 1 (by decide : Odd 5)
  have lt : x+1<x^5+1 := by
    have h := Nat.pow_le_pow_right (by omega : 0<x) (by decide : 2≤5)
    nlinarith only [h,Nat.mul_le_mul_left x hx,hx]
  rcases (Nat.dvd_prime pr).mp dvd with he | he <;> omega

/-- At multiples of five each lower binary exponent is a fifth power.
The first six quotients use more ternary valuation than is present. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem tower {q b : ℕ} (hq : 2≤q) (oq : Odd q) (ob : Odd b)
    (dvd : q^30∣b) {Q : Finset ℕ} (hQ : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^(1048576*b)+1)*256*(∏p∈Q,(p+1))=
      2^(1048576*b+1)*243*(∏p∈Q,p)) : False := by
  classical
  let u := q^5
  let m (i : ℕ) := 1048576*u^i
  have hu : 2≤u := by
    have h := Nat.pow_le_pow_right (by omega : 0<q) (by decide : 1≤5)
    exact hq.trans (by simpa [u] using h)
  have ou : Odd u := oq.pow
  have grow (i : ℕ) : m (i+1)=m i*u := by simp [m,pow_succ,Nat.mul_assoc]
  choose c hc using fun i : ℕ => extract_step (m i) ou
  have product (k : ℕ) : (2^(m 0)+1)*(∏i∈range k,c i)=2^(m k)+1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ,←mul_assoc,ih,grow,hc k]
  obtain ⟨z,hz⟩ := dvd
  have oz : Odd z := by rw [hz,Nat.odd_mul] at ob; exact ob.2
  have at6 : m 6=1048576*q^30 := by simp [m,u,←pow_mul]
  have total : 1048576*b=m 6*z := by rw [at6,hz]; ring
  obtain ⟨endFactor,finalFactor⟩ := extract_step (m 6) oz
  let C : Fin 7 → ℕ := Fin.cons ((2^(m 0)+1)*endFactor) (fun i : Fin 6 => c i.val)
  have src : (∏i,C i)=2^(1048576*b)+1 := by
    rw [Fin.prod_univ_succ]
    simp only [C,Fin.cons_zero,Fin.cons_succ]
    rw [Fin.prod_univ_eq_prod_range c 6,total,finalFactor,←product 6]
    ring
  apply Groups.six_blocks hQ E C src (fun i => m i.val) hu
  · intro i
    have ep : 0<u^i.val := pow_pos (by omega) _
    have bound : 5 ≤ m i.val := by dsimp [m]; omega
    have even : Even (m i.val) := by
      exact ⟨524288*u^i.val,by dsimp [m]; ring⟩
    refine ⟨bound,even,?_⟩
    have shape : m i.val=(16*q^i.val)^5 := by
      dsimp [m,u]
      rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 5 i.val]
      norm_num
    rw [shape]
    apply fifth_plus
    have := Nat.one_le_pow i.val q (by omega)
    omega
  · intro i
    simpa [C] using hc i.val

end DyadicTwenty

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro q pq large _excluded
  refine ⟨30,?_⟩
  intro n b perfect onlyThree seven oddB valuation dvd
  obtain ⟨z,hz⟩ := oddB
  have pos : 0<1048576*b := by omega
  have eq : n.factorization 2=1048576*b := by
    rwa [Nat.factorization_def n Nat.prime_two]
  obtain ⟨Q,entries,_,_,_,balance⟩ :=
    DyadicTwenty.FiveSevenCore.strip_7 perfect onlyThree eq pos seven
  apply DyadicTwenty.tower pq.two_le (pq.odd_of_ne_two (by omega)) ⟨z,hz⟩ dvd
    (Q:=Q) (fun p hp => ⟨(entries p hp).1,by have := (entries p hp).2; omega,
      by have := (entries p hp).2; omega⟩)
  rw [pow_succ]
  nlinarith only [balance]
