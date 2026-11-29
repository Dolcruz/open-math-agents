import Mathlib

namespace Erdos396SixCofactors

open Finset

def f (v : ℕ) := 1164240000*v^2 + 845713320*v + 153583243
def g (v : ℕ) := 2988216000*v^2 + 2170017388*v + 393962105
def k (v : ℕ) := 19404000*v + 7046561
def endpoint (v : ℕ) := f v * g v + 1

theorem identity (v : ℕ) :
    30*endpoint v + k v*f v = 77*(f v)^2+30 := by
  unfold endpoint f g k
  ring

private theorem second_cut {N M q r e : ℕ}
    (h₁ : 16≤r) (h₂ : r<30) (he : e<M)
    (eq : 30*N+e = (30*q+r)*M) : M≤2*(N%M) := by
  have l := Nat.mul_le_mul_right M h₁
  have u := Nat.mul_le_mul_right M (show r≤29 by omega)
  rw [add_mul,Nat.mul_assoc] at eq
  have lo : q*M≤N := by omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le lo
  rw [hz, Nat.mul_add] at eq
  have small : z<M := by omega
  simpa [hz,Nat.add_mod,Nat.mod_eq_of_lt small] using (show M≤2*z by omega)

private theorem residue {p h v : ℕ} (split : f v=p*h) : 16≤77*h^2%30 := by
  have tab : ∀ a b : Fin 30, a.val*b.val%30=13 →
      16≤77*b.val^2%30 := by decide +kernel
  have modf : f v%30=13 := by
    simp [f,Nat.add_mod,Nat.mul_mod]
  rw [split,Nat.mul_mod] at modf
  have ht := tab ⟨p%30,Nat.mod_lt _ (by decide)⟩ ⟨h%30,Nat.mod_lt _ (by decide)⟩ modf
  simpa only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using ht

/-- An entire quadratic branch in the shift N-1 supplies its p² carry whenever
    the explicit error k(v) f(v) is at most p². -/
theorem branch_cut {v p h : ℕ} (split : f v=p*h)
    (small : k v*f v≤p^2) : p^2≤2*(endpoint v%p^2) := by
  have high := residue split
  have ample : 30≤k v*f v := by
    unfold k f
    nlinarith only [Nat.zero_le v, Nat.zero_le (v^2), Nat.zero_le (v^3)]
  have hz := Nat.div_add_mod (77*h^2) 30
  have eq : 30*endpoint v+(k v*f v-30) =
      (30*(77*h^2/30)+(77*h^2%30))*p^2 := by
    rw [hz]
    have id := identity v
    have lift : 77*(f v)^2 = 77*h^2*p^2 := by rw [split]; ring
    rw [lift] at id
    omega
  apply second_cut (q:=77*h^2/30) (r:=77*h^2%30) (e:=k v*f v-30)
    high (Nat.mod_lt _ (by decide)) _ eq
  omega

theorem branch_pays {v p h : ℕ} (hp : p.Prime) (split : f v=p*h)
    (small : k v*f v≤p^2) : p ∣ (endpoint v).centralBinom := by
  let n := endpoint v
  have hc : p^2≤2*(n%p^2) := branch_cut split small
  have big : p^2≤n+n := by have := Nat.mod_le n (p^2); omega
  have cut : 2 ∈ (Ico 1 (Nat.log p (n+n)+1)).filter
      (fun a => p^a≤n%p^a+n%p^a) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by decide,Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le hp.one_lt big)⟩,by simpa [two_mul] using hc⟩
  change p ∣ n.centralBinom
  rw [← pow_one p]
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose hp
    (show n≤n+n by omega) (Nat.lt_succ_self _)]
  simp only [Nat.add_sub_cancel_left]
  exact Nat.succ_le_of_lt (card_pos.mpr ⟨2,cut⟩)

/-- Count marked residues in [start,start+2^level) by interval bisection. -/
private def blocks (marked : ℕ → Bool) (start : ℕ) : ℕ → ℕ
  | 0 => if marked start then 1 else 0
  | level+1 => blocks marked start level + blocks marked (start+2^level) level

private theorem blocks_eq (marked : ℕ → Bool) (start level : ℕ) :
    blocks marked start level = ∑ h ∈ Ico start (start+2^level), if marked h then 1 else 0 := by
  induction level generalizing start with
  | zero => by_cases hs : marked start <;> simp [blocks,Finset.filter_singleton,hs]
  | succ l ih =>
    rw [blocks,ih,ih,show start+2^(l+1)=start+2^l+2^l by rw [pow_succ]; omega]
    exact Finset.sum_Ico_consecutive (f:=fun h => if marked h then 1 else (0:ℕ))
      (Nat.le_add_right start _) (Nat.le_add_right (start+2^l) _)

private def count (A B : ℕ) (positive : Bool) (level : ℕ) :=
  let unit := fun h => decide (h<B ∧ Nat.Coprime h B)
  let fail := fun h =>
    let r := A*h^2%B
    unit h && !(decide (B<2*r) || (decide (r=0) && !positive) ||
      (decide (2*r=B) && positive))
  (blocks fail 0 level, blocks unit 0 level)

theorem cofactor_table :
    [count 36960 1 false 0, count 1 2310 true 12,
     count 77 30 false 5, count 30 77 true 7,
     count 12320 27 true 5, count 27 3080 false 12,
     count 154 15 true 4, count 15 154 false 8,
     count 165 14 true 4, count 224 165 false 8,
     count 66 35 false 6, count 35 66 true 7] =
    [(0,1),(256,480),(0,8),(24,60),(8,18),(512,960),
     (8,8),(36,60),(2,6),(40,80),(4,24),(8,20)] := by decide +kernel

theorem total_weight :
    (0/1+256/480+0/8+24/60+8/18+512/960+8/8+36/60+2/6+40/80+4/24+8/20:ℚ) =
    221/45 := by norm_num

theorem density_margins {eta : ℚ} (h : 11128/100000 < eta) :
    71/1000 < eta-2*(221/45)/244 ∧ 11/1000 < eta-2*(221/45)/98 := by
  constructor <;> linarith

#print axioms identity
#print axioms branch_cut
#print axioms branch_pays
#print axioms blocks_eq
#print axioms cofactor_table
#print axioms total_weight
#print axioms density_margins

end Erdos396SixCofactors
