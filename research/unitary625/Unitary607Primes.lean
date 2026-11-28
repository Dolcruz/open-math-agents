import Unitary607Modular
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace Unitary607Primes
open Unitary607Modular
set_option maxRecDepth 2048

private lemma powerNe {m a k e v : ℕ} (hk : e < 2^k) (hv : power m a k e = v)
    (hn : (v : ZMod m) ≠ 1) : (a : ZMod m)^e ≠ 1 := by
  rwa [power_cert hk hv]

private lemma lucasList {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hp : ∀ f ∈ fs, Nat.Prime f.1) (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hb : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ha
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp (hq.dvd_of_dvd_pow hd)
  simpa only [eq] using hb f hf

theorem prime_4365089 : Nat.Prime 4365089 := by
  apply lucasList (a := 12) [(2, 5), (7, 1), (13, 1), (1499, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 23) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 22) (v := 4365088) (by decide) (by decide) (by decide)
    · exact powerNe (k := 20) (v := 3245190) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 3424054) (by decide) (by decide) (by decide)
    · exact powerNe (k := 12) (v := 1846338) (by decide) (by decide) (by decide)

theorem prime_58689313 : Nat.Prime 58689313 := by
  apply lucasList (a := 5) [(2, 5), (3, 1), (11, 1), (149, 1), (373, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 26) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 25) (v := 58689312) (by decide) (by decide) (by decide)
    · exact powerNe (k := 25) (v := 23337514) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 39767792) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 31803265) (by decide) (by decide) (by decide)
    · exact powerNe (k := 18) (v := 29040885) (by decide) (by decide) (by decide)

theorem prime_41609 : Nat.Prime 41609 := by
  apply lucasList (a := 3) [(2, 3), (7, 1), (743, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 41608) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 29716) (by decide) (by decide) (by decide)
    · exact powerNe (k := 6) (v := 3173) (by decide) (by decide) (by decide)

theorem prime_332873 : Nat.Prime 332873 := by
  apply lucasList (a := 3) [(2, 3), (41609, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact by norm_num1
    · exact prime_41609
  · exact power_cert (k := 19) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact powerNe (k := 18) (v := 332872) (by decide) (by decide) (by decide)
    · exact powerNe (k := 4) (v := 6561) (by decide) (by decide) (by decide)

theorem prime_6657461 : Nat.Prime 6657461 := by
  apply lucasList (a := 2) [(2, 2), (5, 1), (332873, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_332873
  · exact power_cert (k := 23) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 22) (v := 6657460) (by decide) (by decide) (by decide)
    · exact powerNe (k := 21) (v := 5465752) (by decide) (by decide) (by decide)
    · exact powerNe (k := 5) (v := 1048576) (by decide) (by decide) (by decide)

theorem prime_33766642193 : Nat.Prime 33766642193 := by
  apply lucasList (a := 3) [(2, 4), (317, 1), (6657461, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_6657461
  · exact power_cert (k := 35) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 34) (v := 33766642192) (by decide) (by decide) (by decide)
    · exact powerNe (k := 27) (v := 11945255704) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 2318798926) (by decide) (by decide) (by decide)

theorem prime_38899171806337 : Nat.Prime 38899171806337 := by
  apply lucasList (a := 5) [(2, 7), (3, 2), (33766642193, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_33766642193
  · exact power_cert (k := 46) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 45) (v := 38899171806336) (by decide) (by decide) (by decide)
    · exact powerNe (k := 44) (v := 38299027378165) (by decide) (by decide) (by decide)
    · exact powerNe (k := 11) (v := 2226109530862) (by decide) (by decide) (by decide)

theorem prime_16693 : Nat.Prime 16693 := by
  apply lucasList (a := 2) [(2, 2), (3, 1), (13, 1), (107, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 15) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 14) (v := 16692) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 5153) (by decide) (by decide) (by decide)
    · exact powerNe (k := 11) (v := 4956) (by decide) (by decide) (by decide)
    · exact powerNe (k := 8) (v := 3504) (by decide) (by decide) (by decide)

theorem prime_29416339 : Nat.Prime 29416339 := by
  apply lucasList (a := 3) [(2, 1), (3, 3), (7, 1), (59, 1), (1319, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 25) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 24) (v := 29416338) (by decide) (by decide) (by decide)
    · exact powerNe (k := 24) (v := 5047549) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 25346929) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 20660007) (by decide) (by decide) (by decide)
    · exact powerNe (k := 15) (v := 6582334) (by decide) (by decide) (by decide)

theorem prime_731762088686190817 : Nat.Prime 731762088686190817 := by
  apply lucasList (a := 5) [(2, 5), (3, 1), (19, 2), (43, 1), (16693, 1), (29416339, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_16693
    · exact prime_29416339
  · exact power_cert (k := 60) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 59) (v := 731762088686190816) (by decide) (by decide) (by decide)
    · exact powerNe (k := 58) (v := 394381745381099409) (by decide) (by decide) (by decide)
    · exact powerNe (k := 56) (v := 447748476139752048) (by decide) (by decide) (by decide)
    · exact powerNe (k := 54) (v := 241165761140313619) (by decide) (by decide) (by decide)
    · exact powerNe (k := 46) (v := 266737596360658362) (by decide) (by decide) (by decide)
    · exact powerNe (k := 35) (v := 687603439277763110) (by decide) (by decide) (by decide)

theorem prime_44381 : Nat.Prime 44381 := by
  apply lucasList (a := 2) [(2, 2), (5, 1), (7, 1), (317, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 44380) (by decide) (by decide) (by decide)
    · exact powerNe (k := 14) (v := 32719) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 18875) (by decide) (by decide) (by decide)
    · exact powerNe (k := 8) (v := 23094) (by decide) (by decide) (by decide)

theorem prime_30241 : Nat.Prime 30241 := by
  apply lucasList (a := 11) [(2, 5), (3, 3), (5, 1), (7, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 15) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 14) (v := 30240) (by decide) (by decide) (by decide)
    · exact powerNe (k := 14) (v := 14577) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 23228) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 7180) (by decide) (by decide) (by decide)

theorem prime_54667 : Nat.Prime 54667 := by
  apply lucasList (a := 2) [(2, 1), (3, 2), (3037, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 54666) (by decide) (by decide) (by decide)
    · exact powerNe (k := 15) (v := 29388) (by decide) (by decide) (by decide)
    · exact powerNe (k := 5) (v := 43476) (by decide) (by decide) (by decide)

theorem prime_24307900219 : Nat.Prime 24307900219 := by
  apply lucasList (a := 2) [(2, 1), (3, 2), (7, 1), (3529, 1), (54667, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_54667
  · exact power_cert (k := 35) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 34) (v := 24307900218) (by decide) (by decide) (by decide)
    · exact powerNe (k := 33) (v := 21638608365) (by decide) (by decide) (by decide)
    · exact powerNe (k := 32) (v := 5842687025) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 21300649624) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 7911318506) (by decide) (by decide) (by decide)

theorem prime_7350952105227791 : Nat.Prime 7350952105227791 := by
  apply lucasList (a := 11) [(2, 1), (5, 1), (30241, 1), (24307900219, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_30241
    · exact prime_24307900219
  · exact power_cert (k := 53) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 52) (v := 7350952105227790) (by decide) (by decide) (by decide)
    · exact powerNe (k := 51) (v := 4631632131998807) (by decide) (by decide) (by decide)
    · exact powerNe (k := 38) (v := 3621573997494858) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 1887271986809100) (by decide) (by decide) (by decide)

theorem prime_9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply lucasList (a := 2) [(2, 1), (3, 1), (5, 1), (44381, 1), (7350952105227791, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_44381
    · exact prime_7350952105227791
  · exact power_cert (k := 74) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 73) (v := 9787278161463437771130) (by decide) (by decide) (by decide)
    · exact powerNe (k := 72) (v := 9725262316357771899382) (by decide) (by decide) (by decide)
    · exact powerNe (k := 71) (v := 3317387640750424759661) (by decide) (by decide) (by decide)
    · exact powerNe (k := 58) (v := 4163735448835930941922) (by decide) (by decide) (by decide)
    · exact powerNe (k := 21) (v := 5742457580922582525062) (by decide) (by decide) (by decide)

theorem prime_7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply lucasList (a := 3) [(2, 5), (13, 1), (17, 3), (397, 1), (9787278161463437771131, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_9787278161463437771131
  · exact power_cert (k := 103) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 102) (v := 7941317009635833532183463618656) (by decide) (by decide) (by decide)
    · exact powerNe (k := 99) (v := 2554167162942393254008701975445) (by decide) (by decide) (by decide)
    · exact powerNe (k := 99) (v := 6508361334388030586763525982619) (by decide) (by decide) (by decide)
    · exact powerNe (k := 95) (v := 7777093174265078693054091297358) (by decide) (by decide) (by decide)
    · exact powerNe (k := 30) (v := 7326334177483092772197037723302) (by decide) (by decide) (by decide)

end Unitary607Primes
