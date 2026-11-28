import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic

/-! An odd perfect number at most 10^1500 must be divisible by one of
3, 5, 7, 11, 13, 17, 19, 31, 61. At most one prime-power component has
even divisor sum. Its contribution costs at most 78 additional bits
in the integral certificate. -/

open Nat ArithmeticFunction Finset

namespace OddPerfectNine

lemma component_bound {p e k w : ℕ} (hp : p.Prime)
    (h : p ^ k ≤ 2 ^ w * p ^ e * (p - 1) ^ k) :
    (sigma 1 (p ^ e)) ^ k ≤ 2 ^ w * p ^ e * (p ^ e) ^ k := by
  have hs : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    omega
  refine Nat.le_of_mul_le_mul_right (c := (p - 1) ^ k) ?_ (pow_pos (by have := hp.two_le; omega) _)
  calc
    _ = (sigma 1 (p ^ e) * (p - 1)) ^ k := (mul_pow ..).symm
    _ ≤ (p ^ e * p) ^ k := Nat.pow_le_pow_left hs _
    _ = (p ^ e) ^ k * p ^ k := mul_pow ..
    _ ≤ (p ^ e) ^ k * (2 ^ w * p ^ e * (p - 1) ^ k) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

lemma combine {n k : ℕ} (hn : n ≠ 0) (weight : ℕ → ℕ)
    (h : ∀ p ∈ n.primeFactors, p ^ k ≤
      2 ^ weight p * p ^ n.factorization p * (p - 1) ^ k) :
    (sigma 1 n) ^ k ≤ 2 ^ (∑ p ∈ n.primeFactors, weight p) * n * n ^ k := by
  have factorSize : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    prod_factorization_pow_eq_self hn
  have factorSigma : sigma 1 n =
      ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) :=
    isMultiplicative_sigma.multiplicative_factorization _ hn
  calc
    _ = ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p)) ^ k := by
      rw [factorSigma, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (2 ^ weight p * p ^ n.factorization p *
          (p ^ n.factorization p) ^ k) :=
      Finset.prod_le_prod' fun p hp => component_bound (prime_of_mem_primeFactors hp) (h p hp)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
        factorSize, Finset.prod_pow_eq_pow_sum]

lemma tail_bound {p t k : ℕ} (ht : 2 ≤ t) (hp : t ≤ p)
    (h : t ^ k ≤ t * (t - 1) ^ k) : p ^ k ≤ p * (p - 1) ^ k := by
  have hcross : p * (t - 1) ≤ t * (p - 1) := by
    have ht' : t - 1 + 1 = t := by omega
    have hp' : p - 1 + 1 = p := by omega
    nlinarith only [congrArg (p * ·) ht', congrArg (t * ·) hp', hp]
  refine Nat.le_of_mul_le_mul_right (c := (t - 1) ^ k) ?_ (pow_pos (by omega) _)
  calc
    _ = (p * (t - 1)) ^ k := (mul_pow ..).symm
    _ ≤ (t * (p - 1)) ^ k := Nat.pow_le_pow_left hcross _
    _ = t ^ k * (p - 1) ^ k := mul_pow ..
    _ ≤ (t * (t - 1) ^ k) * (p - 1) ^ k := Nat.mul_le_mul_right _ h
    _ ≤ (p * (t - 1) ^ k) * (p - 1) ^ k := by gcongr
    _ = _ := by ac_rfl

lemma binary_power (k p : ℕ) : npowBinRec k p = p ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

lemma tail_certificate : (3389 : ℕ) ^ 27500 ≤ 3389 * (3389-1) ^ 27500 := by
  rw [← binary_power 27500 3389, ← binary_power 27500 (3389-1)]
  decide

def pages : Array (Array (ℕ × ℕ × ℕ)) := #[
  #[(23, 4, 1746), (29, 4, 1373), (37, 6, 1056), (41, 2, 969), (43, 4, 912),
    (47, 6, 820), (53, 6, 722), (59, 2, 667)],
  #[(67, 4, 573), (71, 2, 551), (73, 4, 523), (79, 4, 481), (83, 4, 456),
    (89, 2, 436), (97, 6, 372), (101, 2, 382), (103, 6, 347), (107, 4, 346),
    (109, 6, 326), (113, 10, 285), (127, 4, 286)],
  #[(131, 2, 290), (137, 6, 249), (139, 4, 258), (149, 4, 239), (151, 6, 221),
    (157, 6, 210), (163, 6, 201), (167, 2, 224), (173, 2, 216), (179, 6, 178),
    (181, 6, 175), (191, 6, 163)],
  #[(193, 4, 176), (197, 4, 172), (199, 4, 170), (211, 10, 112), (223, 6, 132),
    (227, 2, 160), (229, 6, 127), (233, 6, 124), (239, 4, 135), (241, 6, 118),
    (251, 2, 143)],
  #[(257, 6, 107), (263, 4, 119), (269, 6, 100), (271, 6, 99), (277, 4, 112),
    (281, 2, 126), (283, 6, 92), (293, 2, 120), (307, 4, 97), (311, 6, 79),
    (313, 6, 78), (317, 6, 76)],
  #[(331, 6, 70), (337, 4, 85), (347, 4, 81), (349, 6, 64), (353, 4, 79),
    (359, 4, 77), (367, 6, 58), (373, 4, 73), (379, 10, 20), (383, 2, 87)],
  #[(389, 6, 51), (397, 4, 66), (401, 6, 48), (409, 4, 63), (419, 6, 43),
    (421, 10, 8), (431, 6, 40), (433, 6, 40), (439, 4, 56), (443, 6, 37)],
  #[(449, 2, 71), (457, 4, 52), (461, 2, 69), (463, 4, 51), (467, 6, 32),
    (479, 2, 66), (487, 6, 28), (491, 2, 64), (499, 6, 26), (503, 4, 44),
    (509, 2, 61)],
  #[(521, 6, 23), (523, 4, 40), (541, 6, 19), (547, 4, 37), (557, 4, 35),
    (563, 4, 34), (569, 6, 15), (571, 6, 15)],
  #[(577, 6, 14), (587, 2, 50), (593, 2, 49), (599, 6, 11), (601, 6, 11),
    (607, 6, 10), (613, 4, 28), (617, 2, 46), (619, 6, 9), (631, 10, 0)],
  #[(641, 6, 6), (643, 6, 6), (647, 2, 43), (653, 6, 5), (659, 10, 0),
    (661, 6, 4), (673, 4, 22), (677, 2, 40), (683, 4, 21), (691, 6, 1),
    (701, 2, 38)],
  #[(709, 6, 0), (719, 2, 37), (727, 4, 17), (733, 4, 17), (739, 4, 16),
    (743, 2, 35), (751, 6, 0), (757, 10, 0), (761, 2, 34)],
  #[(769, 4, 14), (773, 2, 33), (787, 4, 12), (797, 2, 31), (809, 4, 11),
    (811, 6, 0), (821, 6, 0), (823, 6, 0), (827, 2, 29), (829, 6, 0)],
  #[(839, 2, 28), (853, 6, 0), (857, 2, 27), (859, 4, 8), (863, 6, 0),
    (877, 4, 7), (881, 6, 0), (883, 10, 0), (887, 4, 6)],
  #[(907, 6, 0), (911, 2, 24), (919, 4, 4), (929, 2, 24), (937, 4, 3),
    (941, 2, 23), (947, 4, 3), (953, 2, 22)],
  #[(967, 4, 2), (971, 6, 0), (977, 6, 0), (983, 2, 21), (991, 6, 0),
    (997, 4, 0), (1009, 4, 0), (1013, 2, 20), (1019, 4, 0), (1021, 6, 0)],
  #[(1031, 6, 0), (1033, 4, 0), (1039, 6, 0), (1049, 6, 0), (1051, 10, 0),
    (1061, 6, 0), (1063, 4, 0), (1069, 4, 0), (1087, 6, 0)],
  #[(1091, 2, 17), (1093, 10, 0), (1097, 2, 16), (1103, 6, 0), (1109, 6, 0),
    (1117, 4, 0), (1123, 4, 0), (1129, 4, 0), (1151, 6, 0)],
  #[(1153, 6, 0), (1163, 2, 14), (1171, 6, 0), (1181, 2, 14), (1187, 4, 0),
    (1193, 2, 13), (1201, 6, 0), (1213, 6, 0)],
  #[(1217, 2, 13), (1223, 4, 0), (1229, 6, 0), (1231, 6, 0), (1237, 6, 0),
    (1249, 4, 0), (1259, 2, 11), (1277, 4, 0), (1279, 6, 0)],
  #[(1283, 4, 0), (1289, 2, 11), (1291, 6, 0), (1297, 4, 0), (1301, 2, 10),
    (1303, 10, 0), (1307, 6, 0), (1319, 2, 10), (1321, 6, 0), (1327, 4, 0)],
  #[(1361, 6, 0), (1367, 6, 0), (1373, 2, 9), (1381, 6, 0), (1399, 6, 0)],
  #[(1409, 4, 0), (1423, 6, 0), (1427, 2, 7), (1429, 4, 0), (1433, 6, 0),
    (1439, 6, 0), (1447, 4, 0), (1451, 6, 0), (1453, 4, 0), (1459, 6, 0),
    (1471, 10, 0)],
  #[(1481, 6, 0), (1483, 6, 0), (1487, 2, 6), (1489, 6, 0), (1493, 4, 0),
    (1499, 2, 6), (1511, 6, 0), (1523, 6, 0), (1531, 6, 0)],
  #[(1543, 6, 0), (1549, 6, 0), (1553, 2, 5), (1559, 2, 5), (1567, 6, 0),
    (1571, 2, 5), (1579, 4, 0), (1583, 2, 4), (1597, 10, 0)],
  #[(1601, 2, 4), (1607, 4, 0), (1609, 6, 0), (1613, 2, 4), (1619, 4, 0),
    (1621, 6, 0), (1627, 4, 0), (1637, 6, 0), (1657, 4, 0), (1663, 4, 0)],
  #[(1667, 10, 0), (1669, 4, 0), (1693, 4, 0), (1697, 2, 2), (1699, 6, 0),
    (1709, 2, 2), (1721, 6, 0), (1723, 4, 0)],
  #[(1733, 4, 0), (1741, 6, 0), (1747, 6, 0), (1753, 6, 0), (1759, 4, 0),
    (1777, 4, 0), (1783, 6, 0), (1787, 6, 0), (1789, 6, 0)],
  #[(1801, 6, 0), (1811, 2, 1), (1823, 4, 0), (1831, 6, 0), (1847, 2, 0)],
  #[(1861, 6, 0), (1867, 4, 0), (1871, 6, 0), (1873, 6, 0), (1877, 4, 0),
    (1879, 6, 0), (1889, 2, 0), (1901, 6, 0), (1907, 6, 0), (1913, 4, 0)],
  #[(1931, 2, 0), (1933, 4, 0), (1949, 6, 0), (1951, 6, 0), (1973, 2, 0),
    (1979, 4, 0)],
  #[(1987, 4, 0), (1993, 4, 0), (1997, 4, 0), (1999, 4, 0), (2003, 2, 0),
    (2011, 6, 0), (2017, 10, 0), (2027, 6, 0), (2029, 6, 0), (2039, 6, 0)],
  #[(2053, 4, 0), (2063, 4, 0), (2069, 4, 0), (2081, 6, 0), (2083, 6, 0),
    (2087, 4, 0), (2089, 4, 0), (2099, 2, 0), (2111, 6, 0)],
  #[(2113, 4, 0), (2129, 2, 0), (2131, 6, 0), (2137, 6, 0), (2141, 6, 0),
    (2143, 10, 0), (2153, 4, 0), (2161, 6, 0)],
  #[(2179, 4, 0), (2203, 6, 0), (2207, 4, 0), (2213, 4, 0), (2221, 6, 0),
    (2237, 6, 0), (2239, 4, 0)],
  #[(2243, 4, 0), (2251, 6, 0), (2267, 2, 0), (2269, 10, 0), (2273, 2, 0),
    (2281, 6, 0), (2287, 4, 0), (2293, 6, 0), (2297, 10, 0)],
  #[(2309, 2, 0), (2311, 12, 0), (2333, 6, 0), (2339, 2, 0), (2341, 6, 0),
    (2347, 6, 0), (2351, 2, 0), (2357, 2, 0)],
  #[(2371, 6, 0), (2377, 4, 0), (2381, 10, 0), (2383, 4, 0), (2389, 6, 0),
    (2393, 2, 0), (2399, 2, 0), (2411, 2, 0), (2417, 4, 0), (2423, 10, 0)],
  #[(2437, 10, 0), (2441, 2, 0), (2447, 6, 0), (2459, 4, 0), (2467, 6, 0),
    (2473, 6, 0), (2477, 4, 0)],
  #[(2503, 4, 0), (2521, 10, 0), (2531, 6, 0), (2539, 6, 0), (2543, 4, 0),
    (2549, 2, 0), (2551, 6, 0), (2557, 6, 0)],
  #[(2579, 2, 0), (2591, 10, 0), (2593, 4, 0), (2609, 4, 0), (2617, 4, 0),
    (2621, 2, 0)],
  #[(2633, 10, 0), (2647, 4, 0), (2657, 6, 0), (2659, 4, 0), (2663, 2, 0),
    (2671, 6, 0), (2677, 6, 0), (2683, 4, 0), (2687, 6, 0)],
  #[(2689, 10, 0), (2693, 2, 0), (2699, 6, 0), (2707, 4, 0), (2711, 6, 0),
    (2713, 6, 0), (2719, 4, 0), (2729, 2, 0), (2731, 10, 0), (2741, 6, 0),
    (2749, 4, 0)],
  #[(2753, 6, 0), (2767, 6, 0), (2777, 2, 0), (2789, 2, 0), (2791, 6, 0),
    (2797, 6, 0), (2801, 2, 0), (2803, 6, 0)],
  #[(2819, 6, 0), (2833, 4, 0), (2837, 6, 0), (2843, 10, 0), (2851, 6, 0),
    (2857, 4, 0), (2861, 6, 0), (2879, 4, 0)],
  #[(2887, 6, 0), (2897, 2, 0), (2903, 2, 0), (2909, 6, 0), (2917, 4, 0),
    (2927, 2, 0), (2939, 4, 0)],
  #[(2953, 6, 0), (2957, 2, 0), (2963, 6, 0), (2969, 2, 0), (2971, 6, 0),
    (2999, 4, 0), (3001, 6, 0)],
  #[(3011, 2, 0), (3019, 6, 0), (3023, 2, 0), (3037, 4, 0), (3041, 2, 0),
    (3049, 4, 0), (3061, 6, 0), (3067, 10, 0)],
  #[(3079, 4, 0), (3083, 2, 0), (3089, 6, 0), (3109, 4, 0), (3119, 4, 0),
    (3121, 6, 0)],
  #[(3137, 2, 0), (3163, 4, 0), (3167, 4, 0), (3169, 6, 0), (3181, 6, 0),
    (3187, 4, 0), (3191, 2, 0)],
  #[(3203, 4, 0), (3209, 2, 0), (3217, 6, 0), (3221, 2, 0), (3229, 4, 0),
    (3251, 2, 0), (3253, 6, 0), (3257, 6, 0), (3259, 6, 0)],
  #[(3271, 6, 0), (3299, 4, 0), (3301, 6, 0), (3307, 4, 0), (3313, 4, 0),
    (3319, 10, 0), (3323, 2, 0)],
  #[(3329, 4, 0), (3331, 6, 0), (3343, 4, 0), (3347, 2, 0), (3359, 2, 0),
    (3361, 10, 0), (3371, 6, 0), (3373, 4, 0)]]
def entry (p : ℕ) : ℕ × ℕ :=
  let page := pages[p / 64]?.getD #[]
  ((page.find? (fun r => r.1 == p)).map Prod.snd).getD (1, 0)

def forbidden : ℕ := 9171056895

def geometric (p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e+1), p ^ j

def admissible (p e : ℕ) : Prop :=
  (geometric p e).Coprime forbidden ∧ ¬ 2 ∣ geometric p e

instance (p e : ℕ) : Decidable (admissible p e) := by unfold admissible; infer_instance

def sieve (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59].all
    (fun d => decide (d ≤ 1 ∨ p ≤ d ∨ ¬ d ∣ p))

lemma sieve_prime {p : ℕ} (hp : p.Prime) : sieve p = true := by
  apply List.all_eq_true.mpr
  intro d _
  apply decide_eq_true
  by_cases hd : d ∣ p
  · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · exact Or.inr (Or.inr hd)


def rowOK (p : ℕ) : Bool :=
  if 2 < p ∧ sieve p = true ∧ p.Coprime forbidden then
    (decide (npowBinRec 27500 p ≤ npowBinRec (entry p).2 2 *
      p ^ (entry p).1 * npowBinRec 27500 (p - 1)) &&
     decide (npowBinRec 27500 p ≤ npowBinRec ((entry p).2 + 78) 2 *
      p * npowBinRec 27500 (p - 1))) &&
      (List.range (entry p).1).all (fun e => decide (e = 0 ∨ ¬ admissible p e))
  else true

def pageOK (q : ℕ) : Bool := (List.range 64).all (fun j => rowOK (64*q+j))

lemma nonzero_weight_small {p : ℕ} (h : 3392 ≤ p) : (entry p).2 = 0 := by
  have hs : pages.size = 53 := by decide
  have hidx : pages.size ≤ p / 64 := by rw [hs]; omega
  simp [entry, Array.getElem?_eq_none hidx]

lemma sum_pages (w : ℕ → ℕ) (b : ℕ) :
    ∑ j ∈ Finset.range (64*b), w j =
      ∑ q ∈ Finset.range b, ∑ j ∈ Finset.range 64, w (64*q+j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ (fun q => ∑ j ∈ Finset.range 64, w (64*q+j)) b,
      Nat.mul_succ, Finset.sum_range_add, ih]

lemma factor_divisor_sum {n p : ℕ} (hn : n ≠ 0) (hp : Nat.Prime p) :
    sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
  have hc := (coprime_ordCompl hp hn).pow_left (n.factorization p)
  have hm := isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hc
  rw [ordProj_mul_ordCompl_eq_self n p] at hm
  rw [hm]
  exact Nat.dvd_mul_right _ _

lemma local_certificate (coverage : ∀ q < 53, pageOK q = true)
    {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : p.Coprime forbidden)
    (he : 0 < e) (ha : admissible p e) :
    p ^ 27500 ≤ 2 ^ (entry p).2 * p ^ e * (p-1) ^ 27500 := by
  by_cases hsmall : p < 3392
  · have hall := coverage (p/64) (by omega)
    have hr := List.all_eq_true.mp hall (p%64) (List.mem_range.mpr (by omega))
    rw [Nat.div_add_mod] at hr
    have h3 : 2 < p := by have := hp.two_le; omega
    rw [rowOK, if_pos ⟨h3, sieve_prime hp, hc⟩, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hr
    have hmin : (entry p).1 ≤ e := by
      by_contra! hlt
      have hv := List.all_eq_true.mp hr.2 e (List.mem_range.mpr hlt)
      exact ((of_decide_eq_true hv).resolve_left he.ne') ha
    have hb := hr.1.1
    simp only [binary_power] at hb
    exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hmin)))
  · have ht := tail_bound (t := 3389) (k := 27500) (by decide) (p := p) (by omega) tail_certificate
    rw [nonzero_weight_small (by omega), pow_zero, one_mul]
    exact ht.trans (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e from he)))


lemma special_certificate (coverage : ∀ q < 53, pageOK q = true)
    {p e : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hc : p.Coprime forbidden) (he : 0 < e) :
    p ^ 27500 ≤ 2 ^ ((entry p).2 + 78) * p ^ e * (p-1) ^ 27500 := by
  have he' : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e from he)
  by_cases hsmall : p < 3392
  · have hall := coverage (p/64) (by omega)
    have hr := List.all_eq_true.mp hall (p%64) (List.mem_range.mpr (by omega))
    rw [Nat.div_add_mod] at hr
    have h3 : 2 < p := by have := hp.two_le; omega
    have hcond : 2 < p ∧ sieve p = true ∧ p.Coprime forbidden := ⟨h3, sieve_prime hp, hc⟩
    simp only [rowOK, if_pos hcond, Bool.and_eq_true,
      decide_eq_true_eq, binary_power] at hr
    exact hr.1.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he'))
  · have ht := tail_bound (t := 3389) (k := 27500) (by decide) (p := p) (by omega) tail_certificate
    exact ht.trans (Nat.mul_le_mul_right _ (he'.trans (Nat.le_mul_of_pos_left _ (by positivity))))

lemma at_most_one_even {n : ℕ} (hn : n ≠ 0) (h4 : ¬ 4 ∣ sigma 1 n) :
    (n.primeFactors.filter fun p => 2 ∣ sigma 1 (p ^ n.factorization p)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp, hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hq2⟩ := Finset.mem_filter.mp hq
  by_contra hne
  apply h4
  have hf : sigma 1 n = ∏ r ∈ n.primeFactors, sigma 1 (r ^ n.factorization r) :=
    isMultiplicative_sigma.multiplicative_factorization _ hn
  rw [hf]
  have hsub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  simpa [hne] using Nat.mul_dvd_mul hp2 hq2

theorem nine_of_certificate (coverage : ∀ q < 53, pageOK q = true)
    (budget : (∑ q ∈ Finset.range 53, ∑ j ∈ Finset.range 64, (entry (64*q+j)).2) = 22066)
    {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬ n.Coprime forbidden := by
  intro hc
  have hn0 := hn.2.ne'
  have hσ : sigma 1 n = 2 * n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have hcσ : (sigma 1 n).Coprime forbidden := hσ ▸ (by decide : Nat.Coprime 2 forbidden).mul_left hc
  have h4 : ¬ 4 ∣ sigma 1 n := by rw [hσ]; obtain ⟨a, ha⟩ := ho; omega
  let bonus (p : ℕ) : ℕ := if 2 ∣ sigma 1 (p ^ n.factorization p) then 78 else 0
  have hcomp (p : ℕ) (hm : p ∈ n.primeFactors) :
      p^27500 ≤ 2^((entry p).2 + bonus p) * p^n.factorization p * (p-1)^27500 := by
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨a, ha⟩ := ho; omega
    have he := hp.factorization_pos_of_dvd hn0 hd
    have cop := hc.coprime_dvd_left hd
    unfold bonus
    split_ifs with hparity
    · exact special_certificate coverage hp hp2 cop he
    · rw [Nat.add_zero]
      apply local_certificate coverage hp hp2 cop he
      unfold admissible geometric
      rw [← sigma_one_apply_prime_pow hp]
      exact ⟨hcσ.coprime_dvd_left (factor_divisor_sum hn0 hp), hparity⟩
  have hregular : (∑ p ∈ n.primeFactors, (entry p).2) ≤ 22066 := by
    calc
      _ = ∑ p ∈ n.primeFactors.filter (· < 3392), (entry p).2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · exact nonzero_weight_small (by omega)
      _ ≤ ∑ p ∈ Finset.range (64*53), (entry p).2 := by
        apply Finset.sum_le_sum_of_subset
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = 22066 := (sum_pages (fun p => (entry p).2) 53).trans budget
  have hbonus : (∑ p ∈ n.primeFactors, bonus p) ≤ 78 := by
    simp only [bonus, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact (Nat.mul_le_mul_right 78 (at_most_one_even hn0 h4)).trans_eq (Nat.one_mul 78)
  have hweight : (∑ p ∈ n.primeFactors, ((entry p).2 + bonus p)) ≤ 22144 := by
    rw [Finset.sum_add_distrib]
    omega
  have hclose : 2^22144 * 10^1500 < (2 : ℕ)^27500 := by
    rw [← binary_power 22144 2, ← binary_power 1500 10, ← binary_power 27500 2]
    decide
  have hall := combine hn0 (fun p => (entry p).2 + bonus p) hcomp
  rw [hσ, mul_pow] at hall
  have hle := Nat.le_of_mul_le_mul_right hall (pow_pos hn.2 _)
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hweight
  exact (not_le_of_gt hclose) (hle.trans (Nat.mul_le_mul hw hs))

lemma verified_budget :
    (∑ q ∈ Finset.range 53, ∑ j ∈ Finset.range 64, (entry (64*q+j)).2) = 22066 := by
  have sum_list (n : ℕ) (f : ℕ → ℕ) :
      (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  simp_rw [sum_list]
  decide +kernel


lemma verified_rows : (List.range 53).all pageOK = true := by decide

theorem nine_prime_divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) :
    ¬ n.Coprime 9171056895 :=
  nine_of_certificate (fun q hq => List.all_eq_true.mp verified_rows q (List.mem_range.mpr hq))
    verified_budget ho hn hs

end OddPerfectNine

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H3 :=
  fun _ ho hn hs => OddPerfectNine.nine_prime_divisor ho hn hs
