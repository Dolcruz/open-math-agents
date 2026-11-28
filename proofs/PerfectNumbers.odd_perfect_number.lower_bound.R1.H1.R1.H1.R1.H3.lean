import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! Every odd perfect number at most 10^1500 has a prime divisor at most 19. The 93 distinct auxiliary primes in the table divide specific component divisor sums. Each auxiliary prime that occurs to exponent one uses the unique allowance for an even divisor sum. -/

open Nat ArithmeticFunction Finset

namespace OddPerfectTransfers

lemma balanced_component {p e k a b : ℕ} (hp : p.Prime)
    (h : 2^a * p^k ≤ 2^b * p^e * (p-1)^k) :
    2^a * (sigma 1 (p^e))^k ≤ (2^b * p^e) * (p^e)^k := by
  have hs : sigma 1 (p^e) * (p-1) ≤ p^e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    omega
  refine Nat.le_of_mul_le_mul_right (c := (p-1)^k) ?_ (pow_pos (by have := hp.two_le; omega) _)
  calc
    _ = 2^a * (sigma 1 (p^e) * (p-1))^k := by rw [mul_pow, mul_assoc]
    _ ≤ 2^a * (p^e * p)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs k)
    _ = (2^a * p^k) * (p^e)^k := by rw [mul_pow]; ring
    _ ≤ (2^b * p^e * (p-1)^k) * (p^e)^k := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem balance {n k : ℕ} (hn : n ≠ 0) (w charge refund : ℕ → ℕ)
    (hbal : ∑ p ∈ n.primeFactors, charge p ≤ ∑ p ∈ n.primeFactors, refund p)
    (h : ∀ p ∈ n.primeFactors, 2^(refund p) * p^k ≤
      2^(w p + charge p) * p^n.factorization p * (p-1)^k) :
    (sigma 1 n)^k ≤ 2^(∑ p ∈ n.primeFactors, w p) * n * n^k := by
  have hsize : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    prod_factorization_pow_eq_self hn
  have hsig : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) :=
    isMultiplicative_sigma.multiplicative_factorization _ hn
  have hprod := Finset.prod_le_prod' (s := n.primeFactors)
    (fun p hp => balanced_component (Nat.prime_of_mem_primeFactors hp) (h p hp))
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow,
    ← hsig, hsize, pow_add] at hprod
  apply Nat.le_of_mul_le_mul_left (c := 2^(∑ p ∈ n.primeFactors, charge p)) _ (by positivity)
  calc
    _ ≤ 2^(∑ p ∈ n.primeFactors, refund p) * (sigma 1 n)^k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hbal)
    _ ≤ _ := hprod.trans_eq (by ac_rfl)

/-- Only a prime that actually occurs can pay the assigned charge. An injective assignment
ensures that each such prime is charged at most once. -/
theorem transfer_sum (s active : Finset ℕ) (partner rebate : ℕ → ℕ)
    (ht : ∀ p ∈ active, partner p ∈ s)
    (hi : Set.InjOn partner (active : Set ℕ)) :
    (∑ p ∈ active, rebate (partner p)) ≤ ∑ q ∈ s, rebate q := by
  have sub : active.image partner ⊆ s := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact ht p hp
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset sub

end OddPerfectTransfers

namespace OddPerfectSeven

open OddPerfectTransfers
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

lemma tail_certificate : (2999 : ℕ) ^ 24000 ≤ 2999 * (2999-1) ^ 24000 := by
  rw [← binary_power 24000 2999, ← binary_power 24000 (2999-1)]
  decide

structure Row where
  low : ℕ
  next : ℕ
  weight : ℕ
  partner : ℕ

def pages : Array (Array (ℕ × Row)) := #[
  #[(23, ⟨4, 6, 1512, 292561⟩), (29, ⟨4, 10, 1167, 732541⟩), (31, ⟨6, 6, 1106, 0⟩), (37, ⟨6, 10, 897, 37140797⟩), (41, ⟨2, 2, 845, 0⟩),
    (43, ⟨4, 10, 761, 3500201⟩), (47, ⟨2, 2, 734, 0⟩), (53, ⟨6, 6, 626, 0⟩), (59, ⟨2, 6, 568, 3541⟩), (61, ⟨6, 6, 537, 0⟩)],
  #[(67, ⟨4, 6, 485, 26881⟩), (71, ⟨2, 8, 462, 5113⟩), (73, ⟨4, 6, 441, 28792661⟩), (79, ⟨4, 6, 404, 39449441⟩), (83, ⟨4, 6, 382, 48037081⟩),
    (89, ⟨2, 4, 366, 8011⟩), (97, ⟨6, 10, 293, 20241187⟩), (101, ⟨2, 6, 309, 10303⟩), (103, ⟨6, 6, 298, 0⟩), (107, ⟨4, 6, 285, 627091⟩),
    (109, ⟨4, 6, 279, 24061⟩), (113, ⟨10, 10, 240, 0⟩), (127, ⟨4, 4, 246, 0⟩)],
  #[(131, ⟨2, 6, 226, 17293⟩), (137, ⟨6, 10, 190, 8933⟩), (139, ⟨4, 6, 208, 9170881⟩), (149, ⟨4, 4, 205, 0⟩), (151, ⟨6, 6, 187, 0⟩),
    (157, ⟨6, 10, 154, 12503⟩), (163, ⟨6, 6, 169, 0⟩), (167, ⟨2, 4, 179, 28057⟩), (173, ⟨2, 4, 171, 30103⟩), (179, ⟨6, 6, 150, 0⟩),
    (181, ⟨6, 6, 147, 0⟩), (191, ⟨6, 10, 106, 183569⟩)],
  #[(193, ⟨4, 4, 150, 0⟩), (197, ⟨4, 4, 146, 0⟩), (199, ⟨4, 6, 129, 22199431⟩), (211, ⟨10, 10, 88, 0⟩), (223, ⟨6, 10, 78, 5076443⟩),
    (227, ⟨2, 2, 138, 0⟩), (229, ⟨6, 6, 105, 0⟩), (233, ⟨4, 6, 102, 95483851⟩), (239, ⟨4, 4, 114, 0⟩), (241, ⟨6, 10, 66, 63113⟩),
    (251, ⟨2, 2, 123, 0⟩)],
  #[(257, ⟨2, 2, 119, 0⟩), (263, ⟨4, 4, 100, 0⟩), (269, ⟨6, 10, 54, 25229⟩), (271, ⟨6, 6, 80, 0⟩), (277, ⟨4, 4, 93, 0⟩),
    (281, ⟨2, 2, 108, 0⟩), (283, ⟨4, 6, 74, 5064511⟩), (293, ⟨2, 4, 86, 86143⟩), (307, ⟨4, 6, 64, 5231⟩), (311, ⟨6, 10, 36, 19853⟩),
    (313, ⟨6, 6, 62, 0⟩), (317, ⟨6, 6, 60, 0⟩)],
  #[(331, ⟨6, 6, 55, 0⟩), (337, ⟨4, 4, 70, 0⟩), (347, ⟨4, 6, 50, 46753151⟩), (349, ⟨4, 6, 49, 510031⟩), (353, ⟨4, 6, 48, 3706621⟩),
    (359, ⟨4, 4, 63, 0⟩), (367, ⟨6, 10, 10, 233437⟩), (373, ⟨4, 4, 59, 0⟩), (379, ⟨10, 10, 6, 0⟩), (383, ⟨2, 6, 40, 147073⟩)],
  #[(389, ⟨6, 10, 4, 148933⟩), (397, ⟨4, 4, 53, 0⟩), (401, ⟨6, 10, 0, 263047⟩), (409, ⟨4, 6, 33, 8971⟩), (419, ⟨4, 4, 48, 0⟩),
    (421, ⟨10, 10, 0, 0⟩), (431, ⟨6, 10, 0, 238267⟩), (433, ⟨6, 10, 10, 5209⟩), (439, ⟨4, 4, 44, 0⟩), (443, ⟨6, 6, 26, 0⟩)],
  #[(449, ⟨2, 2, 60, 0⟩), (457, ⟨4, 4, 41, 0⟩), (461, ⟨2, 2, 58, 0⟩), (463, ⟨4, 12, 0, 52274161⟩), (467, ⟨6, 10, 0, 104707⟩),
    (479, ⟨2, 4, 37, 5347⟩), (487, ⟨6, 10, 0, 156941⟩), (491, ⟨2, 10, 33, 6529⟩), (499, ⟨6, 10, 0, 4831⟩), (503, ⟨4, 4, 34, 0⟩),
    (509, ⟨2, 6, 32, 6037⟩)],
  #[(521, ⟨2, 2, 49, 0⟩), (523, ⟨4, 6, 13, 21472771⟩), (541, ⟨6, 6, 10, 0⟩), (547, ⟨4, 4, 27, 0⟩), (557, ⟨4, 4, 26, 0⟩),
    (563, ⟨2, 4, 26, 10243⟩), (569, ⟨4, 6, 6, 9511⟩), (571, ⟨6, 6, 6, 0⟩)],
  #[(577, ⟨6, 10, 0, 20147⟩), (587, ⟨2, 2, 41, 0⟩), (593, ⟨2, 2, 41, 0⟩), (599, ⟨6, 6, 3, 0⟩), (601, ⟨6, 6, 3, 0⟩),
    (607, ⟨4, 4, 21, 0⟩), (613, ⟨4, 6, 1, 20161⟩), (617, ⟨2, 4, 23, 3931⟩), (619, ⟨6, 6, 1, 0⟩), (631, ⟨10, 10, 0, 0⟩)],
  #[(641, ⟨6, 6, 0, 0⟩), (643, ⟨6, 6, 0, 0⟩), (647, ⟨2, 2, 35, 0⟩), (653, ⟨6, 6, 0, 0⟩), (659, ⟨4, 10, 0, 6131⟩),
    (661, ⟨6, 6, 0, 0⟩), (673, ⟨4, 10, 0, 192811⟩), (677, ⟨2, 4, 14, 459007⟩), (683, ⟨4, 6, 0, 189340631⟩), (691, ⟨6, 6, 0, 0⟩),
    (701, ⟨2, 10, 0, 492103⟩)],
  #[(709, ⟨6, 6, 0, 0⟩), (719, ⟨2, 2, 30, 0⟩), (727, ⟨4, 6, 0, 14281⟩), (733, ⟨4, 6, 0, 5641⟩), (739, ⟨4, 6, 0, 160479461⟩),
    (743, ⟨2, 4, 9, 552793⟩), (751, ⟨6, 6, 0, 0⟩), (757, ⟨10, 10, 0, 0⟩), (761, ⟨2, 6, 0, 579883⟩)],
  #[(769, ⟨4, 4, 7, 0⟩), (773, ⟨2, 6, 0, 598303⟩), (787, ⟨4, 4, 6, 0⟩), (797, ⟨2, 6, 10, 4051⟩), (809, ⟨4, 6, 0, 183201841⟩),
    (811, ⟨6, 6, 0, 0⟩), (821, ⟨6, 6, 0, 0⟩), (823, ⟨6, 6, 0, 0⟩), (827, ⟨2, 4, 4, 684757⟩), (829, ⟨6, 6, 0, 0⟩)],
  #[(839, ⟨2, 6, 0, 704761⟩), (853, ⟨4, 4, 2, 0⟩), (857, ⟨2, 4, 2, 735307⟩), (859, ⟨4, 6, 0, 4772771⟩), (863, ⟨6, 6, 0, 0⟩),
    (877, ⟨4, 4, 1, 0⟩), (881, ⟨6, 6, 0, 0⟩), (883, ⟨10, 10, 0, 0⟩), (887, ⟨4, 4, 0, 0⟩)],
  #[(907, ⟨6, 6, 0, 0⟩), (911, ⟨2, 8, 0, 830833⟩), (919, ⟨4, 4, 0, 0⟩), (929, ⟨2, 6, 0, 5503⟩), (937, ⟨4, 4, 0, 0⟩),
    (941, ⟨2, 2, 18, 0⟩), (947, ⟨4, 4, 0, 0⟩), (953, ⟨2, 4, 0, 5023⟩)],
  #[(967, ⟨4, 4, 0, 0⟩), (971, ⟨6, 6, 0, 0⟩), (977, ⟨6, 6, 0, 0⟩), (983, ⟨2, 6, 0, 9391⟩), (991, ⟨6, 6, 0, 0⟩),
    (997, ⟨4, 4, 0, 0⟩), (1009, ⟨4, 4, 0, 0⟩), (1013, ⟨2, 4, 0, 14071⟩), (1019, ⟨4, 4, 0, 0⟩), (1021, ⟨6, 6, 0, 0⟩)],
  #[(1031, ⟨6, 6, 0, 0⟩), (1033, ⟨4, 4, 0, 0⟩), (1039, ⟨6, 6, 0, 0⟩), (1049, ⟨6, 6, 0, 0⟩), (1051, ⟨10, 10, 0, 0⟩),
    (1061, ⟨6, 6, 0, 0⟩), (1063, ⟨4, 4, 0, 0⟩), (1069, ⟨4, 4, 0, 0⟩), (1087, ⟨6, 6, 0, 0⟩)],
  #[(1091, ⟨2, 6, 0, 1191373⟩), (1093, ⟨10, 10, 0, 0⟩), (1097, ⟨2, 4, 0, 1204507⟩), (1103, ⟨6, 6, 0, 0⟩), (1109, ⟨6, 6, 0, 0⟩),
    (1117, ⟨4, 4, 0, 0⟩), (1123, ⟨4, 4, 0, 0⟩), (1129, ⟨4, 4, 0, 0⟩), (1151, ⟨6, 6, 0, 0⟩)],
  #[(1153, ⟨6, 6, 0, 0⟩), (1163, ⟨2, 4, 0, 1353733⟩), (1171, ⟨6, 6, 0, 0⟩), (1181, ⟨2, 6, 0, 1395943⟩), (1187, ⟨4, 4, 0, 0⟩),
    (1193, ⟨2, 6, 0, 1424443⟩), (1201, ⟨6, 6, 0, 0⟩), (1213, ⟨6, 6, 0, 0⟩)],
  #[(1217, ⟨2, 4, 0, 1482307⟩), (1223, ⟨4, 4, 0, 0⟩), (1229, ⟨4, 4, 0, 0⟩), (1231, ⟨6, 6, 0, 0⟩), (1237, ⟨6, 6, 0, 0⟩),
    (1249, ⟨4, 4, 0, 0⟩), (1259, ⟨2, 2, 7, 0⟩), (1277, ⟨4, 4, 0, 0⟩), (1279, ⟨6, 6, 0, 0⟩)],
  #[(1283, ⟨4, 4, 0, 0⟩), (1289, ⟨2, 4, 0, 13093⟩), (1291, ⟨6, 6, 0, 0⟩), (1297, ⟨4, 4, 0, 0⟩), (1301, ⟨2, 2, 6, 0⟩),
    (1303, ⟨10, 10, 0, 0⟩), (1307, ⟨2, 6, 0, 55147⟩), (1319, ⟨2, 4, 0, 22039⟩), (1321, ⟨6, 6, 0, 0⟩), (1327, ⟨4, 4, 0, 0⟩)],
  #[(1361, ⟨6, 6, 0, 0⟩), (1367, ⟨6, 6, 0, 0⟩), (1373, ⟨2, 10, 0, 1886503⟩), (1381, ⟨6, 6, 0, 0⟩), (1399, ⟨4, 4, 0, 0⟩)],
  #[(1409, ⟨4, 4, 0, 0⟩), (1423, ⟨6, 6, 0, 0⟩), (1427, ⟨2, 4, 0, 2037757⟩), (1429, ⟨4, 4, 0, 0⟩), (1433, ⟨6, 6, 0, 0⟩),
    (1439, ⟨6, 6, 0, 0⟩), (1447, ⟨4, 4, 0, 0⟩), (1451, ⟨6, 6, 0, 0⟩), (1453, ⟨4, 4, 0, 0⟩), (1459, ⟨4, 4, 0, 0⟩),
    (1471, ⟨10, 10, 0, 0⟩)],
  #[(1481, ⟨6, 6, 0, 0⟩), (1483, ⟨6, 6, 0, 0⟩), (1487, ⟨2, 4, 0, 2212657⟩), (1489, ⟨6, 6, 0, 0⟩), (1493, ⟨4, 4, 0, 0⟩),
    (1499, ⟨2, 10, 0, 11299⟩), (1511, ⟨6, 6, 0, 0⟩), (1523, ⟨6, 6, 0, 0⟩), (1531, ⟨6, 6, 0, 0⟩)],
  #[(1543, ⟨6, 6, 0, 0⟩), (1549, ⟨6, 6, 0, 0⟩), (1553, ⟨2, 4, 0, 6079⟩), (1559, ⟨2, 4, 0, 2432041⟩), (1567, ⟨6, 6, 0, 0⟩),
    (1571, ⟨2, 2, 1, 0⟩), (1579, ⟨4, 4, 0, 0⟩), (1583, ⟨2, 4, 0, 2507473⟩), (1597, ⟨4, 4, 0, 0⟩)],
  #[(1601, ⟨2, 2, 1, 0⟩), (1607, ⟨4, 4, 0, 0⟩), (1609, ⟨6, 6, 0, 0⟩), (1613, ⟨2, 4, 0, 26839⟩), (1619, ⟨4, 4, 0, 0⟩),
    (1621, ⟨6, 6, 0, 0⟩), (1627, ⟨4, 4, 0, 0⟩), (1637, ⟨2, 2, 0, 0⟩), (1657, ⟨4, 4, 0, 0⟩), (1663, ⟨4, 4, 0, 0⟩)],
  #[(1667, ⟨4, 4, 0, 0⟩), (1669, ⟨4, 4, 0, 0⟩), (1693, ⟨4, 4, 0, 0⟩), (1697, ⟨2, 2, 0, 0⟩), (1699, ⟨6, 6, 0, 0⟩),
    (1709, ⟨2, 2, 0, 0⟩), (1721, ⟨6, 6, 0, 0⟩), (1723, ⟨4, 4, 0, 0⟩)],
  #[(1733, ⟨4, 4, 0, 0⟩), (1741, ⟨6, 6, 0, 0⟩), (1747, ⟨6, 6, 0, 0⟩), (1753, ⟨6, 6, 0, 0⟩), (1759, ⟨4, 4, 0, 0⟩),
    (1777, ⟨4, 4, 0, 0⟩), (1783, ⟨4, 4, 0, 0⟩), (1787, ⟨6, 6, 0, 0⟩), (1789, ⟨4, 4, 0, 0⟩)],
  #[(1801, ⟨6, 6, 0, 0⟩), (1811, ⟨2, 2, 0, 0⟩), (1823, ⟨4, 4, 0, 0⟩), (1831, ⟨6, 6, 0, 0⟩), (1847, ⟨2, 2, 0, 0⟩)],
  #[(1861, ⟨6, 6, 0, 0⟩), (1867, ⟨4, 4, 0, 0⟩), (1871, ⟨6, 6, 0, 0⟩), (1873, ⟨6, 6, 0, 0⟩), (1877, ⟨2, 2, 0, 0⟩),
    (1879, ⟨6, 6, 0, 0⟩), (1889, ⟨2, 2, 0, 0⟩), (1901, ⟨6, 6, 0, 0⟩), (1907, ⟨6, 6, 0, 0⟩), (1913, ⟨4, 4, 0, 0⟩)],
  #[(1931, ⟨2, 2, 0, 0⟩), (1933, ⟨4, 4, 0, 0⟩), (1949, ⟨4, 4, 0, 0⟩), (1951, ⟨6, 6, 0, 0⟩), (1973, ⟨2, 2, 0, 0⟩),
    (1979, ⟨4, 4, 0, 0⟩)],
  #[(1987, ⟨4, 4, 0, 0⟩), (1993, ⟨4, 4, 0, 0⟩), (1997, ⟨4, 4, 0, 0⟩), (1999, ⟨4, 4, 0, 0⟩), (2003, ⟨2, 2, 0, 0⟩),
    (2011, ⟨6, 6, 0, 0⟩), (2017, ⟨10, 10, 0, 0⟩), (2027, ⟨6, 6, 0, 0⟩), (2029, ⟨6, 6, 0, 0⟩), (2039, ⟨6, 6, 0, 0⟩)],
  #[(2053, ⟨4, 4, 0, 0⟩), (2063, ⟨4, 4, 0, 0⟩), (2069, ⟨4, 4, 0, 0⟩), (2081, ⟨6, 6, 0, 0⟩), (2083, ⟨6, 6, 0, 0⟩),
    (2087, ⟨2, 2, 0, 0⟩), (2089, ⟨4, 4, 0, 0⟩), (2099, ⟨2, 2, 0, 0⟩), (2111, ⟨6, 6, 0, 0⟩)],
  #[(2113, ⟨4, 4, 0, 0⟩), (2129, ⟨2, 2, 0, 0⟩), (2131, ⟨6, 6, 0, 0⟩), (2137, ⟨6, 6, 0, 0⟩), (2141, ⟨6, 6, 0, 0⟩),
    (2143, ⟨10, 10, 0, 0⟩), (2153, ⟨4, 4, 0, 0⟩), (2161, ⟨6, 6, 0, 0⟩)],
  #[(2179, ⟨4, 4, 0, 0⟩), (2203, ⟨6, 6, 0, 0⟩), (2207, ⟨4, 4, 0, 0⟩), (2213, ⟨4, 4, 0, 0⟩), (2221, ⟨6, 6, 0, 0⟩),
    (2237, ⟨6, 6, 0, 0⟩), (2239, ⟨4, 4, 0, 0⟩)],
  #[(2243, ⟨2, 2, 0, 0⟩), (2251, ⟨6, 6, 0, 0⟩), (2267, ⟨2, 2, 0, 0⟩), (2269, ⟨10, 10, 0, 0⟩), (2273, ⟨2, 2, 0, 0⟩),
    (2281, ⟨6, 6, 0, 0⟩), (2287, ⟨4, 4, 0, 0⟩), (2293, ⟨6, 6, 0, 0⟩), (2297, ⟨10, 10, 0, 0⟩)],
  #[(2309, ⟨2, 2, 0, 0⟩), (2311, ⟨12, 12, 0, 0⟩), (2333, ⟨4, 4, 0, 0⟩), (2339, ⟨2, 2, 0, 0⟩), (2341, ⟨6, 6, 0, 0⟩),
    (2347, ⟨6, 6, 0, 0⟩), (2351, ⟨2, 2, 0, 0⟩), (2357, ⟨2, 2, 0, 0⟩)],
  #[(2371, ⟨6, 6, 0, 0⟩), (2377, ⟨4, 4, 0, 0⟩), (2381, ⟨2, 2, 0, 0⟩), (2383, ⟨4, 4, 0, 0⟩), (2389, ⟨4, 4, 0, 0⟩),
    (2393, ⟨2, 2, 0, 0⟩), (2399, ⟨2, 2, 0, 0⟩), (2411, ⟨2, 2, 0, 0⟩), (2417, ⟨4, 4, 0, 0⟩), (2423, ⟨2, 2, 0, 0⟩)],
  #[(2437, ⟨4, 4, 0, 0⟩), (2441, ⟨2, 2, 0, 0⟩), (2447, ⟨6, 6, 0, 0⟩), (2459, ⟨4, 4, 0, 0⟩), (2467, ⟨6, 6, 0, 0⟩),
    (2473, ⟨6, 6, 0, 0⟩), (2477, ⟨4, 4, 0, 0⟩)],
  #[(2503, ⟨4, 4, 0, 0⟩), (2521, ⟨10, 10, 0, 0⟩), (2531, ⟨6, 6, 0, 0⟩), (2539, ⟨6, 6, 0, 0⟩), (2543, ⟨4, 4, 0, 0⟩),
    (2549, ⟨2, 2, 0, 0⟩), (2551, ⟨6, 6, 0, 0⟩), (2557, ⟨6, 6, 0, 0⟩)],
  #[(2579, ⟨2, 2, 0, 0⟩), (2591, ⟨10, 10, 0, 0⟩), (2593, ⟨4, 4, 0, 0⟩), (2609, ⟨4, 4, 0, 0⟩), (2617, ⟨4, 4, 0, 0⟩),
    (2621, ⟨2, 2, 0, 0⟩)],
  #[(2633, ⟨10, 10, 0, 0⟩), (2647, ⟨4, 4, 0, 0⟩), (2657, ⟨4, 4, 0, 0⟩), (2659, ⟨4, 4, 0, 0⟩), (2663, ⟨2, 2, 0, 0⟩),
    (2671, ⟨6, 6, 0, 0⟩), (2677, ⟨6, 6, 0, 0⟩), (2683, ⟨4, 4, 0, 0⟩), (2687, ⟨6, 6, 0, 0⟩)],
  #[(2689, ⟨10, 10, 0, 0⟩), (2693, ⟨2, 2, 0, 0⟩), (2699, ⟨6, 6, 0, 0⟩), (2707, ⟨4, 4, 0, 0⟩), (2711, ⟨6, 6, 0, 0⟩),
    (2713, ⟨4, 4, 0, 0⟩), (2719, ⟨4, 4, 0, 0⟩), (2729, ⟨2, 2, 0, 0⟩), (2731, ⟨10, 10, 0, 0⟩), (2741, ⟨6, 6, 0, 0⟩),
    (2749, ⟨4, 4, 0, 0⟩)],
  #[(2753, ⟨6, 6, 0, 0⟩), (2767, ⟨4, 4, 0, 0⟩), (2777, ⟨2, 2, 0, 0⟩), (2789, ⟨2, 2, 0, 0⟩), (2791, ⟨6, 6, 0, 0⟩),
    (2797, ⟨6, 6, 0, 0⟩), (2801, ⟨2, 2, 0, 0⟩), (2803, ⟨6, 6, 0, 0⟩)],
  #[(2819, ⟨6, 6, 0, 0⟩), (2833, ⟨4, 4, 0, 0⟩), (2837, ⟨4, 4, 0, 0⟩), (2843, ⟨10, 10, 0, 0⟩), (2851, ⟨6, 6, 0, 0⟩),
    (2857, ⟨4, 4, 0, 0⟩), (2861, ⟨6, 6, 0, 0⟩), (2879, ⟨4, 4, 0, 0⟩)],
  #[(2887, ⟨6, 6, 0, 0⟩), (2897, ⟨2, 2, 0, 0⟩), (2903, ⟨2, 2, 0, 0⟩), (2909, ⟨6, 6, 0, 0⟩), (2917, ⟨4, 4, 0, 0⟩),
    (2927, ⟨2, 2, 0, 0⟩), (2939, ⟨2, 2, 0, 0⟩)],
  #[(2953, ⟨6, 6, 0, 0⟩), (2957, ⟨2, 2, 0, 0⟩), (2963, ⟨6, 6, 0, 0⟩), (2969, ⟨2, 2, 0, 0⟩), (2971, ⟨6, 6, 0, 0⟩)]]

def entry (p : ℕ) : Row :=
  let page := pages[p / 64]?.getD #[]
  ((page.find? (fun r => r.1 == p)).map Prod.snd).getD ⟨1,1,0,0⟩

def transfers : List (ℕ × ℕ × ℕ) := [
  (292561, 23, 10), (732541, 29, 29), (37140797, 37, 21), (3500201, 43, 33), (3541, 59, 13),
  (26881, 67, 12), (5113, 71, 17), (28792661, 73, 12), (39449441, 79, 12), (48037081, 83, 13),
  (8011, 89, 13), (20241187, 97, 27), (10303, 101, 23), (627091, 107, 14), (24061, 109, 14),
  (17293, 131, 26), (8933, 137, 22), (9170881, 139, 14), (12503, 157, 24), (28057, 167, 15),
  (30103, 173, 15), (183569, 191, 31), (22199431, 199, 15), (5076443, 223, 31), (95483851, 233, 16),
  (63113, 241, 31), (25229, 269, 27), (5064511, 283, 16), (86143, 293, 16), (5231, 307, 16),
  (19853, 311, 26), (46753151, 347, 17), (510031, 349, 17), (3706621, 353, 17), (233437, 367, 34),
  (147073, 383, 34), (148933, 389, 34), (263047, 401, 35), (8971, 409, 18), (238267, 431, 28),
  (5209, 433, 18), (52274161, 463, 40), (104707, 467, 22), (5347, 479, 18), (156941, 487, 18),
  (6529, 491, 20), (4831, 499, 16), (6037, 509, 19), (21472771, 523, 18), (10243, 563, 18),
  (9511, 569, 19), (20147, 577, 6), (20161, 613, 19), (3931, 617, 15), (6131, 659, 16),
  (192811, 673, 14), (459007, 677, 19), (189340631, 683, 14), (492103, 701, 31), (14281, 727, 10),
  (5641, 733, 10), (160479461, 739, 9), (552793, 743, 19), (579883, 761, 27), (598303, 773, 26),
  (4051, 797, 15), (183201841, 809, 5), (684757, 827, 19), (704761, 839, 22), (735307, 857, 19),
  (4772771, 859, 2), (830833, 911, 19), (5503, 929, 18), (5023, 953, 17), (9391, 983, 16),
  (14071, 1013, 15), (1191373, 1091, 12), (1204507, 1097, 12), (1353733, 1163, 10), (1395943, 1181, 9),
  (1424443, 1193, 9), (1482307, 1217, 8), (13093, 1289, 7), (55147, 1307, 6), (22039, 1319, 6),
  (1886503, 1373, 5), (2037757, 1427, 4), (2212657, 1487, 3), (11299, 1499, 3), (6079, 1553, 2),
  (2432041, 1559, 2), (2507473, 1583, 1), (26839, 1613, 1)]

def forbidden : ℕ := 4849845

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


def donors : Finset ℕ := (transfers.map Prod.fst).toFinset

def assignment (q : ℕ) := ((transfers.find? (fun t => t.1 == q)).map Prod.snd).getD (0, 0)

def refund (q : ℕ) := if q ∈ donors then (assignment q).2 else 0

def primeTest (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range (q.sqrt + 1)).all (fun j => decide (j < 2 ∨ ¬ j ∣ q))

lemma prime_of_test {q : ℕ} (h : primeTest q = true) : q.Prime := by
  rw [primeTest, Bool.and_eq_true, decide_eq_true_eq] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1, fun j hj hjq => ?_⟩
  have := of_decide_eq_true (List.all_eq_true.mp h.2 j (List.mem_range.mpr (by omega)))
  exact this.resolve_left (not_lt_of_ge hj)

def donorOK (q : ℕ) : Bool :=
  decide (3008 ≤ q) && primeTest q &&
    (decide (npowBinRec (refund q) 2 * npowBinRec 24000 q ≤ q^2 * npowBinRec 24000 (q-1)) &&
     decide (npowBinRec (refund q) 2 * npowBinRec 24000 q ≤ npowBinRec 80 2 * q * npowBinRec 24000 (q-1)))

lemma checked_donors : (transfers.map Prod.fst).all donorOK = true := by decide +kernel

lemma donor_facts {q : ℕ} (h : q ∈ donors) :
    3008 ≤ q ∧ q.Prime ∧ 2^(refund q)*q^24000 ≤ q^2*(q-1)^24000 ∧
      2^(refund q)*q^24000 ≤ 2^80*q*(q-1)^24000 := by
  have hh := List.all_eq_true.mp checked_donors q (List.mem_toFinset.mp h)
  simp only [donorOK, Bool.and_eq_true, decide_eq_true_eq, binary_power] at hh
  exact ⟨hh.1.1, prime_of_test hh.1.2, hh.2⟩

def Charged (n p : ℕ) : Prop :=
  (entry p).partner ∈ n.primeFactors ∧ (assignment (entry p).partner).1 = p

instance (n p : ℕ) : Decidable (Charged n p) := by unfold Charged; infer_instance

def charge (n p : ℕ) := if Charged n p then refund (entry p).partner else 0

lemma charges_covered (n : ℕ) :
    ∑ p ∈ n.primeFactors, charge n p ≤ ∑ p ∈ n.primeFactors, refund p := by
  simp only [charge, ← Finset.sum_filter]
  apply transfer_sum _ _ (fun p => (entry p).partner) refund
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro x hx y hy hxy
    have hb := (Finset.mem_filter.mp hx).2.2
    have hc := (Finset.mem_filter.mp hy).2.2
    exact hb.symm.trans ((congrArg (fun q => (assignment q).1) hxy).trans hc)

def rhs (p w e : ℕ) := npowBinRec w 2 * p^e * npowBinRec 24000 (p-1)

def rowOK (p : ℕ) : Bool :=
  if 2 < p ∧ sieve p = true ∧ p.Coprime forbidden then
    let r := entry p
    decide (npowBinRec 24000 p ≤ rhs p (r.weight + 80) 1) &&
    decide (npowBinRec 24000 p ≤ rhs p r.weight r.next) &&
    (List.range r.next).all (fun e =>
      decide (e = 0 ∨ ¬ admissible p e ∨ (e = r.low ∧ r.partner ≠ 0))) &&
    decide (r.partner = 0 ∨ (r.partner ∈ donors ∧ (assignment r.partner).1 = p ∧
      r.partner ∣ geometric p r.low ∧
      npowBinRec 24000 p ≤ rhs p (r.weight + refund r.partner) r.low))
  else true

def pageOK (q : ℕ) := (List.range 64).all (fun j => rowOK (64*q+j))

lemma large_entry {p : ℕ} (h : 3008 ≤ p) : entry p = ⟨1,1,0,0⟩ := by
  have hs : pages.size = 47 := by decide
  have hidx : pages.size ≤ p / 64 := by rw [hs]; omega
  simp [entry, Array.getElem?_eq_none hidx]

lemma raise_bound {p e a w v : ℕ} (hp : p.Prime) (h : p^24000 ≤ 2^w * p^a * (p-1)^24000)
    (hw : w ≤ v) (he : a ≤ e) : p^24000 ≤ 2^v * p^e * (p-1)^24000 :=
  h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hw)
      (Nat.pow_le_pow_right hp.pos he)))

lemma checked_component (coverage : ∀ q < 47, pageOK q = true) {n p : ℕ}
    (hn : n.Perfect) (hp : p.Prime) (h2 : p ≠ 2) (hc : p.Coprime forbidden)
    (he : 0 < n.factorization p) (hs : sigma 1 n = 2*n) (hcσ : (sigma 1 n).Coprime forbidden) :
    2^(refund p)*p^24000 ≤
      2^(((entry p).weight + (if 2 ∣ sigma 1 (p^n.factorization p) then 80 else 0)) + charge n p) *
        p^n.factorization p * (p-1)^24000 := by
  have hge : p ≤ p ^ n.factorization p := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ n.factorization p from he)
  by_cases hlarge : 3008 ≤ p
  · by_cases hd : p ∈ donors
    · obtain ⟨_, _, regular, special⟩ := donor_facts hd
      by_cases hex : 2 ≤ n.factorization p
      · exact regular.trans (Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_right hp.pos hex).trans (Nat.le_mul_of_pos_left _ (by positivity))))
      · have hone : n.factorization p = 1 := by omega
        have hpar : 2 ∣ sigma 1 (p^n.factorization p) := by
          obtain ⟨a, ha⟩ := hp.odd_of_ne_two h2
          rw [sigma_one_apply_prime_pow hp, hone]
          simp [Finset.sum_range_succ]
          omega
        rw [if_pos hpar]
        apply special.trans
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hge
    · simp only [refund, if_neg hd, pow_zero, one_mul]
      have ht := tail_bound (t := 2999) (k := 24000) (by decide) (p := p) (by omega) tail_certificate
      exact ht.trans (Nat.mul_le_mul_right _ (hge.trans (Nat.le_mul_of_pos_left _ (by positivity))))

  have hsmall : p < 3008 := by omega
  have hz : refund p = 0 := by
    unfold refund
    exact if_neg (fun hd => hlarge (donor_facts hd).1)
  rw [hz, pow_zero, one_mul]
  have hall := coverage (p/64) (by omega)
  have hr := List.all_eq_true.mp hall (p%64) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at hr
  have h3 : 2 < p := by have := hp.two_le; omega
  have hcond : 2 < p ∧ sieve p = true ∧ p.Coprime forbidden := ⟨h3, sieve_prime hp, hc⟩
  simp only [rowOK, if_pos hcond, Bool.and_eq_true, decide_eq_true_eq, rhs, binary_power] at hr
  by_cases hsp : 2 ∣ sigma 1 (p ^ n.factorization p)
  · rw [if_pos hsp]
    exact raise_bound hp hr.1.1.1 (by omega) he
  rw [if_neg hsp, Nat.add_zero]
  by_cases hnext : (entry p).next ≤ n.factorization p
  · exact raise_bound hp hr.1.1.2 (by omega) hnext
  have hdiv := factor_divisor_sum hn.2.ne' hp
  have ha : admissible p (n.factorization p) := by
    unfold admissible geometric
    rw [← sigma_one_apply_prime_pow hp]
    exact ⟨hcσ.coprime_dvd_left hdiv, hsp⟩
  have ht := of_decide_eq_true (List.all_eq_true.mp hr.1.2 (n.factorization p)
    (List.mem_range.mpr (not_le.mp hnext)))
  obtain ⟨hl, hq⟩ := (ht.resolve_left he.ne').resolve_left (not_not_intro ha)
  obtain ⟨hd, hback, hfactor, hb⟩ := hr.2.resolve_left hq
  have hds : geometric p (entry p).low ∣ 2*n := by
    rwa [← hl, geometric, ← sigma_one_apply_prime_pow hp, ← hs]
  have qprime := (donor_facts hd).2.1
  have hqn : (entry p).partner ∣ n := (qprime.dvd_mul.mp (hfactor.trans hds)).resolve_left
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; have := (donor_facts hd).1; omega)
  have hcharge : Charged n p :=
    ⟨(Nat.mem_primeFactors_of_ne_zero hn.2.ne').mpr ⟨qprime, hqn⟩, hback⟩
  simpa only [charge, if_pos hcharge, hl] using hb
theorem seven_of_certificate (coverage : ∀ q < 47, pageOK q = true)
    (budget : (∑ q ∈ Finset.range 47, ∑ j ∈ Finset.range 64, (entry (64*q+j)).weight) = 18923)
    {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬ n.Coprime forbidden := by
  intro hc
  have hn0 := hn.2.ne'
  have hσ : sigma 1 n = 2 * n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have hcσ : (sigma 1 n).Coprime forbidden := hσ ▸ (by decide : Nat.Coprime 2 forbidden).mul_left hc
  have h4 : ¬ 4 ∣ sigma 1 n := by rw [hσ]; obtain ⟨a, ha⟩ := ho; omega
  let bonus (p : ℕ) : ℕ := if 2 ∣ sigma 1 (p ^ n.factorization p) then 80 else 0
  have hcomp (p : ℕ) (hm : p ∈ n.primeFactors) :
      2^(refund p)*p^24000 ≤ 2^(((entry p).weight + bonus p) + charge n p) *
        p^n.factorization p * (p-1)^24000 := by
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨a, ha⟩ := ho; omega
    exact checked_component coverage hn hp hp2 (hc.coprime_dvd_left hd)
      (hp.factorization_pos_of_dvd hn0 hd) hσ hcσ
  have hregular : (∑ p ∈ n.primeFactors, (entry p).weight) ≤ 18923 := by
    calc
      _ = ∑ p ∈ n.primeFactors.filter (· < 3008), (entry p).weight := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · rw [large_entry (by omega)]
      _ ≤ ∑ p ∈ Finset.range (64*47), (entry p).weight := by
        apply Finset.sum_le_sum_of_subset
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = 18923 := (sum_pages (fun p => (entry p).weight) 47).trans budget
  have hbonus : (∑ p ∈ n.primeFactors, bonus p) ≤ 80 := by
    simp only [bonus, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact (Nat.mul_le_mul_right 80 (at_most_one_even hn0 h4)).trans_eq (Nat.one_mul 80)
  have hweight : (∑ p ∈ n.primeFactors, ((entry p).weight + bonus p)) ≤ 19003 := by
    rw [Finset.sum_add_distrib]
    omega
  have hclose : 2^19003 * 10^1500 < (2 : ℕ)^24000 := by
    rw [← binary_power 19003 2, ← binary_power 1500 10, ← binary_power 24000 2]
    decide
  have hall := balance hn0 (fun p => (entry p).weight + bonus p) (charge n) refund (charges_covered n) hcomp
  rw [hσ, mul_pow] at hall
  have hle := Nat.le_of_mul_le_mul_right hall (pow_pos hn.2 _)
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hweight
  exact (not_le_of_gt hclose) (hle.trans (Nat.mul_le_mul hw hs))

lemma verified_budget :
    (∑ q ∈ Finset.range 47, ∑ j ∈ Finset.range 64, (entry (64*q+j)).weight) = 18923 := by
  have sum_list (n : ℕ) (f : ℕ → ℕ) :
      (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  simp_rw [sum_list]
  decide +kernel


lemma verified_rows : (List.range 47).all pageOK = true := by decide +kernel

theorem seven_prime_divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) :
    ¬ n.Coprime 4849845 :=
  seven_of_certificate (fun q hq => List.all_eq_true.mp verified_rows q (List.mem_range.mpr hq))
    verified_budget ho hn hs

end OddPerfectSeven

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H3 :=
  fun _ ho hn hs => OddPerfectSeven.seven_prime_divisor ho hn hs
