import OMAStatements.S_oeis_a389364
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Reusable digit bounds for exact Harshad-chain certificates.
The bounds apply to every input; no finite-search assumption is used.
-/

namespace HarshadCertificate

def ds (n : ℕ) : ℕ := (Nat.digits 10 n).sum
def dl (n : ℕ) : ℕ := (Nat.digits 10 n).length

/- Every digit weight is at most the highest place value. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

/- An all-input weighted digit-sum bound, in any base at least two. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weighted_digit_bound (b n : ℕ) (hb : 1 ≤ b) :
    n ≤ (Nat.digits b n).sum * b ^ ((Nat.digits b n).length - 1) := by
  simpa only [Nat.ofDigits_digits] using ofDigits_le_sum_mul_pow hb (Nat.digits b n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem digit_sum_pos {b n : ℕ} (hb : 1 ≤ b) (hn : 0 < n) :
    0 < (Nat.digits b n).sum := by
  have h := weighted_digit_bound b n hb
  by_contra hs
  have hz : (Nat.digits b n).sum = 0 := by omega
  simp only [hz, zero_mul] at h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem digit_sum_base_pow {b : ℕ} (hb : 1 < b) (k : ℕ) :
    (Nat.digits b (b ^ k)).sum = 1 := by
  have h := Nat.digits_base_pow_mul (b := b) (k := k) hb (m := 1) (by decide)
  simpa [Nat.digits_of_lt b 1 (by decide) hb, List.sum_append] using congrArg List.sum h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ds_pos {n : ℕ} (hn : 0 < n) : 0 < ds n :=
  digit_sum_pos (by decide) hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weighted_bound (n : ℕ) : n ≤ ds n * 10 ^ (dl n - 1) :=
  weighted_digit_bound 10 n (by decide)

@[simp] theorem ds_pow_ten (k : ℕ) : ds (10 ^ k) = 1 :=
  digit_sum_base_pow (by decide) k

/- Division by the digit sum strictly reduces length unless the quotient has
digit sum at most one. This is the completeness bridge for length-tight chains. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step_dl_lt {n m : ℕ} (hn : 0 < n) (hstep : n = m * ds n)
    (hm : 1 < ds m) : dl m < dl n := by
  have hds : 0 < ds n := ds_pos hn
  have hbound : m * ds n ≤ ds n * 10 ^ (dl n - 1) := by
    calc
      _ = n := hstep.symm
      _ ≤ _ := weighted_bound n
  have hmle : m ≤ 10 ^ (dl n - 1) := by
    nlinarith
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ds_mul_pow10 (n k : ℕ) : ds (n * 10 ^ k) = ds n := by
  by_cases hn : n = 0
  · simp [hn, ds]
  have h := Nat.digits_base_pow_mul (b := 10) (k := k) (by decide)
    (m := n) (by omega)
  simpa [ds, Nat.mul_comm, List.sum_append] using congrArg List.sum h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dl_mul_pow10 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    dl (n * 10 ^ k) = dl n + k := by
  have h := Nat.digits_base_pow_mul (b := 10) (k := k) (by decide) hn
  simpa [dl, Nat.mul_comm, Nat.add_comm] using congrArg List.length h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sum_le_mul_length (c : ℕ) (L : List ℕ) (h : ∀ x ∈ L, x ≤ c) :
    L.sum ≤ c * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x List.mem_cons_self
    have hL := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.sum_cons, List.length_cons]
    nlinarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ds_le_nine_dl (n : ℕ) : ds n ≤ 9 * dl n := by
  apply sum_le_mul_length 9 (Nat.digits 10 n)
  intro x hx
  have h := Nat.digits_lt_base (by decide : 1 < 10) hx
  omega

end HarshadCertificate

/- Structurally recursive decimal digits for efficient kernel certificates.
The explicit bound is proved before this representation is used. -/

namespace A389364Proof

def boundedDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then [] else n % 10 :: boundedDigits fuel (n / 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundedDigits_eq {fuel n : ℕ} (h : n < 10 ^ fuel) :
    boundedDigits fuel n = Nat.digits 10 n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst n
    simp [boundedDigits]
  | succ fuel ih =>
    by_cases hn : n = 0
    · subst n
      simp [boundedDigits]
    · have hdiv : n / 10 < 10 ^ fuel :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2
          (by simpa [pow_succ] using h)
      simp only [boundedDigits, if_neg hn]
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, ih hdiv]

def dsFast (fuel n : ℕ) : ℕ := (boundedDigits fuel n).sum
def dlFast (fuel n : ℕ) : ℕ := (boundedDigits fuel n).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dsFast_eq {fuel n : ℕ} (h : n < 10 ^ fuel) :
    dsFast fuel n = HarshadCertificate.ds n := by
  unfold dsFast HarshadCertificate.ds
  rw [boundedDigits_eq h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dlFast_eq {fuel n : ℕ} (h : n < 10 ^ fuel) :
    dlFast fuel n = HarshadCertificate.dl n := by
  unfold dlFast HarshadCertificate.dl
  rw [boundedDigits_eq h]

end A389364Proof

/- Kernel-friendly chain evaluation, reflected to the exact source predicate. -/

namespace A389364Proof

open OMA.S_oeis_a389364

def chainBFast (fuel : ℕ) : ℕ → ℕ → Bool
  | n, 0 => decide (10 ≤ n ∧ n < 100 ∧ dsFast fuel n = 10)
  | n, d + 1 =>
    if 1 < dsFast fuel n ∧ dsFast fuel n ∣ n
    then chainBFast fuel (n / dsFast fuel n) d else false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chainBFast_spec {fuel n d : ℕ} (h : n < 10 ^ fuel) :
    chainBFast fuel n d = true ↔ chain n d := by
  induction d generalizing n with
  | zero =>
    have he : dsFast fuel n = digitSum n := dsFast_eq h
    simp [chainBFast, chain, he]
  | succ d ih =>
    have he : dsFast fuel n = digitSum n := dsFast_eq h
    have hchild : n / digitSum n < 10 ^ fuel :=
      lt_of_le_of_lt (Nat.div_le_self n (digitSum n)) h
    simp only [chainBFast, chain, he]
    split_ifs with hs
    · simp [hs.1, hs.2, ih hchild]
    · simp only [false_iff, not_and]
      intro ha hb
      exact False.elim (hs ⟨ha, hb⟩)

end A389364Proof

/- Generated exact finite data. -/
namespace A389364Proof

def layer0 : List ℕ := [19, 28, 37, 46, 55, 64, 73, 82, 91]

def layer1 : List ℕ := [110, 111, 112, 114, 133, 140, 152, 171, 190, 209,
  220, 222, 224, 228, 230, 247, 252, 266, 280, 285,
  308, 320, 322, 330, 333, 336, 364, 370, 392, 399,
  407, 410, 414, 440, 444, 448, 460, 476, 481, 506,
  511, 512, 518, 550, 552, 555, 588, 592, 605, 629,
  640, 644, 660, 666, 690, 704, 715, 730, 736, 770,
  777, 782, 803, 820, 825, 828, 832, 874, 880, 888,
  902, 910, 935, 960, 966, 990, 999]

def layer2 : List ℕ := [1008, 1026, 1100, 1110, 1120, 1140, 1260, 1320, 1330, 1344,
  1400, 1520, 1680, 1710, 1900, 1980, 2016, 2052, 2070, 2090,
  2200, 2220, 2223, 2240, 2280, 2300, 2394, 2470, 2520, 2640,
  2660, 2688, 2736, 2793, 2800, 2850, 2997, 3024, 3078, 3080,
  3200, 3220, 3300, 3330, 3360, 3640, 3700, 3705, 3762, 3920,
  3960, 3990, 4032, 4070, 4100, 4140, 4400, 4440, 4446, 4480,
  4536, 4600, 4760, 4810, 4830, 5060, 5110, 5120, 5180, 5187,
  5460, 5500, 5520, 5544, 5550, 5760, 5880, 5920, 5928, 5940,
  5994, 6048, 6050, 6132, 6210, 6290, 6400, 6440, 6552, 6600,
  6660, 6669, 6720, 6762, 6900, 7040, 7056, 7104, 7150, 7182,
  7215, 7300, 7326, 7360, 7380, 7452, 7644, 7695, 7700, 7728,
  7770, 7820, 7920, 8030, 8064, 8200, 8250, 8280, 8320, 8694,
  8736, 8740, 8800, 8880, 8991, 9020, 9100, 9108, 9216, 9324,
  9350, 9408, 9600, 9660, 9828, 9900, 9990]

def layer3 : List ℕ := [10080, 10260, 11000, 11100, 11200, 11340, 11400, 12600, 13200, 13300,
  13440, 14000, 15120, 15200, 16800, 17100, 18144, 19000, 19800, 20007,
  20160, 20520, 20700, 20900, 22000, 22200, 22230, 22400, 22680, 22800,
  23000, 23760, 23940, 24192, 24700, 25200, 26400, 26600, 26880, 27360,
  27930, 28000, 28500, 29970, 30240, 30780, 30800, 32000, 32200, 33000,
  33300, 33600, 35640, 36288, 36400, 37000, 37050, 37260, 37620, 39200,
  39600, 39900, 40014, 40320, 40700, 41000, 41400, 43092, 44000, 44400,
  44460, 44800, 45360, 46000, 47520, 47600, 48100, 48300, 50274, 50600,
  51100, 51200, 51800, 51870, 54432, 54600, 55000, 55200, 55404, 55440,
  55500, 55890, 57600, 58800, 59200, 59280, 59400, 59940, 60021, 60480,
  60500, 61320, 62100, 62900, 64000, 64400, 64638, 65520, 66000, 66600,
  66690, 67200, 67620, 69000, 70400, 70560, 71040, 71280, 71500, 71820,
  72150, 72576, 73000, 73260, 73600, 73800, 73872, 74520, 76440, 76950,
  77000, 77280, 77700, 78200, 79200, 80028, 80300, 80640, 80919, 81648,
  82000, 82500, 82800, 83200, 86940, 87360, 87400, 88000, 88800, 89910,
  90200, 91000, 91080, 92160, 93240, 93500, 94080, 96000, 96600, 96768,
  98280, 98496, 99000, 99900]

def layer4 : List ℕ := [100800, 102060, 102600, 110000, 111000, 112000, 113400, 114000, 126000, 132000,
  133000, 134400, 140000, 151200, 152000, 168000, 171000, 181440, 190000, 198000,
  200070, 201600, 204120, 205200, 207000, 209000, 220000, 222000, 222300, 224000,
  226800, 228000, 230000, 237600, 239400, 241920, 247000, 252000, 264000, 266000,
  268800, 272160, 273600, 279300, 280000, 285000, 299700, 302400, 307800, 308000,
  320000, 322000, 330000, 333000, 336000, 356400, 360126, 362880, 364000, 370000,
  370500, 372600, 376200, 392000, 396000, 399000, 400140, 403200, 407000, 408240,
  410000, 414000, 430920, 440000, 444000, 444600, 448000, 453600, 460000, 475200,
  476000, 481000, 483000, 502740, 503010, 506000, 511000, 512000, 518000, 518700,
  540189, 544320, 546000, 550000, 552000, 554040, 554400, 555000, 558900, 576000,
  588000, 592000, 592800, 594000, 599400, 600210, 604800, 605000, 613200, 621000,
  629000, 640000, 641520, 644000, 646380, 653184, 655200, 660000, 666000, 666900,
  672000, 676200, 690000, 704000, 705600, 710400, 712800, 715000, 718200, 720252,
  721500, 725760, 730000, 732600, 736000, 738000, 738720, 745200, 764400, 769500,
  770000, 772800, 777000, 782000, 792000, 800280, 803000, 806400, 809190, 816480,
  820000, 825000, 828000, 832000, 869400, 873600, 874000, 880000, 888000, 899100,
  902000, 910000, 910800, 921600, 932400, 935000, 940800, 960000, 962280, 966000,
  967680, 982800, 984960, 990000, 999000]

def layer5 : List ℕ := [1008000, 1020600, 1026000, 1100000, 1110000, 1120000, 1134000, 1140000, 1260000, 1320000,
  1330000, 1344000, 1400000, 1512000, 1520000, 1680000, 1710000, 1814400, 1900000, 1980000,
  2000700, 2016000, 2041200, 2052000, 2070000, 2090000, 2200000, 2220000, 2223000, 2240000,
  2268000, 2280000, 2300000, 2376000, 2394000, 2419200, 2470000, 2520000, 2640000, 2660000,
  2688000, 2721600, 2736000, 2755620, 2793000, 2800000, 2850000, 2997000, 3024000, 3078000,
  3080000, 3200000, 3220000, 3300000, 3330000, 3360000, 3564000, 3601260, 3628800, 3640000,
  3700000, 3705000, 3726000, 3762000, 3920000, 3960000, 3990000, 4001400, 4032000, 4070000,
  4082400, 4100000, 4140000, 4309200, 4400000, 4440000, 4446000, 4480000, 4536000, 4600000,
  4752000, 4760000, 4810000, 4830000, 5027400, 5030100, 5060000, 5110000, 5120000, 5180000,
  5187000, 5401890, 5443200, 5460000, 5500000, 5520000, 5540400, 5544000, 5550000, 5589000,
  5760000, 5880000, 5920000, 5928000, 5940000, 5994000, 6002100, 6048000, 6050000, 6132000,
  6210000, 6290000, 6400000, 6415200, 6440000, 6463800, 6531840, 6552000, 6600000, 6660000,
  6669000, 6720000, 6762000, 6900000, 7040000, 7056000, 7104000, 7128000, 7150000, 7182000,
  7202520, 7215000, 7257600, 7300000, 7326000, 7348320, 7360000, 7380000, 7387200, 7452000,
  7644000, 7695000, 7700000, 7728000, 7770000, 7820000, 7920000, 8002800, 8030000, 8064000,
  8091900, 8164800, 8200000, 8250000, 8280000, 8320000, 8694000, 8736000, 8740000, 8800000,
  8880000, 8991000, 9020000, 9100000, 9108000, 9216000, 9324000, 9350000, 9408000, 9600000,
  9622800, 9660000, 9676800, 9723402, 9828000, 9849600, 9900000, 9990000]

def layer6 : List ℕ := [10080000, 10206000, 10260000, 11000000, 11100000, 11200000, 11340000, 11400000, 12600000, 13200000,
  13300000, 13440000, 14000000, 15120000, 15200000, 16800000, 17100000, 18144000, 19000000, 19800000,
  20007000, 20160000, 20412000, 20520000, 20700000, 20900000, 22000000, 22200000, 22230000, 22400000,
  22680000, 22800000, 23000000, 23760000, 23940000, 24192000, 24700000, 25200000, 26400000, 26600000,
  26880000, 27216000, 27360000, 27556200, 27930000, 28000000, 28500000, 29970000, 30240000, 30780000,
  30800000, 32000000, 32200000, 33000000, 33300000, 33600000, 35640000, 36012600, 36288000, 36400000,
  37000000, 37050000, 37260000, 37620000, 39200000, 39600000, 39900000, 40014000, 40320000, 40700000,
  40824000, 41000000, 41400000, 43092000, 44000000, 44400000, 44460000, 44800000, 45360000, 46000000,
  47520000, 47600000, 48100000, 48300000, 50274000, 50301000, 50600000, 51100000, 51200000, 51800000,
  51870000, 54018900, 54432000, 54600000, 55000000, 55200000, 55404000, 55440000, 55500000, 55890000,
  57600000, 58800000, 59200000, 59280000, 59400000, 59940000, 60021000, 60480000, 60500000, 61320000,
  62100000, 62900000, 64000000, 64152000, 64400000, 64638000, 65318400, 65520000, 66000000, 66600000,
  66690000, 67200000, 67620000, 69000000, 70400000, 70560000, 71040000, 71280000, 71500000, 71820000,
  72025200, 72150000, 72576000, 73000000, 73260000, 73483200, 73600000, 73800000, 73872000, 74401740,
  74520000, 76440000, 76950000, 77000000, 77280000, 77700000, 78200000, 79200000, 80028000, 80300000,
  80640000, 80919000, 81648000, 82000000, 82500000, 82800000, 83200000, 86940000, 87360000, 87400000,
  88000000, 88800000, 89910000, 90200000, 91000000, 91080000, 92160000, 93240000, 93500000, 94080000,
  96000000, 96228000, 96600000, 96768000, 97234020, 98280000, 98496000, 99000000, 99900000]

def layer : ℕ → List ℕ
  | 0 => layer0
  | 1 => layer1
  | 2 => layer2
  | 3 => layer3
  | 4 => layer4
  | 5 => layer5
  | 6 => layer6
  | _ => []

end A389364Proof


namespace A389364Proof

open OMA.S_oeis_a389364 HarshadCertificate


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance chainDecidable (n d : ℕ) : Decidable (chain n d) := by
  induction d generalizing n with
  | zero => unfold chain; infer_instance
  | succ d ih =>
    unfold chain
    letI := ih (n / digitSum n)
    infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_length {n : ℕ} (h : chain n 0) : dl n = 2 := by
  have hu : dl n ≤ 2 :=
    (Nat.digits_length_le_iff (b := 10) (k := 2) (by decide) n).2 h.2.1
  have hl : 1 < dl n :=
    (Nat.lt_digits_length_iff (b := 10) (k := 1) (by decide) n).2 h.1
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chain_pos {n d : ℕ} (h : chain n d) : 0 < n := by
  cases d with
  | zero => have := h.1; omega
  | succ d =>
    have hs := h.1
    have hn := Nat.digit_sum_le 10 n
    change ds n ≤ n at hn
    change 1 < ds n at hs
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chain_ds {n d : ℕ} (h : chain n d) : 1 < ds n := by
  cases d with
  | zero => have hs : ds n = 10 := h.2.2; omega
  | succ d => exact h.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chain_product {n d : ℕ} (h : chain n (d + 1)) :
    n = (n / ds n) * ds n := (Nat.div_mul_cancel h.2.1).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chain_length {n d : ℕ} (h : chain n d) : d + 2 ≤ dl n := by
  induction d generalizing n with
  | zero => rw [root_length h]
  | succ d ih =>
    have ht := ih h.2.2
    change d + 2 ≤ dl (n / ds n) at ht
    have hdrop := step_dl_lt (chain_pos h) (chain_product h) (chain_ds h.2.2)
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tight_tail {n d : ℕ} (h : chain n (d + 1))
    (hl : dl n = d + 3) : dl (n / ds n) = d + 2 := by
  have hmin := chain_length h.2.2
  change d + 2 ≤ dl (n / ds n) at hmin
  have hdrop := step_dl_lt (chain_pos h) (chain_product h) (chain_ds h.2.2)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_layer {n : ℕ} (h : chain n 0) : n ∈ layer 0 := by
  have cert : ∀ n : Fin 100, chain n.val 0 → n.val ∈ layer 0 := by decide +kernel
  exact cert ⟨n, h.2.1⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layer_bound {d n : ℕ} (hd : d ≤ 6) (hn : n ∈ layer d) :
    n < 100000000 := by
  have cert : (List.range 7).all
      (fun d => (layer d).all (fun n => decide (n < 100000000))) = true := by
    decide +kernel
  have hrow := List.all_eq_true.mp cert d (List.mem_range.mpr (by omega))
  have hnum := List.all_eq_true.mp hrow n hn
  simpa using hnum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_bound {d a s : ℕ} (hd : d ≤ 6) (ha : a ∈ layer d)
    (hs : s ≤ 81) : a * s < 10 ^ 10 := by
  have hb : a ≤ 99999999 := by have := layer_bound hd ha; omega
  exact lt_of_le_of_lt (Nat.mul_le_mul hb hs) (by decide)

def layerSoundCheck (d : ℕ) : Bool :=
  (layer d).all fun n => chainBFast 10 n d && decide (dlFast 10 n = d + 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layer_sound {d n : ℕ} (hd : d ≤ 6) (h : n ∈ layer d) :
    chain n d ∧ dl n = d + 2 := by
  have cert : (List.range 7).all layerSoundCheck = true := by decide +kernel
  have hrow := List.all_eq_true.mp cert d (List.mem_range.mpr (by omega))
  unfold layerSoundCheck at hrow
  have hn := List.all_eq_true.mp hrow n h
  have hp : chainBFast 10 n d = true ∧ dlFast 10 n = d + 2 := by simpa using hn
  have hb : n < 10 ^ 10 := lt_trans (layer_bound hd h) (by decide)
  exact ⟨(chainBFast_spec hb).mp hp.1, (dlFast_eq hb).symm.trans hp.2⟩

def transitionRow (d a : ℕ) : Bool :=
  (List.range (9 * (d + 3) + 1)).all fun s =>
    if dsFast 10 (a * s) = s ∧ dlFast 10 (a * s) = d + 3
    then decide (a * s ∈ layer (d + 1)) else true

def transitionChunk_0_0 : List ℕ := [19, 28, 37, 46, 55, 64, 73, 82]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_0_0_ok : transitionChunk_0_0.all (transitionRow 0) = true := by decide +kernel

def transitionChunk_0_1 : List ℕ := [91]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_0_1_ok : transitionChunk_0_1.all (transitionRow 0) = true := by decide +kernel

def transitionChunk_1_0 : List ℕ := [110, 111, 112, 114, 133, 140, 152, 171]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_0_ok : transitionChunk_1_0.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_1_1 : List ℕ := [190, 209, 220, 222, 224, 228, 230, 247]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_1_ok : transitionChunk_1_1.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_1_2 : List ℕ := [252, 266, 280, 285, 308, 320, 322, 330]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_2_ok : transitionChunk_1_2.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_1_3 : List ℕ := [333, 336, 364, 370, 392, 399, 407, 410]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_3_ok : transitionChunk_1_3.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_1_4 : List ℕ := [414, 440, 444, 448, 460, 476, 481, 506]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_4_ok : transitionChunk_1_4.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_1_5 : List ℕ := [511, 512, 518, 550, 552, 555, 588, 592]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_5_ok : transitionChunk_1_5.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_1_6 : List ℕ := [605, 629, 640, 644, 660, 666, 690, 704]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_6_ok : transitionChunk_1_6.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_1_7 : List ℕ := [715, 730, 736, 770, 777, 782, 803, 820]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_7_ok : transitionChunk_1_7.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_1_8 : List ℕ := [825, 828, 832, 874, 880, 888, 902, 910]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_8_ok : transitionChunk_1_8.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_1_9 : List ℕ := [935, 960, 966, 990, 999]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_1_9_ok : transitionChunk_1_9.all (transitionRow 1) = true := by decide +kernel

def transitionChunk_2_0 : List ℕ := [1008, 1026, 1100, 1110, 1120, 1140, 1260, 1320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_0_ok : transitionChunk_2_0.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_1 : List ℕ := [1330, 1344, 1400, 1520, 1680, 1710, 1900, 1980]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_1_ok : transitionChunk_2_1.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_2 : List ℕ := [2016, 2052, 2070, 2090, 2200, 2220, 2223, 2240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_2_ok : transitionChunk_2_2.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_3 : List ℕ := [2280, 2300, 2394, 2470, 2520, 2640, 2660, 2688]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_3_ok : transitionChunk_2_3.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_4 : List ℕ := [2736, 2793, 2800, 2850, 2997, 3024, 3078, 3080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_4_ok : transitionChunk_2_4.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_5 : List ℕ := [3200, 3220, 3300, 3330, 3360, 3640, 3700, 3705]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_5_ok : transitionChunk_2_5.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_6 : List ℕ := [3762, 3920, 3960, 3990, 4032, 4070, 4100, 4140]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_6_ok : transitionChunk_2_6.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_7 : List ℕ := [4400, 4440, 4446, 4480, 4536, 4600, 4760, 4810]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_7_ok : transitionChunk_2_7.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_8 : List ℕ := [4830, 5060, 5110, 5120, 5180, 5187, 5460, 5500]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_8_ok : transitionChunk_2_8.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_9 : List ℕ := [5520, 5544, 5550, 5760, 5880, 5920, 5928, 5940]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_9_ok : transitionChunk_2_9.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_10 : List ℕ := [5994, 6048, 6050, 6132, 6210, 6290, 6400, 6440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_10_ok : transitionChunk_2_10.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_11 : List ℕ := [6552, 6600, 6660, 6669, 6720, 6762, 6900, 7040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_11_ok : transitionChunk_2_11.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_12 : List ℕ := [7056, 7104, 7150, 7182, 7215, 7300, 7326, 7360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_12_ok : transitionChunk_2_12.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_13 : List ℕ := [7380, 7452, 7644, 7695, 7700, 7728, 7770, 7820]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_13_ok : transitionChunk_2_13.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_14 : List ℕ := [7920, 8030, 8064, 8200, 8250, 8280, 8320, 8694]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_14_ok : transitionChunk_2_14.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_15 : List ℕ := [8736, 8740, 8800, 8880, 8991, 9020, 9100, 9108]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_15_ok : transitionChunk_2_15.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_16 : List ℕ := [9216, 9324, 9350, 9408, 9600, 9660, 9828, 9900]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_16_ok : transitionChunk_2_16.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_2_17 : List ℕ := [9990]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_2_17_ok : transitionChunk_2_17.all (transitionRow 2) = true := by decide +kernel

def transitionChunk_3_0 : List ℕ := [10080, 10260, 11000, 11100, 11200, 11340, 11400, 12600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_0_ok : transitionChunk_3_0.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_1 : List ℕ := [13200, 13300, 13440, 14000, 15120, 15200, 16800, 17100]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_1_ok : transitionChunk_3_1.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_2 : List ℕ := [18144, 19000, 19800, 20007, 20160, 20520, 20700, 20900]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_2_ok : transitionChunk_3_2.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_3 : List ℕ := [22000, 22200, 22230, 22400, 22680, 22800, 23000, 23760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_3_ok : transitionChunk_3_3.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_4 : List ℕ := [23940, 24192, 24700, 25200, 26400, 26600, 26880, 27360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_4_ok : transitionChunk_3_4.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_5 : List ℕ := [27930, 28000, 28500, 29970, 30240, 30780, 30800, 32000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_5_ok : transitionChunk_3_5.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_6 : List ℕ := [32200, 33000, 33300, 33600, 35640, 36288, 36400, 37000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_6_ok : transitionChunk_3_6.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_7 : List ℕ := [37050, 37260, 37620, 39200, 39600, 39900, 40014, 40320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_7_ok : transitionChunk_3_7.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_8 : List ℕ := [40700, 41000, 41400, 43092, 44000, 44400, 44460, 44800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_8_ok : transitionChunk_3_8.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_9 : List ℕ := [45360, 46000, 47520, 47600, 48100, 48300, 50274, 50600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_9_ok : transitionChunk_3_9.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_10 : List ℕ := [51100, 51200, 51800, 51870, 54432, 54600, 55000, 55200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_10_ok : transitionChunk_3_10.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_11 : List ℕ := [55404, 55440, 55500, 55890, 57600, 58800, 59200, 59280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_11_ok : transitionChunk_3_11.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_12 : List ℕ := [59400, 59940, 60021, 60480, 60500, 61320, 62100, 62900]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_12_ok : transitionChunk_3_12.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_13 : List ℕ := [64000, 64400, 64638, 65520, 66000, 66600, 66690, 67200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_13_ok : transitionChunk_3_13.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_14 : List ℕ := [67620, 69000, 70400, 70560, 71040, 71280, 71500, 71820]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_14_ok : transitionChunk_3_14.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_15 : List ℕ := [72150, 72576, 73000, 73260, 73600, 73800, 73872, 74520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_15_ok : transitionChunk_3_15.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_16 : List ℕ := [76440, 76950, 77000, 77280, 77700, 78200, 79200, 80028]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_16_ok : transitionChunk_3_16.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_17 : List ℕ := [80300, 80640, 80919, 81648, 82000, 82500, 82800, 83200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_17_ok : transitionChunk_3_17.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_18 : List ℕ := [86940, 87360, 87400, 88000, 88800, 89910, 90200, 91000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_18_ok : transitionChunk_3_18.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_19 : List ℕ := [91080, 92160, 93240, 93500, 94080, 96000, 96600, 96768]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_19_ok : transitionChunk_3_19.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_3_20 : List ℕ := [98280, 98496, 99000, 99900]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_3_20_ok : transitionChunk_3_20.all (transitionRow 3) = true := by decide +kernel

def transitionChunk_4_0 : List ℕ := [100800, 102060, 102600, 110000, 111000, 112000, 113400, 114000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_0_ok : transitionChunk_4_0.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_1 : List ℕ := [126000, 132000, 133000, 134400, 140000, 151200, 152000, 168000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_1_ok : transitionChunk_4_1.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_2 : List ℕ := [171000, 181440, 190000, 198000, 200070, 201600, 204120, 205200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_2_ok : transitionChunk_4_2.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_3 : List ℕ := [207000, 209000, 220000, 222000, 222300, 224000, 226800, 228000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_3_ok : transitionChunk_4_3.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_4 : List ℕ := [230000, 237600, 239400, 241920, 247000, 252000, 264000, 266000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_4_ok : transitionChunk_4_4.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_5 : List ℕ := [268800, 272160, 273600, 279300, 280000, 285000, 299700, 302400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_5_ok : transitionChunk_4_5.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_6 : List ℕ := [307800, 308000, 320000, 322000, 330000, 333000, 336000, 356400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_6_ok : transitionChunk_4_6.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_7 : List ℕ := [360126, 362880, 364000, 370000, 370500, 372600, 376200, 392000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_7_ok : transitionChunk_4_7.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_8 : List ℕ := [396000, 399000, 400140, 403200, 407000, 408240, 410000, 414000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_8_ok : transitionChunk_4_8.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_9 : List ℕ := [430920, 440000, 444000, 444600, 448000, 453600, 460000, 475200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_9_ok : transitionChunk_4_9.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_10 : List ℕ := [476000, 481000, 483000, 502740, 503010, 506000, 511000, 512000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_10_ok : transitionChunk_4_10.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_11 : List ℕ := [518000, 518700, 540189, 544320, 546000, 550000, 552000, 554040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_11_ok : transitionChunk_4_11.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_12 : List ℕ := [554400, 555000, 558900, 576000, 588000, 592000, 592800, 594000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_12_ok : transitionChunk_4_12.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_13 : List ℕ := [599400, 600210, 604800, 605000, 613200, 621000, 629000, 640000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_13_ok : transitionChunk_4_13.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_14 : List ℕ := [641520, 644000, 646380, 653184, 655200, 660000, 666000, 666900]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_14_ok : transitionChunk_4_14.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_15 : List ℕ := [672000, 676200, 690000, 704000, 705600, 710400, 712800, 715000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_15_ok : transitionChunk_4_15.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_16 : List ℕ := [718200, 720252, 721500, 725760, 730000, 732600, 736000, 738000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_16_ok : transitionChunk_4_16.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_17 : List ℕ := [738720, 745200, 764400, 769500, 770000, 772800, 777000, 782000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_17_ok : transitionChunk_4_17.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_18 : List ℕ := [792000, 800280, 803000, 806400, 809190, 816480, 820000, 825000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_18_ok : transitionChunk_4_18.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_19 : List ℕ := [828000, 832000, 869400, 873600, 874000, 880000, 888000, 899100]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_19_ok : transitionChunk_4_19.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_20 : List ℕ := [902000, 910000, 910800, 921600, 932400, 935000, 940800, 960000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_20_ok : transitionChunk_4_20.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_4_21 : List ℕ := [962280, 966000, 967680, 982800, 984960, 990000, 999000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_4_21_ok : transitionChunk_4_21.all (transitionRow 4) = true := by decide +kernel

def transitionChunk_5_0 : List ℕ := [1008000, 1020600, 1026000, 1100000, 1110000, 1120000, 1134000, 1140000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_0_ok : transitionChunk_5_0.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_1 : List ℕ := [1260000, 1320000, 1330000, 1344000, 1400000, 1512000, 1520000, 1680000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_1_ok : transitionChunk_5_1.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_2 : List ℕ := [1710000, 1814400, 1900000, 1980000, 2000700, 2016000, 2041200, 2052000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_2_ok : transitionChunk_5_2.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_3 : List ℕ := [2070000, 2090000, 2200000, 2220000, 2223000, 2240000, 2268000, 2280000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_3_ok : transitionChunk_5_3.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_4 : List ℕ := [2300000, 2376000, 2394000, 2419200, 2470000, 2520000, 2640000, 2660000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_4_ok : transitionChunk_5_4.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_5 : List ℕ := [2688000, 2721600, 2736000, 2755620, 2793000, 2800000, 2850000, 2997000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_5_ok : transitionChunk_5_5.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_6 : List ℕ := [3024000, 3078000, 3080000, 3200000, 3220000, 3300000, 3330000, 3360000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_6_ok : transitionChunk_5_6.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_7 : List ℕ := [3564000, 3601260, 3628800, 3640000, 3700000, 3705000, 3726000, 3762000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_7_ok : transitionChunk_5_7.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_8 : List ℕ := [3920000, 3960000, 3990000, 4001400, 4032000, 4070000, 4082400, 4100000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_8_ok : transitionChunk_5_8.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_9 : List ℕ := [4140000, 4309200, 4400000, 4440000, 4446000, 4480000, 4536000, 4600000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_9_ok : transitionChunk_5_9.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_10 : List ℕ := [4752000, 4760000, 4810000, 4830000, 5027400, 5030100, 5060000, 5110000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_10_ok : transitionChunk_5_10.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_11 : List ℕ := [5120000, 5180000, 5187000, 5401890, 5443200, 5460000, 5500000, 5520000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_11_ok : transitionChunk_5_11.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_12 : List ℕ := [5540400, 5544000, 5550000, 5589000, 5760000, 5880000, 5920000, 5928000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_12_ok : transitionChunk_5_12.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_13 : List ℕ := [5940000, 5994000, 6002100, 6048000, 6050000, 6132000, 6210000, 6290000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_13_ok : transitionChunk_5_13.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_14 : List ℕ := [6400000, 6415200, 6440000, 6463800, 6531840, 6552000, 6600000, 6660000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_14_ok : transitionChunk_5_14.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_15 : List ℕ := [6669000, 6720000, 6762000, 6900000, 7040000, 7056000, 7104000, 7128000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_15_ok : transitionChunk_5_15.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_16 : List ℕ := [7150000, 7182000, 7202520, 7215000, 7257600, 7300000, 7326000, 7348320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_16_ok : transitionChunk_5_16.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_17 : List ℕ := [7360000, 7380000, 7387200, 7452000, 7644000, 7695000, 7700000, 7728000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_17_ok : transitionChunk_5_17.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_18 : List ℕ := [7770000, 7820000, 7920000, 8002800, 8030000, 8064000, 8091900, 8164800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_18_ok : transitionChunk_5_18.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_19 : List ℕ := [8200000, 8250000, 8280000, 8320000, 8694000, 8736000, 8740000, 8800000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_19_ok : transitionChunk_5_19.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_20 : List ℕ := [8880000, 8991000, 9020000, 9100000, 9108000, 9216000, 9324000, 9350000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_20_ok : transitionChunk_5_20.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_21 : List ℕ := [9408000, 9600000, 9622800, 9660000, 9676800, 9723402, 9828000, 9849600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_21_ok : transitionChunk_5_21.all (transitionRow 5) = true := by decide +kernel

def transitionChunk_5_22 : List ℕ := [9900000, 9990000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionChunk_5_22_ok : transitionChunk_5_22.all (transitionRow 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transition_verified {d : ℕ} (hd : d < 6) :
    (layer d).all (transitionRow d) = true := by
  interval_cases d
  · change (transitionChunk_0_0 ++ transitionChunk_0_1).all (transitionRow 0) = true
    simp only [List.all_append, Bool.and_eq_true, and_assoc]
    exact ⟨transitionChunk_0_0_ok, transitionChunk_0_1_ok⟩
  · change (transitionChunk_1_0 ++ transitionChunk_1_1 ++ transitionChunk_1_2 ++ transitionChunk_1_3 ++ transitionChunk_1_4 ++ transitionChunk_1_5 ++ transitionChunk_1_6 ++ transitionChunk_1_7 ++ transitionChunk_1_8 ++ transitionChunk_1_9).all (transitionRow 1) = true
    simp only [List.all_append, Bool.and_eq_true, and_assoc]
    exact ⟨transitionChunk_1_0_ok, transitionChunk_1_1_ok, transitionChunk_1_2_ok, transitionChunk_1_3_ok, transitionChunk_1_4_ok, transitionChunk_1_5_ok, transitionChunk_1_6_ok, transitionChunk_1_7_ok, transitionChunk_1_8_ok, transitionChunk_1_9_ok⟩
  · change (transitionChunk_2_0 ++ transitionChunk_2_1 ++ transitionChunk_2_2 ++ transitionChunk_2_3 ++ transitionChunk_2_4 ++ transitionChunk_2_5 ++ transitionChunk_2_6 ++ transitionChunk_2_7 ++ transitionChunk_2_8 ++ transitionChunk_2_9 ++ transitionChunk_2_10 ++ transitionChunk_2_11 ++ transitionChunk_2_12 ++ transitionChunk_2_13 ++ transitionChunk_2_14 ++ transitionChunk_2_15 ++ transitionChunk_2_16 ++ transitionChunk_2_17).all (transitionRow 2) = true
    simp only [List.all_append, Bool.and_eq_true, and_assoc]
    exact ⟨transitionChunk_2_0_ok, transitionChunk_2_1_ok, transitionChunk_2_2_ok, transitionChunk_2_3_ok, transitionChunk_2_4_ok, transitionChunk_2_5_ok, transitionChunk_2_6_ok, transitionChunk_2_7_ok, transitionChunk_2_8_ok, transitionChunk_2_9_ok, transitionChunk_2_10_ok, transitionChunk_2_11_ok, transitionChunk_2_12_ok, transitionChunk_2_13_ok, transitionChunk_2_14_ok, transitionChunk_2_15_ok, transitionChunk_2_16_ok, transitionChunk_2_17_ok⟩
  · change (transitionChunk_3_0 ++ transitionChunk_3_1 ++ transitionChunk_3_2 ++ transitionChunk_3_3 ++ transitionChunk_3_4 ++ transitionChunk_3_5 ++ transitionChunk_3_6 ++ transitionChunk_3_7 ++ transitionChunk_3_8 ++ transitionChunk_3_9 ++ transitionChunk_3_10 ++ transitionChunk_3_11 ++ transitionChunk_3_12 ++ transitionChunk_3_13 ++ transitionChunk_3_14 ++ transitionChunk_3_15 ++ transitionChunk_3_16 ++ transitionChunk_3_17 ++ transitionChunk_3_18 ++ transitionChunk_3_19 ++ transitionChunk_3_20).all (transitionRow 3) = true
    simp only [List.all_append, Bool.and_eq_true, and_assoc]
    exact ⟨transitionChunk_3_0_ok, transitionChunk_3_1_ok, transitionChunk_3_2_ok, transitionChunk_3_3_ok, transitionChunk_3_4_ok, transitionChunk_3_5_ok, transitionChunk_3_6_ok, transitionChunk_3_7_ok, transitionChunk_3_8_ok, transitionChunk_3_9_ok, transitionChunk_3_10_ok, transitionChunk_3_11_ok, transitionChunk_3_12_ok, transitionChunk_3_13_ok, transitionChunk_3_14_ok, transitionChunk_3_15_ok, transitionChunk_3_16_ok, transitionChunk_3_17_ok, transitionChunk_3_18_ok, transitionChunk_3_19_ok, transitionChunk_3_20_ok⟩
  · change (transitionChunk_4_0 ++ transitionChunk_4_1 ++ transitionChunk_4_2 ++ transitionChunk_4_3 ++ transitionChunk_4_4 ++ transitionChunk_4_5 ++ transitionChunk_4_6 ++ transitionChunk_4_7 ++ transitionChunk_4_8 ++ transitionChunk_4_9 ++ transitionChunk_4_10 ++ transitionChunk_4_11 ++ transitionChunk_4_12 ++ transitionChunk_4_13 ++ transitionChunk_4_14 ++ transitionChunk_4_15 ++ transitionChunk_4_16 ++ transitionChunk_4_17 ++ transitionChunk_4_18 ++ transitionChunk_4_19 ++ transitionChunk_4_20 ++ transitionChunk_4_21).all (transitionRow 4) = true
    simp only [List.all_append, Bool.and_eq_true, and_assoc]
    exact ⟨transitionChunk_4_0_ok, transitionChunk_4_1_ok, transitionChunk_4_2_ok, transitionChunk_4_3_ok, transitionChunk_4_4_ok, transitionChunk_4_5_ok, transitionChunk_4_6_ok, transitionChunk_4_7_ok, transitionChunk_4_8_ok, transitionChunk_4_9_ok, transitionChunk_4_10_ok, transitionChunk_4_11_ok, transitionChunk_4_12_ok, transitionChunk_4_13_ok, transitionChunk_4_14_ok, transitionChunk_4_15_ok, transitionChunk_4_16_ok, transitionChunk_4_17_ok, transitionChunk_4_18_ok, transitionChunk_4_19_ok, transitionChunk_4_20_ok, transitionChunk_4_21_ok⟩
  · change (transitionChunk_5_0 ++ transitionChunk_5_1 ++ transitionChunk_5_2 ++ transitionChunk_5_3 ++ transitionChunk_5_4 ++ transitionChunk_5_5 ++ transitionChunk_5_6 ++ transitionChunk_5_7 ++ transitionChunk_5_8 ++ transitionChunk_5_9 ++ transitionChunk_5_10 ++ transitionChunk_5_11 ++ transitionChunk_5_12 ++ transitionChunk_5_13 ++ transitionChunk_5_14 ++ transitionChunk_5_15 ++ transitionChunk_5_16 ++ transitionChunk_5_17 ++ transitionChunk_5_18 ++ transitionChunk_5_19 ++ transitionChunk_5_20 ++ transitionChunk_5_21 ++ transitionChunk_5_22).all (transitionRow 5) = true
    simp only [List.all_append, Bool.and_eq_true, and_assoc]
    exact ⟨transitionChunk_5_0_ok, transitionChunk_5_1_ok, transitionChunk_5_2_ok, transitionChunk_5_3_ok, transitionChunk_5_4_ok, transitionChunk_5_5_ok, transitionChunk_5_6_ok, transitionChunk_5_7_ok, transitionChunk_5_8_ok, transitionChunk_5_9_ok, transitionChunk_5_10_ok, transitionChunk_5_11_ok, transitionChunk_5_12_ok, transitionChunk_5_13_ok, transitionChunk_5_14_ok, transitionChunk_5_15_ok, transitionChunk_5_16_ok, transitionChunk_5_17_ok, transitionChunk_5_18_ok, transitionChunk_5_19_ok, transitionChunk_5_20_ok, transitionChunk_5_21_ok, transitionChunk_5_22_ok⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_step {d a s : ℕ} (hd : d < 6) (ha : a ∈ layer d)
    (hs : s ≤ 9 * (d + 3)) (hds : ds (a * s) = s) (hl : dl (a * s) = d + 3) :
    a * s ∈ layer (d + 1) := by
  have hdrow := transition_verified hd
  have harow := List.all_eq_true.mp hdrow a ha
  unfold transitionRow at harow
  have hsrow := List.all_eq_true.mp harow s (List.mem_range.mpr (by omega))
  have hb := product_bound (by omega : d ≤ 6) ha (by omega : s ≤ 81)
  have hfds := (dsFast_eq hb).trans hds
  have hfl := (dlFast_eq hb).trans hl
  simpa [hfds, hfl] using hsrow

def stableRow (a : ℕ) : Bool :=
  (List.range 82).all fun s =>
    if dsFast 10 (a * s) = s ∧ dlFast 10 (a * s) = 9
    then decide (a * s / 10 ∈ layer 6 ∧ a * s = 10 * (a * s / 10)) else true

def stableChunk_0 : List ℕ := [10080000, 10206000, 10260000, 11000000, 11100000, 11200000, 11340000, 11400000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_0_ok : stableChunk_0.all (stableRow) = true := by decide +kernel

def stableChunk_1 : List ℕ := [12600000, 13200000, 13300000, 13440000, 14000000, 15120000, 15200000, 16800000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_1_ok : stableChunk_1.all (stableRow) = true := by decide +kernel

def stableChunk_2 : List ℕ := [17100000, 18144000, 19000000, 19800000, 20007000, 20160000, 20412000, 20520000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_2_ok : stableChunk_2.all (stableRow) = true := by decide +kernel

def stableChunk_3 : List ℕ := [20700000, 20900000, 22000000, 22200000, 22230000, 22400000, 22680000, 22800000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_3_ok : stableChunk_3.all (stableRow) = true := by decide +kernel

def stableChunk_4 : List ℕ := [23000000, 23760000, 23940000, 24192000, 24700000, 25200000, 26400000, 26600000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_4_ok : stableChunk_4.all (stableRow) = true := by decide +kernel

def stableChunk_5 : List ℕ := [26880000, 27216000, 27360000, 27556200, 27930000, 28000000, 28500000, 29970000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_5_ok : stableChunk_5.all (stableRow) = true := by decide +kernel

def stableChunk_6 : List ℕ := [30240000, 30780000, 30800000, 32000000, 32200000, 33000000, 33300000, 33600000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_6_ok : stableChunk_6.all (stableRow) = true := by decide +kernel

def stableChunk_7 : List ℕ := [35640000, 36012600, 36288000, 36400000, 37000000, 37050000, 37260000, 37620000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_7_ok : stableChunk_7.all (stableRow) = true := by decide +kernel

def stableChunk_8 : List ℕ := [39200000, 39600000, 39900000, 40014000, 40320000, 40700000, 40824000, 41000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_8_ok : stableChunk_8.all (stableRow) = true := by decide +kernel

def stableChunk_9 : List ℕ := [41400000, 43092000, 44000000, 44400000, 44460000, 44800000, 45360000, 46000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_9_ok : stableChunk_9.all (stableRow) = true := by decide +kernel

def stableChunk_10 : List ℕ := [47520000, 47600000, 48100000, 48300000, 50274000, 50301000, 50600000, 51100000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_10_ok : stableChunk_10.all (stableRow) = true := by decide +kernel

def stableChunk_11 : List ℕ := [51200000, 51800000, 51870000, 54018900, 54432000, 54600000, 55000000, 55200000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_11_ok : stableChunk_11.all (stableRow) = true := by decide +kernel

def stableChunk_12 : List ℕ := [55404000, 55440000, 55500000, 55890000, 57600000, 58800000, 59200000, 59280000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_12_ok : stableChunk_12.all (stableRow) = true := by decide +kernel

def stableChunk_13 : List ℕ := [59400000, 59940000, 60021000, 60480000, 60500000, 61320000, 62100000, 62900000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_13_ok : stableChunk_13.all (stableRow) = true := by decide +kernel

def stableChunk_14 : List ℕ := [64000000, 64152000, 64400000, 64638000, 65318400, 65520000, 66000000, 66600000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_14_ok : stableChunk_14.all (stableRow) = true := by decide +kernel

def stableChunk_15 : List ℕ := [66690000, 67200000, 67620000, 69000000, 70400000, 70560000, 71040000, 71280000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_15_ok : stableChunk_15.all (stableRow) = true := by decide +kernel

def stableChunk_16 : List ℕ := [71500000, 71820000, 72025200, 72150000, 72576000, 73000000, 73260000, 73483200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_16_ok : stableChunk_16.all (stableRow) = true := by decide +kernel

def stableChunk_17 : List ℕ := [73600000, 73800000, 73872000, 74401740, 74520000, 76440000, 76950000, 77000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_17_ok : stableChunk_17.all (stableRow) = true := by decide +kernel

def stableChunk_18 : List ℕ := [77280000, 77700000, 78200000, 79200000, 80028000, 80300000, 80640000, 80919000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_18_ok : stableChunk_18.all (stableRow) = true := by decide +kernel

def stableChunk_19 : List ℕ := [81648000, 82000000, 82500000, 82800000, 83200000, 86940000, 87360000, 87400000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_19_ok : stableChunk_19.all (stableRow) = true := by decide +kernel

def stableChunk_20 : List ℕ := [88000000, 88800000, 89910000, 90200000, 91000000, 91080000, 92160000, 93240000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_20_ok : stableChunk_20.all (stableRow) = true := by decide +kernel

def stableChunk_21 : List ℕ := [93500000, 94080000, 96000000, 96228000, 96600000, 96768000, 97234020, 98280000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_21_ok : stableChunk_21.all (stableRow) = true := by decide +kernel

def stableChunk_22 : List ℕ := [98496000, 99000000, 99900000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stableChunk_22_ok : stableChunk_22.all (stableRow) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_verified : (layer 6).all stableRow = true := by
  change (stableChunk_0 ++ stableChunk_1 ++ stableChunk_2 ++ stableChunk_3 ++ stableChunk_4 ++ stableChunk_5 ++ stableChunk_6 ++ stableChunk_7 ++ stableChunk_8 ++ stableChunk_9 ++ stableChunk_10 ++ stableChunk_11 ++ stableChunk_12 ++ stableChunk_13 ++ stableChunk_14 ++ stableChunk_15 ++ stableChunk_16 ++ stableChunk_17 ++ stableChunk_18 ++ stableChunk_19 ++ stableChunk_20 ++ stableChunk_21 ++ stableChunk_22).all (stableRow) = true
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨stableChunk_0_ok, stableChunk_1_ok, stableChunk_2_ok, stableChunk_3_ok, stableChunk_4_ok, stableChunk_5_ok, stableChunk_6_ok, stableChunk_7_ok, stableChunk_8_ok, stableChunk_9_ok, stableChunk_10_ok, stableChunk_11_ok, stableChunk_12_ok, stableChunk_13_ok, stableChunk_14_ok, stableChunk_15_ok, stableChunk_16_ok, stableChunk_17_ok, stableChunk_18_ok, stableChunk_19_ok, stableChunk_20_ok, stableChunk_21_ok, stableChunk_22_ok⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_step {a s : ℕ} (ha : a ∈ layer 6) (hs : s ≤ 81)
    (hds : ds (a * s) = s) (hl : dl (a * s) = 9) :
    a * s / 10 ∈ layer 6 ∧ a * s = 10 * (a * s / 10) := by
  have cert := stable_verified
  have hrow := List.all_eq_true.mp cert a ha
  unfold stableRow at hrow
  have hsrow := List.all_eq_true.mp hrow s (List.mem_range.mpr (by omega))
  have hb := product_bound (d := 6) (by decide) ha hs
  have hfds := (dsFast_eq hb).trans hds
  have hfl := (dlFast_eq hb).trans hl
  simpa [hfds, hfl] using hsrow

def predecessorRow (d n : ℕ) : Bool :=
  if 9723402 < n ∧ n ≠ 74401740
  then decide (n / 10 ∈ layer (d - 1) ∧ n = 10 * (n / 10) ∧ 0 < d - 1)
  else true

def predecessorCheck (d : ℕ) : Bool := (layer d).all (predecessorRow d)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_predecessor {d n : ℕ} (hd : d ≤ 6) (hn : n ∈ layer d)
    (hlarge : 9723402 < n) (hne : n ≠ 74401740) :
    n / 10 ∈ layer (d - 1) ∧ n = 10 * (n / 10) ∧ 0 < d - 1 := by
  have cert : (List.range 7).all predecessorCheck = true := by decide +kernel
  have hdrow := List.all_eq_true.mp cert d (List.mem_range.mpr (by omega))
  unfold predecessorCheck at hdrow
  have hnrow := List.all_eq_true.mp hdrow n hn
  simpa [predecessorRow, hlarge, hne] using hnrow

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chain_of_product {n m d : ℕ} (hs : 1 < ds n)
    (he : n = m * ds n) (hc : chain m d) : chain n (d + 1) := by
  have hq : n / ds n = m := by
    calc
      _ = (m * ds n) / ds n := congrArg (fun x => x / ds n) he
      _ = m := Nat.mul_div_cancel _ (by omega)
  exact ⟨hs, ⟨m, by change n = ds n * m; simpa only [Nat.mul_comm] using he⟩, hq.symm ▸ hc⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chain_mul_ten {n d : ℕ} (hc : chain n d) : chain (n * 10) (d + 1) := by
  have hdsm (n : ℕ) : ds (n * 10) = ds n := by
    simpa using ds_mul_pow10 n 1
  induction d generalizing n with
  | zero =>
    have hs : ds n = 10 := hc.2.2
    apply chain_of_product (m := n) (by rw [hdsm, hs]; decide)
    · rw [hdsm, hs]
    · exact hc
  | succ d ih =>
    apply chain_of_product (m := (n / ds n) * 10)
    · rw [hdsm]; exact hc.1
    · rw [hdsm]
      have hn := chain_product hc
      calc
        _ = ((n / ds n) * ds n) * 10 := congrArg (fun x => x * 10) hn
        _ = _ := by ring
    · exact ih hc.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chain_mul_pow10 {n d : ℕ} (hc : chain n d) (k : ℕ) :
    chain (n * 10 ^ k) (d + k) := by
  induction k with
  | zero => simpa using hc
  | succ k ih => simpa [pow_succ, Nat.mul_assoc, Nat.add_assoc] using chain_mul_ten ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem term_mul_pow10 {n : ℕ} (hn : IsTerm n) (k : ℕ) : IsTerm (n * 10 ^ k) := by
  obtain ⟨d, hd, hc, hl⟩ := hn
  refine ⟨d + k, by omega, chain_mul_pow10 hc k, ?_⟩
  change dl (n * 10 ^ k) = d + k + 2
  rw [dl_mul_pow10 (chain_pos hc) k]
  change dl n = d + 2 at hl
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tight_classify {n d : ℕ} (hc : chain n d) (hl : dl n = d + 2) :
    ∃ a ∈ layer (min d 6), n = a * 10 ^ (d - 6) := by
  induction d generalizing n with
  | zero => exact ⟨n, root_layer hc, by simp⟩
  | succ d ih =>
    have ht : dl (n / ds n) = d + 2 := tight_tail hc (by omega)
    obtain ⟨a, ha, he⟩ := ih hc.2.2 ht
    have hprod : n = (a * ds n) * 10 ^ (d - 6) := by
      calc
        _ = (n / ds n) * ds n := chain_product hc
        _ = (a * 10 ^ (d - 6)) * ds n := congrArg (fun x => x * ds n) he
        _ = _ := by ring
    by_cases hd : d < 6
    · have hdl : d ≤ 6 := by omega
      have han : a ∈ layer d := by simpa [Nat.min_eq_left hdl] using ha
      have hean : n = a * ds n := by simpa [Nat.sub_eq_zero_of_le hdl] using hprod
      have hs : ds n ≤ 9 * (d + 3) := by
        have := ds_le_nine_dl n
        omega
      have hnlayer : n ∈ layer (d + 1) := by
        rw [hean]
        exact finite_step hd han hs (by rw [← hean]) (by rw [← hean]; omega)
      refine ⟨n, ?_, ?_⟩
      · simpa [Nat.min_eq_left (show d + 1 ≤ 6 by omega)] using hnlayer
      · simp [Nat.sub_eq_zero_of_le (show d + 1 ≤ 6 by omega)]
    · have hd6 : 6 ≤ d := by omega
      have ha6 : a ∈ layer 6 := by simpa [Nat.min_eq_right hd6] using ha
      have hap : 0 < a := chain_pos (layer_sound (d := 6) (by decide) ha6).1
      have hsp : 0 < ds n := by have := chain_ds hc; omega
      have hasp : 0 < a * ds n := Nat.mul_pos hap hsp
      have hsum : ds (a * ds n) = ds n := by
        calc
          _ = ds ((a * ds n) * 10 ^ (d - 6)) := (ds_mul_pow10 _ _).symm
          _ = _ := congrArg ds hprod.symm
      have hlen : dl (a * ds n) = 9 := by
        have hh : dl n = dl (a * ds n) + (d - 6) :=
          (congrArg dl hprod).trans (dl_mul_pow10 hasp (d - 6))
        omega
      have hs81 : ds n ≤ 81 := by
        have hh := ds_le_nine_dl (a * ds n)
        rw [hsum, hlen] at hh
        omega
      obtain ⟨hb, heb⟩ := stable_step ha6 hs81 hsum hlen
      refine ⟨a * ds n / 10, ?_, ?_⟩
      · simpa [Nat.min_eq_right (show 6 ≤ d + 1 by omega)] using hb
      · calc
          _ = (a * ds n) * 10 ^ (d - 6) := hprod
          _ = (10 * (a * ds n / 10)) * 10 ^ (d - 6) := congrArg (fun x => x * 10 ^ (d - 6)) heb
          _ = (a * ds n / 10) * 10 ^ (d + 1 - 6) := by
            rw [show d + 1 - 6 = (d - 6) + 1 by omega, pow_succ]
            ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem term_predecessor {n : ℕ} (hn : IsTerm n) (hlarge : 9723402 < n)
    (hne : n ≠ 74401740) : ∃ m : ℕ, IsTerm m ∧ n = 10 * m := by
  obtain ⟨d, hd, hc, hl⟩ := hn
  change dl n = d + 2 at hl
  obtain ⟨a, ha, he⟩ := tight_classify hc hl
  by_cases hd6 : d ≤ 6
  · have han : n ∈ layer d := by
      have hae : n = a := by simpa [Nat.sub_eq_zero_of_le hd6] using he
      simpa [Nat.min_eq_left hd6, ← hae] using ha
    obtain ⟨hm, heq, hp⟩ := finite_predecessor hd6 han hlarge hne
    obtain ⟨hcm, hlm⟩ := layer_sound (by omega : d - 1 ≤ 6) hm
    exact ⟨n / 10, ⟨d - 1, hp, hcm, hlm⟩, heq⟩
  · have hda : 6 ≤ d := by omega
    have ha6 : a ∈ layer 6 := by simpa [Nat.min_eq_right hda] using ha
    obtain ⟨hca, hla⟩ := layer_sound (d := 6) (by decide) ha6
    have hat : IsTerm a := ⟨6, by decide, hca, hla⟩
    refine ⟨a * 10 ^ (d - 7), term_mul_pow10 hat (d - 7), ?_⟩
    calc
      _ = a * 10 ^ (d - 6) := he
      _ = 10 * (a * 10 ^ (d - 7)) := by
        rw [show d - 6 = (d - 7) + 1 by omega, pow_succ]
        ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_term : IsTerm 9723402 := by
  have hc := layer_sound (d := 5) (n := 9723402) (by decide) (by decide +kernel)
  exact ⟨5, by decide, hc.1, hc.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem second_term : IsTerm 74401740 := by
  have hc := layer_sound (d := 6) (n := 74401740) (by decide) (by decide +kernel)
  exact ⟨6, by decide, hc.1, hc.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_primitive : ¬ ∃ m : ℕ, IsTerm m ∧ 9723402 = 10 * m := by
  rintro ⟨m, _, h⟩
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem second_primitive : ¬ ∃ m : ℕ, IsTerm m ∧ 74401740 = 10 * m := by
  rintro ⟨m, ⟨d, hd, hc, hl⟩, he⟩
  have hm : m = 7440174 := by omega
  subst m
  have hb : 7440174 < 10 ^ 10 := by decide
  have hdigit : digitLength 7440174 = 7 :=
    (dlFast_eq hb).symm.trans (by decide +kernel)
  have hdepth : d = 5 := by omega
  subst d
  have hn : chainBFast 10 7440174 5 ≠ true := by decide +kernel
  exact hn ((chainBFast_spec hb).mpr hc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete :
    IsTerm 9723402 ∧ IsTerm 74401740 ∧
    (¬ ∃ m : ℕ, IsTerm m ∧ 9723402 = 10 * m) ∧
    (¬ ∃ m : ℕ, IsTerm m ∧ 74401740 = 10 * m) ∧
    (∀ n : ℕ, IsTerm n → 9723402 < n → n ≠ 74401740 →
      ∃ m : ℕ, IsTerm m ∧ n = 10 * m) := by
  exact ⟨first_term, second_term, first_primitive, second_primitive,
    fun _ h hl he => term_predecessor h hl he⟩

end A389364Proof


theorem OMA.solution : type_of% @OMA.S_oeis_a389364.main :=
  A389364Proof.complete
