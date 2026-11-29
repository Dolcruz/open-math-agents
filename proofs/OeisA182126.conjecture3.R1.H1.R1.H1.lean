import OMAReductions.R_OeisA182126_conjecture3_R1_H1_R1

-- The prime table and its bridge to `Nat.nth` are adapted from the accepted
-- proof by @LordMike of OeisA182126.conjecture2.R1.H1.
-- Ascending trial division stops at the first factor or the square-root bound.
namespace OMA.A182126c3H1Fast

def comp (n d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 => if d * d ≤ n then (n % d == 0) || comp n (d + 1) f else false

theorem comp_spec (n d f : ℕ) :
    comp n d f = true ↔ ∃ v, d ≤ v ∧ v < d + f ∧ v * v ≤ n ∧ n % v = 0 := by
  induction f generalizing d with
  | zero =>
    simp only [comp, Bool.false_eq_true, false_iff]
    rintro ⟨v, h1, h2, _⟩
    omega
  | succ f ih =>
    by_cases hd : d * d ≤ n
    · simp only [comp, if_pos hd, Bool.or_eq_true, beq_iff_eq, ih]
      constructor
      · rintro (h | ⟨v, h1, h2, h3, h4⟩)
        · exact ⟨d, le_rfl, by omega, hd, h⟩
        · exact ⟨v, by omega, by omega, h3, h4⟩
      · rintro ⟨v, h1, h2, h3, h4⟩
        by_cases hv : v = d
        · subst v
          exact Or.inl h4
        · exact Or.inr ⟨v, by omega, by omega, h3, h4⟩
    · simp only [comp, if_neg hd, Bool.false_eq_true, false_iff]
      rintro ⟨v, h1, h2, h3, h4⟩
      exact hd (le_trans (Nat.mul_self_le_mul_self h1) h3)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && !comp n 2 99

theorem isP_iff (n : ℕ) (hn : n ≤ 10200) : isP n = true ↔ n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [Bool.eq_false_iff, ne_eq, comp_spec]
  push Not
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_sq_le_self (by omega) hp
    have hpr : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have h2m := hpr.two_le
    have hle : Nat.minFac n ≤ 100 := by nlinarith
    exact h (Nat.minFac n) h2m (by omega) (by nlinarith)
      (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hd1 hd2 hd3 hd4
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd4) with h | h
    · omega
    · subst h
      nlinarith [hp.two_le]

def packed : ℕ := 0x9c5e6f59bbe6dd9b566cb9b266c39ace6ad9a7e69b9a3e6839a0667b99be6699996659994e64b98fe63b98d6629989e615983e60b98165f997de5e197665cf97365bd96c65ab967e59d965e593963658195ce54f952e54394f6531949e519944e50794064fb93de4f5937e4dd93664d793364cb93164bb92d64af928649b921647f91f647991ae467917e44d910e44190f64299066417902e4058fe63f38fbe3e38f763d58f263c58efe3b18eb63a78e5638f8e0e36b8d8e3598d4e3518d163358cce32f8ca63278c2e3098c0e2f78bb62e58b862db8af62b78a8e29f8a762918a1e28589fe27589ce267898e24f892e23988c622b8896221886e20f882620387ee1f587c61e987961dd875e1c787061b586ce1af8686197865618585f6173857e15b856614f852614184d611384360ff83ee0ef83b60e7838e0c5830e0b982c60ab828608981f607781a6065818e05f814604d811e03380b6029809e01d806e0117ffdff37fadfe77f85fd37eedfb57ebdfa57e75f997e5df917e15f7b7dd5f677d45f4b7d25f397c6df0f7c35f017bf5ef77bbdee37b75ecb7b1dec57b05ebb7ab5ea17a55e8f7a25e7179b5e4f7935e4978f5e2f78ade25785de13782de077805df977d5de1776ddd77715db776cdda77695d9f7665d957625d8775f5d7b75d5d7175a5d637575d53752dd4174fdd3974d5d237485d1b7425cf973cdce17325cb772d5ca5728dc997235c8b7205c737155c4f712dc4570f5c3370b5c2b709dc19704dc096fddbef6f65bd76f45bc56efdba76e75b916e0db7f6dcdb6b6d95b596d55b4f6d1db416cedb376cc5b2f6c95b236c15aff6bedaf36b8dad76b55acf6b25ab96ac5aad6aadaa76a4da896a1da7d69eda6b69a5a516935a3f68d5a2f68b5a236885a176845a05680d9fd67b59db673d9c766d59b166ad9a9668d999665d9936605979656d951652594564cd931646d91563f58f563ad8e5637d8d9635d8d1631d8c162e58b362b58a7627589b623d88561fd87d61dd871619d8556135849610d83b60dd8356075813601d7ff5fd57f35fa57e15f557cb5f257bf5ee57b35e9579f5e6d7955e3577b5ddd7635d757415ccd7275c8d70f5c256f95bdd6ed5bad6e55b856db5b656d35b3d6c35af56b55abd6a95a7d6975a4d67559bd66d59a5655593d64558f563958cd625586d6195855613583d609581d5f7575d5cd57155c156ed5b5566d597564558f560d57f55f556b559d565557d549550d54154f553754ad529549551f545d511542d505539d4e353554cb52f54b752c54a1527d499523547551c546f51ad459513544550ed43350bd421506d3ff4fe53f34fb53eb4f7d3d94f553c34eed3af4e7d39d4e4d3914e2d3874e0537b4db53694d9d35d4d5d34f4d253454d0d3374cb53274c6530d4c1d2fd4b7d2d14b352c14afd2b94ad52b34abd2974a3d27d49e527349c525f494d247490523748c522b48a5223487d21d48351fb47d51ef479d1d747451c5470d1ab469d1a5468519b4635183460516f45a5163457d159451d14544e512d449d115442d10543f50f343c50e743250c142ed0b142bd0a5428d09d424d091421d08541ed07941cd069414503f40f503940ad025408501f403d0033ff4ffb3fbcfe93f64fd33f44fbb3ed4fb33eb4fa73e8cfa13e54f7f3dacf673d6cf593d4cf4f3d34f473d0cf313ca4f253c5cf0d3c2cf073be4eef3bb4edb3b54ed13b0ceb93adceb13a6ce953a3ce8739f4e7539c4e6b3974e59395ce4b38ece3538bce273884e1d385ce0937fcdfd37ccde73794ddb3754dd33734dc9371cdbd36dcdab368cd8d362cd873614d8135e4d693554d4f34fcd3d34b4d2b3484d1f344cd0f340cd0133eccf733c4ceb3394ce3331ccbb32e4cb532ccc9d3254c913224c8331dcc7331b4c61317cc5b3104c3130bcc253044c0b301cbfb2fd4be92f84bdd2f3cbcb2f0cbb92edcb9b2e64b932e34b892decb6f2d94b5d2d5cb512d1cb3f2cb4b292c8cb1b2c54b112c0caf32bc4aed2b9cae52b64acf2b04abd2ad4aab2aa4a9f2a64a972a4ca8b2a14a8129fca7b29d4a6f299ca632984a572924a3d28e4a312884a1f284c9fd27dc9f527bc9eb278c9d9271c9ad26a49a3266c98f262498525dc97125ac95f2564955253c94d252494324d492f24ac925248c91d241c90523e48f523bc8e923848dd236c8cb230c8bf22f48ad229489f226c88321c4869217c85d2164853214484120fc83320a4827208c821205480f20147f71fb47eb1f847db1f4c7cf1f347c91f0c7bb1ed479f1e7478d1e2c7791dcc76d1d847571d547511d3c74b1d147371c9c71f1c4c7091bf46fb1bdc6f11b7c6d91b4c6cd1b146bb1ae46ad1a8c6a11a746851a0c67f19e4665196c655194c64d1924647190463d18bc62b188c61f185c611183460717ec5f3179c5db17545d1173c5cb17245bf16cc5ad16ac5a7167c5991654593163c58115dc5651574557154452f14a4527146c5171454511142c509140c4ff13f44eb13844d5133c4cd131c4c112f44b112a44a31274493122c48111fc469118c45d115444f1124445110c43f10b4427109441b106440f10244070ff43fb0fd43f10f943df0f5c3d10f2c3c70ee43b30eb43a90e843970e3c38b0ddc3730dc436d0d7c35b0d643550d1c33d0cec3370cd432b0ca431d0c4c3050c042f90bd42ef0b9c2e30b742d70b3c2c50af42b30aac2a50a842950a4c28d0a1c2830a0427709ac269099425f0964257094424b090423b08e423308b4223087420b08241fd07dc1f307ac1e7077c1d3073c1cd07241c106ec1b706c41af06941a30664191063418505fc17b05d416f059c161057415b054414b04f413904dc133049411b0464115043c10d041c10103ec0f103bc0e903940e3037c0d3031c0c503040bf02d40b302b40a7028c09d025c095022c089020c07f01c406d01ac06701940610164053013c049011c04300f403b00d402f00ac029009401f0074017004c011003400b001c005000c002

def pAt (i : ℕ) : ℕ := (packed >>> (14 * i)) % 16384

def noP (a : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (isP (a + 1 + d) == false) && noP a d

theorem noP_spec (a d : ℕ) (h : noP a d = true) :
    ∀ x, a < x → x < a + 1 + d → isP x = false := by
  induction d with
  | zero => intro x h1 h2; omega
  | succ d ih =>
    simp only [noP, Bool.and_eq_true, beq_iff_eq] at h
    intro x h1 h2
    by_cases hx : x = a + 1 + d
    · subst hx; exact h.1
    · exact ih h.2 x h1 (by omega)

def allTo (b : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => b n && allTo b n

theorem allTo_spec (b : ℕ → Bool) (n : ℕ) :
    allTo b n = true ↔ ∀ i < n, b i = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih =>
    simp only [allTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, h⟩ i hi
      by_cases he : i = n
      · simpa [he] using hn
      · exact h i (by omega)
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

def rowCheck (i : ℕ) : Bool :=
  let p := pAt i
  let q := pAt (i + 1)
  (decide (p ≤ 10200) && isP p) &&
  ((if i < 1229 then decide (p < q) && noP p (q - p - 1) else true) &&
   (if 60 < i ∧ i < 1227 then
      decide ((pAt (i + 2) - p) * (pAt (i + 2) - q) < pAt (i + 2))
    else true))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_0 : allTo (fun j => rowCheck (0 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_1 : allTo (fun j => rowCheck (100 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_2 : allTo (fun j => rowCheck (200 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_3 : allTo (fun j => rowCheck (300 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_4 : allTo (fun j => rowCheck (400 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_5 : allTo (fun j => rowCheck (500 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_6 : allTo (fun j => rowCheck (600 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_7 : allTo (fun j => rowCheck (700 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_8 : allTo (fun j => rowCheck (800 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_9 : allTo (fun j => rowCheck (900 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_10 : allTo (fun j => rowCheck (1000 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_11 : allTo (fun j => rowCheck (1100 + j)) 100 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked_12 : allTo (fun j => rowCheck (1200 + j)) 30 = true := by
  decide +kernel

theorem rows_checked (i : ℕ) (hi : i < 1230) : rowCheck i = true := by
  by_cases h0 : i < 100
  · have he : 0 + (i - 0) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (0 + j)) 100).1 checked_0
        (i - 0) (by omega)
  by_cases h1 : i < 200
  · have he : 100 + (i - 100) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (100 + j)) 100).1 checked_1
        (i - 100) (by omega)
  by_cases h2 : i < 300
  · have he : 200 + (i - 200) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (200 + j)) 100).1 checked_2
        (i - 200) (by omega)
  by_cases h3 : i < 400
  · have he : 300 + (i - 300) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (300 + j)) 100).1 checked_3
        (i - 300) (by omega)
  by_cases h4 : i < 500
  · have he : 400 + (i - 400) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (400 + j)) 100).1 checked_4
        (i - 400) (by omega)
  by_cases h5 : i < 600
  · have he : 500 + (i - 500) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (500 + j)) 100).1 checked_5
        (i - 500) (by omega)
  by_cases h6 : i < 700
  · have he : 600 + (i - 600) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (600 + j)) 100).1 checked_6
        (i - 600) (by omega)
  by_cases h7 : i < 800
  · have he : 700 + (i - 700) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (700 + j)) 100).1 checked_7
        (i - 700) (by omega)
  by_cases h8 : i < 900
  · have he : 800 + (i - 800) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (800 + j)) 100).1 checked_8
        (i - 800) (by omega)
  by_cases h9 : i < 1000
  · have he : 900 + (i - 900) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (900 + j)) 100).1 checked_9
        (i - 900) (by omega)
  by_cases h10 : i < 1100
  · have he : 1000 + (i - 1000) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (1000 + j)) 100).1 checked_10
        (i - 1000) (by omega)
  by_cases h11 : i < 1200
  · have he : 1100 + (i - 1100) = i := by omega
    simpa only [he] using
      (allTo_spec (fun j => rowCheck (1100 + j)) 100).1 checked_11
        (i - 1100) (by omega)
  have he : 1200 + (i - 1200) = i := by omega
  simpa only [he] using
    (allTo_spec (fun j => rowCheck (1200 + j)) 30).1 checked_12
      (i - 1200) (by omega)

theorem row_props (i : ℕ) (hi : i < 1230) :
    (pAt i ≤ 10200 ∧ isP (pAt i) = true) ∧
    (i < 1229 → pAt i < pAt (i + 1) ∧ noP (pAt i) (pAt (i + 1) - pAt i - 1) = true) ∧
    (60 < i → i < 1227 →
      (pAt (i + 2) - pAt i) * (pAt (i + 2) - pAt (i + 1)) < pAt (i + 2)) := by
  have h := rows_checked i hi
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_, ?_⟩
  · intro hlt
    simpa only [if_pos hlt, Bool.and_eq_true, decide_eq_true_eq] using h.2.1
  · intro hlow hhigh
    simpa only [if_pos (And.intro hlow hhigh), decide_eq_true_eq] using h.2.2

theorem table_prime (i : ℕ) (hi : i < 1230) : (pAt i).Prime :=
  (isP_iff _ (row_props i hi).1.1).1 (row_props i hi).1.2

theorem count_gap (a d : ℕ) (h : ∀ x, a < x → x < a + 1 + d → ¬ Nat.Prime x) :
    Nat.count Nat.Prime (a + 1 + d) = Nat.count Nat.Prime (a + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (fun x h1 h2 => h x h1 (by omega))]
    rw [if_neg (h _ (by omega) (by omega))]
    rfl

theorem table_count : ∀ i < 1230, Nat.count Nat.Prime (pAt i) = i := by
  intro i
  induction i with
  | zero =>
    intro _
    have hp : pAt 0 = 2 := by decide +kernel
    rw [hp]
    decide
  | succ i ih =>
    intro hi
    have hc := ih (by omega)
    have hh := (row_props i (by omega)).2.1 (by omega)
    have hprime := table_prime i (by omega)
    obtain ⟨d, hd⟩ : ∃ d, pAt (i + 1) = pAt i + 1 + d :=
      ⟨_, (Nat.add_sub_of_le (by omega : pAt i + 1 ≤ pAt (i + 1))).symm⟩
    rw [hd, count_gap, Nat.count_succ, hc, if_pos hprime]
    intro x h1 h2 hp
    have hb := (row_props (i + 1) hi).1.1
    have hn := noP_spec _ _ hh.2 x h1 (by omega)
    have ht := (isP_iff x (by omega)).2 hp
    simp_all

theorem table_nth (i : ℕ) (hi : i < 1230) : Nat.nth Nat.Prime i = pAt i := by
  simpa only [table_count i hi] using Nat.nth_count (table_prime i hi)

theorem target : OMA.R_OeisA182126_conjecture3_R1_H1_R1.H1 := by
  intro k hk hr
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlast : Nat.nth Nat.Prime 1229 = 10007 := by
    rw [table_nth 1229 (by omega)]
    decide +kernel
  have hk2 : k + 2 < 1229 := by
    by_contra h
    have hb := hmono.monotone (show 1229 ≤ k + 2 by omega)
    rw [hlast] at hb
    omega
  rw [table_nth k (by omega), table_nth (k + 1) (by omega), table_nth (k + 2) (by omega)]
  exact (row_props k (by omega)).2.2 hk (by omega)

end OMA.A182126c3H1Fast

theorem OMA.solution : OMA.R_OeisA182126_conjecture3_R1_H1_R1.H1 :=
  OMA.A182126c3H1Fast.target
