import OMAReductions.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2_R1

/-!
# The middle interval of a dense restricted sumset

Reserve g+1 disjoint adjacent pairs of indices, choosing one index from each.
The differences within the pairs are positive and together have at most g
units of excess over one per pair. Their subset sums therefore fill an
interval of length at least g+1. Permuting the pairs with the remaining
chosen and unchosen single indices changes the base sum by at most g+1
per interchange. This connects the arrangements near the two extreme sums.
-/

open Finset

namespace DenseFill

/-- Positive weights of average strictly below two have a gapless set of subset sums. -/
theorem sums_complete (w : ℕ → ℕ) (D : Finset ℕ) (pos : ∀ i ∈ D, 1 ≤ w i)
    (small : ∑ i ∈ D, w i < 2*D.card) (v : ℕ) (hv : v ≤ ∑ i ∈ D, w i) :
    ∃ J ⊆ D, ∑ i ∈ J, w i = v := by
  classical
  induction D using Finset.strongInduction generalizing v with
  | H D ih =>
    by_cases unit : ∀ i ∈ D, w i = 1
    · have sum_on (T : Finset ℕ) (hT : T ⊆ D) : ∑ i ∈ T, w i = T.card := by
        simpa using Finset.sum_congr (s₂ := T) rfl (fun i hi => unit i (hT hi))
      obtain ⟨J,hJ,hc⟩ := Finset.exists_subset_card_eq (show v ≤ D.card by rwa [← sum_on D (by rfl)])
      exact ⟨J,hJ,(sum_on J hJ).trans hc⟩
    · push Not at unit
      obtain ⟨i,hi,hn⟩ := unit
      let E := D.erase i
      have sub : E ⊆ D := Finset.erase_subset _ _
      have ec : E.card + 1 = D.card := Finset.card_erase_add_one hi
      have es : w i + ∑ j ∈ E, w j = ∑ j ∈ D, w j := Finset.add_sum_erase D w hi
      have wi := pos i hi
      have lb : E.card ≤ ∑ j ∈ E, w j := by
        simpa using Finset.sum_le_sum (s := E) (f := fun _ => 1) (g := w) (fun j hj => pos j (sub hj))
      have smaller := ih E (Finset.erase_ssubset hi) (fun j hj => pos j (sub hj)) (by omega)
      by_cases h : v ≤ ∑ j ∈ E, w j
      · obtain ⟨J,hJ,hv⟩ := smaller v h
        exact ⟨J,hJ.trans sub,hv⟩
      · obtain ⟨J,hJ,hs⟩ := smaller (v-w i) (by omega)
        have ni : i ∉ J := fun hh => Finset.notMem_erase i D (hJ hh)
        exact ⟨insert i J,Finset.insert_subset hi (hJ.trans sub),by rw [Finset.sum_insert ni,hs]; omega⟩

/-- A pair occupies two adjacent indices and contributes one chosen index. -/
inductive Tile | vacant | fixed | pair deriving DecidableEq
open Tile

def width : Tile → ℕ | pair => 2 | _ => 1
def count : Tile → ℕ | vacant => 0 | _ => 1
def dim (w : List Tile) := (w.map width).sum
def size (w : List Tile) := (w.map count).sum

def pairs (i : ℕ) : List Tile → Finset ℕ
  | [] => ∅
  | a::as => if a = pair then insert i (pairs (i+width a) as) else pairs (i+width a) as

def base (b : ℕ → ℕ) (i : ℕ) : List Tile → ℕ
  | [] => 0
  | a::as => (if a = vacant then 0 else b i) + base b (i+width a) as

theorem pairs_bounds (w : List Tile) (i : ℕ) :
    ∀ j ∈ pairs i w, i ≤ j ∧ j+1 < i+dim w := by
  induction w generalizing i with
  | nil => simp [pairs]
  | cons a w ih =>
    have e := ih (i+width a)
    have pos : 0 < width a := by cases a <;> decide
    rcases a with _|_|_ <;> simp only [pairs,dim,List.map_cons,List.sum_cons,width] at * <;>
      simp_all <;> grind

theorem pairs_card (w : List Tile) (i : ℕ) : (pairs i w).card = w.count pair := by
  induction w generalizing i with
  | nil => simp [pairs]
  | cons a w ih =>
    have pos : 0 < width a := by cases a <;> decide
    have ni : i ∉ pairs (i+width a) w := by
      intro h; have := (pairs_bounds w _ i h).1; omega
    cases a <;> simp [pairs,ni,ih]

theorem realize (b : ℕ → ℕ) (n : ℕ) (inc : ∀ i, i+1<n → b i < b (i+1))
    (w : List Tile) (i : ℕ) (end_le : i + dim w ≤ n) (J : Finset ℕ) (sub : J ⊆ pairs i w) :
    ∃ I : Finset ℕ, (∀ j ∈ I, i ≤ j ∧ j < i+dim w) ∧ I.card = size w ∧
      ∑ j ∈ I, b j = base b i w + ∑ j ∈ J, (b (j+1)-b j) := by
  induction w generalizing i J with
  | nil =>
    have : J = ∅ := Finset.subset_empty.mp sub
    exact ⟨∅,by simp,by simp [size],by simp [this,base]⟩
  | cons a w ih =>
    have len : dim (a::w) = width a + dim w := rfl
    have num : size (a::w) = count a + size w := rfl
    let E := J.erase i
    have sub' : E ⊆ pairs (i+width a) w := by
      intro x hx
      obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
      have := sub hx
      cases a <;> simpa [pairs,ne] using this
    obtain ⟨I,hi,hc,hs⟩ := ih (i+width a) (by omega) E sub'
    have ib : ∀ x ∈ I, i+width a ≤ x ∧ x < i+dim (a::w) := by
      intro x hx; have := hi x hx; omega
    have add_at (j : ℕ) (hj : i ≤ j ∧ j < i+width a) :
        (∀ x ∈ insert j I, i ≤ x ∧ x < i+dim (a::w)) ∧
        (insert j I).card = I.card+1 ∧ ∑ x ∈ insert j I, b x = b j+∑ x ∈ I, b x := by
      have nj : j ∉ I := fun h => (by have := (ib j h).1; omega)
      refine ⟨?_,Finset.card_insert_of_notMem nj,Finset.sum_insert nj⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · omega
      · have := ib x hx; omega
    by_cases hj : i ∈ J
    · have ha : a = pair := by
        have hm := sub hj
        by_contra h
        simp only [pairs,if_neg h] at hm
        have := (pairs_bounds w _ _ hm).1
        cases a <;> simp_all [width]
      subst a
      have ex := add_at (i+1) (by simp [width])
      have dj := Finset.add_sum_erase J (fun j => b (j+1)-b j) hj
      have dj' : b (i+1)-b i + ∑ x ∈ E, (b (x+1)-b x) = ∑ x ∈ J, (b (x+1)-b x) := dj
      have ineq := inc i (by simp [dim,width] at end_le; omega)
      refine ⟨insert (i+1) I,ex.1,by simp_all [count,Nat.add_comm],?_⟩
      rw [ex.2.2,hs]
      simp only [base,reduceCtorEq,if_false]
      omega
    · have he : E = J := Finset.erase_eq_of_notMem hj
      rcases a with _|_|_
      · refine ⟨I,fun x hx => by have := ib x hx; exact ⟨by omega,this.2⟩,by simp_all [count,Nat.add_comm],?_⟩
        simpa [base,he] using hs
      all_goals
        have ex := add_at i (by simp [width])
        refine ⟨insert i I,ex.1,by simp_all [count,Nat.add_comm],?_⟩
        rw [ex.2.2,hs,he]
        simp [base,Nat.add_assoc]

theorem excess_sum {n g : ℕ} {b : ℕ → ℕ} (inc : ∀ i, i+1<n → b i < b (i+1))
    (endpt : b (n-1) = b 0 + (n-1) + g) :
    ∑ j ∈ range (n-1), (b (j+1)-b j-1) = g := by
  have telescopes (i : ℕ) (hi : i ≤ n-1) :
      (∑ j ∈ range i, (b (j+1)-b j-1)) + b 0 + i = b i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have := inc i (by omega)
      rw [sum_range_succ]
      omega
  have := telescopes (n-1) (by rfl)
  omega

theorem growth {n g : ℕ} {b : ℕ → ℕ} (inc : ∀ i, i+1<n → b i < b (i+1))
    (endpt : b (n-1) = b 0 + (n-1) + g) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : i ≤ j) : b j ≤ b i + (j-i) + g := by
  have grow (k l : ℕ) (hkl : k ≤ l) (hl : l < n) : b k + (l-k) ≤ b l := by
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l hkl ih =>
      have := ih (by omega)
      have := inc l (by omega)
      omega
  have := grow 0 i (by omega) hi
  have := grow j (n-1) (by omega) (by omega)
  omega

theorem flexible {n g : ℕ} {b : ℕ → ℕ} (inc : ∀ i, i+1<n → b i < b (i+1))
    (endpt : b (n-1) = b 0 + (n-1) + g) (w : List Tile)
    (len : dim w = n) (np : w.count pair = g+1) {v : ℕ}
    (lo : base b 0 w ≤ v) (hi : v ≤ base b 0 w + (g+1)) :
    ∃ I : Finset ℕ, I ⊆ range n ∧ I.card = size w ∧ ∑ j ∈ I, b j = v := by
  let D := pairs 0 w
  have dc : D.card = g+1 := (pairs_card w 0).trans np
  have inside : D ⊆ range (n-1) := by
    intro j hj
    have := (pairs_bounds w 0 j hj).2
    rw [len] at this
    exact mem_range.mpr (by omega)
  let f := fun j => b (j+1)-b j
  have pos : ∀ j ∈ D, 1 ≤ f j := by
    intro j hj
    have := mem_range.mp (inside hj)
    have := inc j (by omega)
    dsimp [f]; omega
  have extra := Finset.sum_le_sum_of_subset (f := fun j => b (j+1)-b j-1) inside
  rw [excess_sum inc endpt] at extra
  have cost : ∑ j ∈ D, f j = D.card + ∑ j ∈ D, (f j-1) := by
    calc
      _ = ∑ j ∈ D, (1+(f j-1)) := sum_congr rfl (fun j hj => by have := pos j hj; omega)
      _ = _ := by simp [sum_add_distrib]
  obtain ⟨J,hJ,sumJ⟩ := sums_complete f D pos (by change ∑ j ∈ D, (f j-1) ≤ g at extra; omega)
    (v-base b 0 w) (by omega)
  obtain ⟨I,hI,hc,hs⟩ := realize b n inc w 0 (by omega) J hJ
  refine ⟨I,fun j hj => mem_range.mpr (by have := (hI j hj).2; omega),hc,?_⟩
  change ∑ j ∈ I, b j = base b 0 w + ∑ j ∈ J, f j at hs
  omega

theorem base_append (b : ℕ → ℕ) (w u : List Tile) (i : ℕ) :
    base b i (w++u) = base b i w + base b (i+dim w) u := by
  induction w generalizing i with
  | nil => simp [base,dim]
  | cons a w ih => simp [base,dim,ih,Nat.add_assoc]

theorem swap_near {n g : ℕ} {b : ℕ → ℕ} (inc : ∀ i, i+1<n → b i < b (i+1))
    (endpt : b (n-1) = b 0 + (n-1) + g) (l : List Tile) (a c : Tile) (r : List Tile)
    (hn : dim (l++a::c::r) = n) :
    base b 0 (l++c::a::r) ≤ base b 0 (l++a::c::r) + (g+1) := by
  let i := dim l
  have step (j : ℕ) (hj : j+1 < n) := growth inc endpt (i := j) (j := j+1) (by omega) hj (by omega)
  have inc0 := inc i
  have inc1 := inc (i+1)
  have h0 := step i
  have h1 := step (i+1)
  have len : i+width a+width c+dim r = n := by simpa [i,dim,Nat.add_assoc] using hn
  simp only [base_append,Nat.zero_add]
  change base b 0 l + base b i (c::a::r) ≤ base b 0 l + base b i (a::c::r) + (g+1)
  cases a <;> cases c <;> simp [base,width,Nat.add_assoc] at * <;> omega

theorem perm_transport {α : Type} (P : List α → Prop)
    (step : ∀ l x y r, P (l++x::y::r) → P (l++y::x::r)) {u w : List α} (h : u.Perm w)
    (p : P u) : P w := by
  have aux (l : List α) : P (l++u) → P (l++w) := by
    clear p
    induction h generalizing l with
    | nil => exact id
    | cons x h ih => simpa using ih (l++[x])
    | swap x y r => apply step
    | trans h₁ h₂ ih₁ ih₂ => exact fun hp => ih₂ l (ih₁ l hp)
  simpa using aux [] (by simpa using p)

theorem interpolate {n s g v : ℕ} {b : ℕ → ℕ} (inc : ∀ i, i+1<n → b i < b (i+1))
    (endpt : b (n-1) = b 0 + (n-1) + g) (u w : List Tile) (hperm : u.Perm w)
    (hw : dim w = n) (hs : size w = s) (hp : w.count pair = g+1)
    (start : base b 0 u ≤ v) (finish : v ≤ base b 0 w) :
    ∃ I : Finset ℕ, I ⊆ range n ∧ I.card = s ∧ ∑ j ∈ I, b j = v := by
  by_contra no
  let P := fun t : List Tile => dim t = n → size t = s → t.count pair = g+1 → base b 0 t ≤ v
  have away (t : List Tile) (ht : dim t = n) (cs : size t = s) (cp : t.count pair = g+1)
      (low : base b 0 t ≤ v) : base b 0 t + (g+1) < v := by
    by_contra! high
    exact no (by simpa only [cs] using flexible inc endpt t ht cp low high)
  have step (l : List Tile) (x y : Tile) (r : List Tile) (h : P (l++x::y::r)) : P (l++y::x::r) := by
    intro hdim hsize hcount
    have perm : (l++x::y::r).Perm (l++y::x::r) := (List.Perm.swap y x r).append_left l
    have ht : dim (l++x::y::r) = n := (perm.map width).sum_eq.trans hdim
    have cs : size (l++x::y::r) = s := (perm.map count).sum_eq.trans hsize
    have cp := (perm.count_eq pair).trans hcount
    have := away _ ht cs cp (h ht cs cp)
    have := swap_near inc endpt l x y r ht
    omega
  have last := perm_transport P step hperm (fun _ _ _ => start)
  have := away w hw hs hp (last hw hs hp)
  omega

theorem base_rep (b : ℕ → ℕ) (a : Tile) (k i : ℕ) :
    base b i (List.replicate k a) =
      ∑ j ∈ range k, (if a = vacant then 0 else b (i+j*width a)) := by
  induction k generalizing i with
  | zero => simp [base]
  | succ k ih =>
    rw [List.replicate_succ,base,ih,Finset.sum_range_succ' ]
    simp only [Nat.zero_mul,Nat.add_zero,Nat.succ_mul]
    rw [Nat.add_comm (if a = vacant then 0 else b i)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show i+width a+j*width a=i+(j*width a+width a) by omega]

theorem left_and_right {n s g : ℕ} {b : ℕ → ℕ} (inc : ∀ i, i+1<n → b i < b (i+1))
    (endpt : b (n-1) = b 0 + (n-1) + g) (h₁ : g+1 ≤ s) (h₂ : s+g+1 ≤ n) :
    ∃ u w : List Tile, u.Perm w ∧ dim w = n ∧ size w = s ∧ w.count pair = g+1 ∧
      base b 0 u ≤ (∑ i ∈ range s, b i) + 2*(g+1)^2 ∧
      (∑ i ∈ Ico (n-s) n, b i) ≤ base b 0 w + 2*(g+1)^2 := by
  let p := g+1
  let f := s-p
  let z := n-s-p
  let F := List.replicate f fixed
  let Z := List.replicate z vacant
  let D := List.replicate p pair
  have hfs : f+p = s := by dsimp [f,p]; omega
  have hzn : z+2*p+f = n := by dsimp [z,f,p]; omega
  have hzp : z+p = n-s := by dsimp [z,p]; omega
  have lenF : dim F = f := by simp [dim,F,width]
  have lenZ : dim Z = z := by simp [dim,Z,width]
  have lenD : dim D = 2*p := by simp [dim,D,width,Nat.mul_comm]
  have dapp (u w : List Tile) : dim (u++w) = dim u+dim w := by simp [dim]
  have leftF (i : ℕ) : base b i F = ∑ j ∈ range f, b (i+j) := by simp [F,base_rep,width]
  have leftZ (i : ℕ) : base b i Z = 0 := by simp [Z,base_rep]
  have leftD (i : ℕ) : base b i D = ∑ j ∈ range p, b (i+2*j) := by simp [D,base_rep,width,Nat.mul_comm]
  refine ⟨F++D++Z,Z++D++F,?_,?_,?_,?_,?_,?_⟩
  · apply List.perm_iff_count.mpr
    intro t
    simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  · simp only [dapp,lenZ,lenD,lenF,hzn]
  · simp [F,Z,D,size,count]; omega
  · have z0 : Z.count pair = 0 := List.count_eq_zero.mpr (by simp [Z])
    have f0 : F.count pair = 0 := List.count_eq_zero.mpr (by simp [F])
    simp [f0,z0,D,p]
  · simp only [base_append,leftF,leftZ,leftD,dapp,lenF,lenD,Nat.zero_add,Nat.add_zero]
    have eq : ∑ j ∈ range s, b j = (∑ j ∈ range f, b j) + ∑ j ∈ range p, b (f+j) := by
      rw [← hfs]; exact Finset.sum_range_add b f p
    rw [eq]
    have bound : ∑ j ∈ range p, b (f+2*j) ≤ ∑ j ∈ range p, (b (f+j)+(p+g)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := mem_range.mp hj
      have := growth inc endpt (i := f+j) (j := f+2*j) (by omega) (by omega) (by omega)
      omega
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at bound
    dsimp only [p] at *
    nlinarith
  · simp only [base_append,leftF,leftZ,leftD,dapp,lenZ,lenD,zero_add]
    have eq : ∑ i ∈ Ico (n-s) n, b i = (∑ j ∈ range p, b (z+p+j)) +
        ∑ j ∈ range f, b (z+2*p+j) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have nlen : n-(n-s)=p+f := by omega
      rw [nlen,Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl; intro j _; congr 1; omega
      · apply Finset.sum_congr rfl; intro j _; congr 1; omega
    rw [eq]
    have bound : ∑ j ∈ range p, b (z+p+j) ≤ ∑ j ∈ range p, (b (z+2*j)+(p+g)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := mem_range.mp hj
      have := growth inc endpt (i := z+2*j) (j := z+p+j) (by omega) (by omega) (by omega)
      omega
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at bound
    dsimp only [p] at *
    nlinarith

theorem fill (n s g : ℕ) (b : ℕ → ℕ) (inc : ∀ i, i+1<n → b i < b (i+1))
    (endpt : b (n-1) = b 0+(n-1)+g) (h₁ : g+1 ≤ s) (h₂ : s+g+1 ≤ n)
    (v : ℕ) (lo : (∑ i ∈ range s, b i)+2*(g+1)^2 ≤ v)
    (hi : v+2*(g+1)^2 ≤ ∑ i ∈ Ico (n-s) n, b i) :
    ∃ I : Finset ℕ, I ⊆ range n ∧ I.card = s ∧ ∑ j ∈ I, b j = v := by
  obtain ⟨u,w,h,hw,hs,hp,lower,upper⟩ := left_and_right inc endpt h₁ h₂
  exact interpolate inc endpt u w h hw hs hp (by omega) (by omega)

end DenseFill

theorem OMA.solution : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2_R1.H2 := by
  exact DenseFill.fill
