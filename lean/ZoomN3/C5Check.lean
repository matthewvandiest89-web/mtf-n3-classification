/-
Computation C5 (Theorem 8.7) for the patterns other than `R4`: the checker `c5var` and its soundness.
Types are encoded as 12-bit masks (`enc`).  For a variant (pattern `i`, merged pairs `mask`) the
checker finds either an obstruction (U1) or, for every choice of one mode per split pair
(Corollary 8.5), a hexagon of the pattern met by no live type (U2) in an alternating triple; by
`isHexFrame_of_walk` this is a hexagon frame of `H` (U3).
-/
import ZoomN3.Sec8a
import ZoomN3.C1Norm

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ZoomN3

open Finset Classical

/-! ### Pattern data as bitmasks -/

def nbm (i x : ℕ) : ℕ := (Rrows.getD i []).getD x 0
def RA (i x y : ℕ) : Bool := (nbm i x).testBit y

theorem Rdata_ok : ∀ i < 12, ∀ x < 12, nbm i x < 4096 ∧ (∀ y < 12, RA i x y = RA i y x) ∧
    RA i x x = false := by decide

theorem Rg_adj {i : ℕ} (hi : i < 12) (x y : Fin 12) : (Rg i).Adj x y ↔ RA i x y = true := by
  change symB (rbit Rrows i) x y = true ↔ _
  have hsym := (Rdata_ok i hi x x.2).2.1 y y.2
  have hirr := (Rdata_ok i hi x x.2).2.2
  have e : ∀ p q, rbit Rrows i p q = RA i p q := fun _ _ => rfl
  unfold symB
  rw [e, e, ← hsym]
  by_cases h : (x : ℕ) = y
  · rw [h] at hirr ⊢; simp [hirr]
  · simp [h]

/-- the bitmask of a subset of `Fin 12` -/
def enc (S : Finset (Fin 12)) : ℕ := maskL (((List.finRange 12).filter (· ∈ S)).map Fin.val)

theorem testBit_enc (S : Finset (Fin 12)) (q : ℕ) :
    (enc S).testBit q = if h : q < 12 then decide ((⟨q, h⟩ : Fin 12) ∈ S) else false := by
  unfold enc
  rw [testBit_maskL]
  split_ifs with h
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_decide]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hx; exact ⟨⟨q, h⟩, by simpa using hx, rfl⟩
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_false_iff_not,
      not_exists, not_and]
    intro x _ e; exact h (e ▸ x.2)

theorem enc_bit (S : Finset (Fin 12)) (x : Fin 12) : (enc S).testBit x = decide (x ∈ S) := by
  rw [testBit_enc, dif_pos x.2]

theorem enc_lt (S : Finset (Fin 12)) : enc S < 4096 :=
  Nat.lt_pow_two_of_testBit (n := 12) _ fun q hq => by rw [testBit_enc, dif_neg (by omega)]

theorem bit_hi {m q : ℕ} (hm : m < 4096) (hq : 12 ≤ q) : m.testBit q = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hq
    simpa using this))

/-- a 12-bit mask is the encoding of the set of its bits -/
theorem eq_enc {m : ℕ} {S : Finset (Fin 12)} (hm : m < 4096)
    (h : ∀ x : Fin 12, m.testBit x = decide (x ∈ S)) : m = enc S := by
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < 12
  · have h1 := h ⟨q, hq⟩
    have h2 := enc_bit S ⟨q, hq⟩
    simp only at h1 h2
    rw [h1, h2]
  · rw [bit_hi hm (by omega), bit_hi (enc_lt S) (by omega)]

theorem enc_inj {S S' : Finset (Fin 12)} (h : enc S = enc S') : S = S' := by
  ext x
  have := enc_bit S x
  rw [h, enc_bit] at this
  simpa using this.symm

theorem nbm_eq {i : ℕ} (hi : i < 12) (x : Fin 12) :
    nbm i x = enc (univ.filter fun y => (Rg i).Adj x y) :=
  eq_enc (Rdata_ok i hi x x.2).1 fun y => by
    simp only [mem_filter, mem_univ, true_and, Rg_adj hi]
    rfl

theorem bit_land_ne {m m' : ℕ} {q : ℕ} (h1 : m.testBit q = true) (h2 : m'.testBit q = true) :
    m &&& m' ≠ 0 := by
  intro h
  have := Nat.testBit_land m m' q
  rw [h, h1, h2, Nat.zero_testBit] at this
  simp at this

/-! ### The checker -/

def pcnt (m : ℕ) : ℕ := ((List.range 12).filter m.testBit).length

def quads : List ℕ := (List.range 4096).filter fun m => pcnt m == 4
def trips : List ℕ := (List.range 4096).filter fun m => pcnt m == 3

def indepB (i T : ℕ) : Bool := (List.range 12).all fun x => !T.testBit x || (T &&& nbm i x == 0)

/-- the twin pairs of pattern `i` -/
def tpL (i : ℕ) : List (ℕ × ℕ) :=
  (List.range 12).flatMap fun u =>
    ((List.range 12).filter fun v => decide (u < v) && nbm i u == nbm i v).map fun v => (u, v)

def tpk (i k : ℕ) : ℕ × ℕ := (tpL i).getD k (0, 0)

def closedB (i mask T : ℕ) : Bool :=
  (List.range (tpL i).length).all fun k =>
    !mask.testBit k || (T.testBit (tpk i k).1 == T.testBit (tpk i k).2)

def typesV (i mask : ℕ) : List ℕ := quads.filter fun T => indepB i T && closedB i mask T

def stepF (i : ℕ) (fam : List ℕ) : List ℕ :=
  fam.filter fun T => (List.range 12).all fun x =>
    T.testBit x || T &&& nbm i x != 0 || fam.contains (4095 ^^^ (T ||| nbm i x))

def liveF (i : ℕ) : ℕ → List ℕ → List ℕ
  | 0, f => f
  | n + 1, f => if (stepF i f).length = f.length then f else liveF i n (stepF i f)

def hexOK (i : ℕ) (h : List ℕ) (fam : List ℕ) : Bool :=
  h.length == 6 && h.all (fun x => decide (x < 12)) &&
    (List.range 6).all (fun k => RA i (h.getD k 0) (h.getD ((k + 1) % 6) 0)) &&
    fam.all fun T =>
      T &&& maskL [h.getD 0 0, h.getD 2 0, h.getD 4 0] != maskL [h.getD 0 0, h.getD 2 0, h.getD 4 0] &&
      T &&& maskL [h.getD 1 0, h.getD 3 0, h.getD 5 0] != maskL [h.getD 1 0, h.getD 3 0, h.getD 5 0]

/-- `G′` of a split pair -/
def Gm (i : ℕ) (p : ℕ × ℕ) : ℕ := 4095 ^^^ (nbm i p.1 ||| 2 ^ p.1 ||| 2 ^ p.2)

/-- the candidate modes of a split pair -/
def candM (i : ℕ) (p : ℕ × ℕ) : List ℕ :=
  trips.filter fun X => X &&& Gm i p == X && indepB i X && indepB i (Gm i p ^^^ X)

def okP (i : ℕ) (p : ℕ × ℕ) (X T : ℕ) : Bool :=
  T.testBit p.1 == T.testBit p.2 || T == 2 ^ p.1 ||| X || T == 2 ^ p.2 ||| (Gm i p ^^^ X)

def asgsOf (i : ℕ) : List (ℕ × ℕ) → List (List ℕ)
  | [] => [[]]
  | p :: ps => (candM i p).flatMap fun X => (asgsOf i ps).map (X :: ·)

def restrictF (i : ℕ) (sps : List (ℕ × ℕ)) (asg : List ℕ) (fam : List ℕ) : List ℕ :=
  fam.filter fun T => (sps.zip asg).all fun pX => okP i pX.1 pX.2 T

/-- the split pairs of a variant -/
def spL (i mask : ℕ) : List (ℕ × ℕ) :=
  ((List.range (tpL i).length).filter fun k => !mask.testBit k).map (tpk i)

/-- (U1) an obstruction -/
def obstB (i : ℕ) : Bool :=
  (List.range 12).any fun x => (List.range 12).any fun x' =>
    x != x' && !RA i x x' && (nbm i x &&& nbm i x' == 0) &&
      !indepB i (4095 ^^^ (nbm i x ||| nbm i x'))

def c5var (i mask : ℕ) (hexes : List (List ℕ)) : Bool :=
  obstB i || (asgsOf i (spL i mask)).all fun asg =>
    hexes.any fun h => hexOK i h (liveF i 64 (restrictF i (spL i mask) asg (typesV i mask)))

/-! ### Soundness -/

section Sound
variable {V : Type} [Fintype V] {H : SimpleGraph V} (D : F4Data H)

def fv (n : ℕ) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by norm_num)⟩

theorem fv_val {n : ℕ} (h : n < 12) : ((fv n : Fin 12) : ℕ) = n := Nat.mod_eq_of_lt h

/-- the actual merged pairs -/
noncomputable def mmask : ℕ :=
  maskL ((List.range (tpL D.i).length).filter fun k =>
    decide (D.vtx (fv (tpk D.i k).1) = D.vtx (fv (tpk D.i k).2)))

theorem maskL_lt {S : List ℕ} {n : ℕ} (h : ∀ u ∈ S, u < n) : maskL S < 2 ^ n := by
  induction S with
  | nil => simp [maskL]
  | cons u S ih =>
    simp only [maskL]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) (h u (by simp)))
      (ih fun v hv => h v (by simp [hv]))

theorem mmask_lt : mmask D < 2 ^ (tpL D.i).length :=
  maskL_lt fun u hu => by simp at hu; exact hu.1

theorem tpL_mem {i : ℕ} {p : ℕ × ℕ} (h : p ∈ tpL i) :
    p.1 < 12 ∧ p.2 < 12 ∧ p.1 < p.2 ∧ nbm i p.1 = nbm i p.2 := by
  simp only [tpL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨u, hu, v, ⟨hv, huv, he⟩, rfl⟩ := h
  exact ⟨hu, hv, huv, he⟩

theorem tpk_mem {i k : ℕ} (hk : k < (tpL i).length) : tpk i k ∈ tpL i := by
  unfold tpk
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem pcnt_enc (S : Finset (Fin 12)) : pcnt (enc S) = S.card := by
  unfold pcnt
  rw [len_filter_range_card]
  congr 1
  ext x; simp [enc_bit]

theorem enc_mem_quads {S : Finset (Fin 12)} (h : S.card = 4) : enc S ∈ quads := by
  simp only [quads, List.mem_filter, List.mem_range, enc_lt, true_and, pcnt_enc, h]; rfl

theorem enc_mem_trips {S : Finset (Fin 12)} (h : S.card = 3) : enc S ∈ trips := by
  simp only [trips, List.mem_filter, List.mem_range, enc_lt, true_and, pcnt_enc, h]; rfl

theorem indepB_enc (htf : TriFree H) {S : Finset (Fin 12)}
    (h : ∀ x ∈ S, ∀ x' ∈ S, ¬ (Rg D.i).Adj x x') : indepB D.i (enc S) = true := by
  simp only [indepB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq]
  intro x hx
  by_cases hb : (enc S).testBit x = true
  · right
    by_contra hne
    have : ∃ q, (enc S &&& nbm D.i x).testBit q = true := by
      by_contra hq
      push_neg at hq
      exact hne (Nat.eq_of_testBit_eq fun q => by simpa using hq q)
    obtain ⟨q, hq⟩ := this
    rw [Nat.testBit_land, Bool.and_eq_true] at hq
    have hq12 : q < 12 := by
      by_contra h'; rw [bit_hi (enc_lt S) (by omega)] at hq; exact Bool.false_ne_true hq.1
    have h1 := enc_bit S ⟨q, hq12⟩
    have h2 := enc_bit S ⟨x, hx⟩
    simp only at h1 h2
    rw [hq.1] at h1; rw [hb] at h2
    refine h ⟨x, hx⟩ (by simpa using h2) ⟨q, hq12⟩ (by simpa using h1) ?_
    rw [Rg_adj D.hi]; exact hq.2
  · left; simpa using hb

theorem indepB_sub (htf : TriFree H) {S : Finset (Fin 12)} {y : V} (h : S ⊆ D.T y) :
    indepB D.i (enc S) = true :=
  indepB_enc D htf fun x hx x' hx' => D.T_indep htf (h hx) (h hx')

theorem enc_T_vtx (x : Fin 12) : enc (D.T (D.vtx x)) = nbm D.i x := by
  rw [nbm_eq D.hi]; congr 1; ext y; simp [D.mem_T_vtx]

/-- (T): every occurring type is a type of the variant -/
theorem T_mem_types (htf : TriFree H) (y : V) : enc (D.T y) ∈ typesV D.i (mmask D) := by
  simp only [typesV, List.mem_filter, enc_mem_quads (D.card_T y), true_and, Bool.and_eq_true]
  refine ⟨indepB_enc D htf fun x hx x' hx' => D.T_indep htf hx hx', ?_⟩
  simp only [closedB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq]
  intro k hk
  by_cases hb : (mmask D).testBit k = true
  · right
    rw [mmask, testBit_maskL] at hb
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hb
    obtain ⟨-, he⟩ := hb
    obtain ⟨h1, h2, -, -⟩ := tpL_mem (tpk_mem hk)
    have e1 := enc_bit (D.T y) (fv (tpk D.i k).1)
    have e2 := enc_bit (D.T y) (fv (tpk D.i k).2)
    rw [fv_val h1] at e1; rw [fv_val h2] at e2
    simp only [e1, e2, D.mem_T, he]
  · left; simpa using hb

theorem enc_compl_union (S S' : Finset (Fin 12)) :
    enc (S ∪ S')ᶜ = 4095 ^^^ (enc S ||| enc S') := by
  symm
  apply eq_enc
  · exact Nat.xor_lt_two_pow (n := 12) (by norm_num)
      (Nat.or_lt_two_pow (enc_lt S) (enc_lt S'))
  · intro x
    rw [Nat.testBit_xor, Nat.testBit_lor, enc_bit, enc_bit]
    have : (4095 : ℕ).testBit x = true := by
      have := x.2; interval_cases (x : ℕ) <;> decide
    rw [this]
    simp

/-- the closure rule (U2) is sound -/
theorem stepF_sound (hm : IsMTF H) {fam : List ℕ} (hf : ∀ y, enc (D.T y) ∈ fam) (y : V) :
    enc (D.T y) ∈ stepF D.i fam := by
  simp only [stepF, List.mem_filter, hf y, true_and, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem, List.elem_eq_mem,
    decide_eq_true_eq]
  intro x hx
  by_cases h1 : (enc (D.T y)).testBit x = true
  · exact Or.inl (Or.inl h1)
  by_cases h2 : enc (D.T y) &&& nbm D.i x = 0
  · right
    have hxT : (⟨x, hx⟩ : Fin 12) ∉ D.T y := by
      have := enc_bit (D.T y) ⟨x, hx⟩; simp only at this; rw [this] at h1; simpa using h1
    have hd : Disjoint (D.T y) (D.T (D.vtx ⟨x, hx⟩)) := by
      refine disjoint_left.mpr fun q hq hq' => ?_
      apply bit_land_ne (q := q) _ _ h2
      · rw [enc_bit]; simpa using hq
      · rw [← enc_T_vtx D ⟨x, hx⟩, enc_bit]; simpa using hq'
    have hne : y ≠ D.vtx ⟨x, hx⟩ := by
      rintro rfl
      have := D.card_T (D.vtx ⟨x, hx⟩)
      rw [disjoint_self.mp hd] at this; simp at this
    have hna : ¬ H.Adj y (D.vtx ⟨x, hx⟩) := fun h => hxT (D.mem_T.mpr h)
    obtain ⟨w, -, -, hw⟩ := D.common hm hne hna hd
    have := hf w
    rwa [hw, enc_compl_union, enc_T_vtx] at this
  · exact Or.inl (Or.inr h2)

theorem liveF_sound (hm : IsMTF H) :
    ∀ n {fam : List ℕ}, (∀ y, enc (D.T y) ∈ fam) → ∀ y, enc (D.T y) ∈ liveF D.i n fam
  | 0, fam, hf => hf
  | n + 1, fam, hf => by
    simp only [liveF]
    split_ifs
    · exact hf
    · exact liveF_sound hm n (stepF_sound D hm hf)

theorem maskL_sub_bits {T : ℕ} {l : List ℕ} (h : ∀ q ∈ l, T.testBit q = true) :
    T &&& maskL l = maskL l := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Nat.testBit_land, testBit_maskL]
  by_cases hq : q ∈ l
  · simp [hq, h q hq]
  · simp [hq]

/-- (U3) -/
theorem hexOK_sound (hn : NormalForm H) (hno : ¬ ∃ h, IsHexFrame H h) {h : List ℕ}
    {fam : List ℕ} (hf : ∀ y, enc (D.T y) ∈ fam) (hok : hexOK D.i h fam = true) : False := by
  simp only [hexOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨hl, hlt⟩, hw⟩, hT⟩ := hok
  have hlt' : ∀ k, h.getD k 0 < 12 := fun k => by
    by_cases hk : k < h.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hlt _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (by omega)]; norm_num
  let g : Fin 6 → V := fun k => D.vtx (fv (h.getD k 0))
  have bitT : ∀ y k, H.Adj y (g k) → (enc (D.T y)).testBit (h.getD k 0) = true := by
    intro y k hy
    have := enc_bit (D.T y) (fv (h.getD k 0))
    rw [fv_val (hlt' k)] at this
    rw [this, decide_eq_true_eq, D.mem_T]; exact hy
  apply hno
  refine ⟨g, isHexFrame_of_walk hn g (fun k => ?_) (fun y ⟨h0, h2, h4⟩ => ?_)
    (fun y ⟨h1, h3, h5⟩ => ?_)⟩
  · simp only [g]
    rw [D.adj, Rg_adj D.hi, fv_val (hlt' _), fv_val (hlt' _)]
    have := hw k k.2
    convert this using 3
    simp [Fin.val_add]
  · exact (hT _ (hf y)).1 (maskL_sub_bits fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact bitT y 0 h0
      · exact bitT y 2 h2
      · exact bitT y 4 h4)
  · exact (hT _ (hf y)).2 (maskL_sub_bits fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact bitT y 1 h1
      · exact bitT y 3 h3
      · exact bitT y 5 h5)

/-- (U1) -/
theorem obstB_sound (hm : IsMTF H) (h : obstB D.i = true) : False := by
  simp only [obstB, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨x, hx, x', hx', ⟨⟨hne, hna⟩, hd⟩, hni⟩ := h
  have hd' : Disjoint (D.T (D.vtx ⟨x, hx⟩)) (D.T (D.vtx ⟨x', hx'⟩)) := by
    refine disjoint_left.mpr fun q hq hq' => ?_
    apply bit_land_ne (q := q) _ _ hd
    · rw [← enc_T_vtx D ⟨x, hx⟩, enc_bit]; simpa using hq
    · rw [← enc_T_vtx D ⟨x', hx'⟩, enc_bit]; simpa using hq'
  have hne' : D.vtx ⟨x, hx⟩ ≠ D.vtx ⟨x', hx'⟩ := by
    intro e
    rw [e] at hd'
    have := D.card_T (D.vtx ⟨x', hx'⟩)
    rw [disjoint_self.mp hd'] at this; simp at this
  have hna' : ¬ H.Adj (D.vtx ⟨x, hx⟩) (D.vtx ⟨x', hx'⟩) := by
    rw [D.adj, Rg_adj D.hi]; simpa using hna
  obtain ⟨w, -, -, hw⟩ := D.common hm hne' hna' hd'
  have := indepB_sub D hm.1 (S := D.T w) (y := w) subset_rfl
  rw [hw, enc_compl_union, enc_T_vtx, enc_T_vtx] at this
  simp only at this
  rw [hni] at this
  exact Bool.false_ne_true this

theorem bit4095 {x : ℕ} (hx : x < 12) : (4095 : ℕ).testBit x = true := by
  interval_cases x <;> decide

theorem enc_insert (a : Fin 12) (S : Finset (Fin 12)) : enc (insert a S) = 2 ^ (a : ℕ) ||| enc S := by
  symm
  apply eq_enc (Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) a.2) (enc_lt S))
  intro x
  rw [Nat.testBit_lor, Nat.testBit_two_pow, enc_bit]
  simp [Fin.ext_iff, eq_comm]

theorem enc_pair (a b : Fin 12) : enc {a, b} = 2 ^ (a : ℕ) ||| 2 ^ (b : ℕ) := by
  rw [enc_insert]
  congr 1
  symm
  apply eq_enc (Nat.pow_lt_pow_right (by norm_num) b.2)
  intro x
  rw [Nat.testBit_two_pow]
  simp [Fin.ext_iff, eq_comm]

theorem enc_inter (S S' : Finset (Fin 12)) : enc (S ∩ S') = enc S &&& enc S' := by
  symm
  apply eq_enc (lt_of_le_of_lt Nat.and_le_left (enc_lt S))
  intro x
  rw [Nat.testBit_land, enc_bit, enc_bit]
  simp

theorem enc_sdiff (S S' : Finset (Fin 12)) (h : S' ⊆ S) : enc (S \ S') = enc S ^^^ enc S' := by
  symm
  apply eq_enc (Nat.xor_lt_two_pow (n := 12) (enc_lt S) (enc_lt S'))
  intro x
  rw [Nat.testBit_xor, enc_bit, enc_bit]
  by_cases h1 : x ∈ S'
  · simp [h1, h h1]
  · simp [h1]

section ModeSound
variable (hn : NormalForm H) (hno : ¬ ∃ h, IsHexFrame H h)
include hn hno

theorem spL_split {p : ℕ × ℕ} (hp : p ∈ spL D.i (mmask D)) :
    p.1 < 12 ∧ p.2 < 12 ∧ SplitPair D (fv p.1) (fv p.2) := by
  simp only [spL, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hp
  obtain ⟨k, ⟨hk, hb⟩, rfl⟩ := hp
  obtain ⟨h1, h2, -, he⟩ := tpL_mem (tpk_mem hk)
  refine ⟨h1, h2, ⟨fun e => ?_, fun z => ?_⟩⟩
  · rw [mmask, testBit_maskL] at hb
    simp only [List.mem_filter, List.mem_range, hk, true_and, decide_eq_false_iff_not] at hb
    exact hb (decide_eq_true e)
  · rw [Rg_adj D.hi, Rg_adj D.hi, fv_val h1, fv_val h2]
    unfold RA; rw [he]

theorem enc_Gp {p : ℕ × ℕ} (h1 : p.1 < 12) (h2 : p.2 < 12) :
    enc (Gp D (fv p.1) (fv p.2)) = Gm D.i p := by
  rw [Gp, enc_compl_union, nbF, enc_T_vtx, enc_pair, fv_val h1, fv_val h2, Gm, Nat.lor_assoc]

theorem mode_cand {p : ℕ × ℕ} (hp : p ∈ spL D.i (mmask D)) :
    ∃ X ∈ candM D.i p, ∀ y, okP D.i p X (enc (D.T y)) = true := by
  obtain ⟨h1, h2, sp⟩ := spL_split D hn hno hp
  obtain ⟨X, hXG, cX, ⟨a, ha⟩, ⟨b, hb⟩, hmode⟩ := sp.mode hn hno
  have eG := enc_Gp D hn hno h1 h2
  refine ⟨enc X, ?_, fun y => ?_⟩
  · simp only [candM, List.mem_filter, enc_mem_trips cX, true_and, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, indepB_sub D hn.2.1.1 (y := a) (by rw [ha]; exact subset_insert _ _)⟩, ?_⟩
    · rw [← eG, ← enc_inter, inter_eq_left.mpr hXG]
    · rw [← eG, ← enc_sdiff _ _ hXG]
      exact indepB_sub D hn.2.1.1 (y := b) (by rw [hb]; exact subset_insert _ _)
  · simp only [okP, Bool.or_eq_true, beq_iff_eq]
    have b1 := enc_bit (D.T y) (fv p.1)
    have b2 := enc_bit (D.T y) (fv p.2)
    rw [fv_val h1] at b1; rw [fv_val h2] at b2
    rw [b1, b2]
    by_cases hu : fv p.1 ∈ D.T y <;> by_cases hu' : fv p.2 ∈ D.T y
    · left; left; simp [hu, hu']
    · left; right
      rw [(hmode y).1 hu hu', enc_insert, fv_val h1]
    · right
      rw [(hmode y).2 hu' hu, enc_insert, fv_val h2, enc_sdiff _ _ hXG, eG]
    · left; left; simp [hu, hu']

end ModeSound

theorem asgs_sound {i : ℕ} :
    ∀ sps : List (ℕ × ℕ), (∀ p ∈ sps, ∃ X ∈ candM i p, ∀ y, okP i p X (enc (D.T y)) = true) →
      ∃ asg ∈ asgsOf i sps, ∀ y,
        (sps.zip asg).all (fun pX => okP i pX.1 pX.2 (enc (D.T y))) = true
  | [], _ => ⟨[], by simp [asgsOf], fun y => by simp⟩
  | p :: ps, h => by
    obtain ⟨X, hX, hy⟩ := h p (by simp)
    obtain ⟨asg, ha, hy'⟩ := asgs_sound ps fun q hq => h q (by simp [hq])
    refine ⟨X :: asg, ?_, fun y => ?_⟩
    · simp only [asgsOf, List.mem_flatMap, List.mem_map]
      exact ⟨X, hX, asg, ha, rfl⟩
    · simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      exact ⟨hy y, hy' y⟩

/-- **Soundness of `c5var`**: a variant passing the check has no host in normal form without a
hexagon frame. -/
theorem c5var_sound (hn : NormalForm H) (hno : ¬ ∃ h, IsHexFrame H h) {hexes : List (List ℕ)}
    (h : c5var D.i (mmask D) hexes = true) : False := by
  simp only [c5var, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at h
  rcases h with h | h
  · exact obstB_sound D hn.2.1 h
  obtain ⟨asg, ha, hy⟩ := asgs_sound D _ fun p hp => mode_cand D hn hno hp
  obtain ⟨hx, -, hok⟩ := h asg ha
  refine hexOK_sound D hn hno (fun y => liveF_sound D hn.2.1 64 (fun y => ?_) y) hok
  simp only [restrictF, List.mem_filter, T_mem_types D hn.2.1.1 y, true_and]
  exact hy y

end Sound

end ZoomN3
