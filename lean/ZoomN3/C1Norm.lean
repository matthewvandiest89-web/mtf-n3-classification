/-
Computation C1 (Fact 8.1), part 2: every 4-regular triangle-free graph on 12 vertices has a
labelling in the normal form searched by `c1dfs` (`C1Ref`).  The labelling is a maximiser of a
potential `Phi` over all permutations of `Fin 12`; at a maximiser no transposition increases `Phi`,
and this forces the normal form.
-/
import ZoomN3.C1Search
import ZoomN3.Defs

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 20000

namespace ZoomN3

/-! ### Transpositions and the potential (Boolean level) -/

def swN (i j p : ℕ) : ℕ := if p = i then j else if p = j then i else p

def bsw (b : ℕ → ℕ → Bool) (i j : ℕ) : ℕ → ℕ → Bool := fun p q => b (swN i j p) (swN i j q)

def Ps0 (b : ℕ → ℕ → Bool) : ℕ := bv (b 0 1) 1 + bv (b 0 2) 1 + bv (b 0 3) 1 + bv (b 0 4) 1

def Ps1 (b : ℕ → ℕ → Bool) : ℕ := bv (b 1 5) 1 + bv (b 1 6) 1 + bv (b 1 7) 1

def PW (b : ℕ → ℕ → Bool) : ℕ := ((keyWb b 8 * 16 + keyWb b 9) * 16 + keyWb b 10) * 16 + keyWb b 11
def PA (b : ℕ → ℕ → Bool) : ℕ := (mWb b 2 * 16 + mWb b 3) * 16 + mWb b 4
def PB (b : ℕ → ℕ → Bool) : ℕ := (mWb b 5 * 16 + mWb b 6) * 16 + mWb b 7

def Psym (b : ℕ → ℕ → Bool) : ℕ := PW b * 16777216 + PA b * 4096 + PB b

def Phi (b : ℕ → ℕ → Bool) : ℕ := (Ps0 b * 1024 + Ps1 b) * 1125899906842624 + Psym b

@[simp] theorem bv_true (k : ℕ) : bv true k = k := rfl
@[simp] theorem bv_false (k : ℕ) : bv false k = 0 := rfl

theorem bv_le (x : Bool) (k : ℕ) : bv x k ≤ k := by cases x <;> simp

theorem mWb_le (b : ℕ → ℕ → Bool) (x : ℕ) : mWb b x ≤ 15 := by
  unfold mWb
  have := bv_le (b x 8) 1; have := bv_le (b x 9) 2; have := bv_le (b x 10) 4
  have := bv_le (b x 11) 8
  omega

theorem keyWb_le (b : ℕ → ℕ → Bool) (x : ℕ) : keyWb b x ≤ 15 := by
  unfold keyWb
  have := bv_le (b x 2) 1; have := bv_le (b x 3) 1; have := bv_le (b x 4) 1
  have := bv_le (b x 5) 1; have := bv_le (b x 6) 1; have := bv_le (b x 7) 1
  omega

theorem Ps1_le (b : ℕ → ℕ → Bool) : Ps1 b ≤ 3 := by
  unfold Ps1
  have := bv_le (b 1 5) 1; have := bv_le (b 1 6) 1; have := bv_le (b 1 7) 1
  omega

theorem PAB_lt (b : ℕ → ℕ → Bool) : PA b * 4096 + PB b < 16777216 := by
  unfold PA PB
  have := mWb_le b 2; have := mWb_le b 3; have := mWb_le b 4
  have := mWb_le b 5; have := mWb_le b 6; have := mWb_le b 7
  omega

theorem psym_ltW {b b' : ℕ → ℕ → Bool} (h : PW b < PW b') : Psym b < Psym b' := by
  unfold Psym
  have := PAB_lt b; have := PAB_lt b'
  omega

theorem PW_le (b : ℕ → ℕ → Bool) : PW b ≤ 65535 := by
  unfold PW
  have := keyWb_le b 8; have := keyWb_le b 9; have := keyWb_le b 10; have := keyWb_le b 11
  omega

theorem Psym_lt (b : ℕ → ℕ → Bool) : Psym b < 1125899906842624 := by
  unfold Psym
  have := PW_le b; have := PAB_lt b
  have : PW b * 16777216 ≤ 65535 * 16777216 := Nat.mul_le_mul_right _ (PW_le b)
  omega

theorem phi_lt0 {b b' : ℕ → ℕ → Bool} (h : Ps0 b < Ps0 b') : Phi b < Phi b' := by
  unfold Phi
  have := Ps1_le b; have := Psym_lt b
  have : (Ps0 b * 1024 + Ps1 b) + 1 ≤ Ps0 b' * 1024 + Ps1 b' := by omega
  nlinarith

theorem phi_lt1 {b b' : ℕ → ℕ → Bool} (h0 : Ps0 b = Ps0 b') (h : Ps1 b < Ps1 b') :
    Phi b < Phi b' := by
  unfold Phi
  have := Psym_lt b
  rw [h0]
  nlinarith

theorem phi_lt2 {b b' : ℕ → ℕ → Bool} (h0 : Ps0 b = Ps0 b') (h1 : Ps1 b = Ps1 b')
    (h : Psym b < Psym b') : Phi b < Phi b' := by
  unfold Phi; rw [h0, h1]; omega

theorem mWb_bsw {b : ℕ → ℕ → Bool} {i j : ℕ} (hi : i < 8) (hj : j < 8) (x : ℕ) :
    mWb (bsw b i j) x = mWb b (swN i j x) := by
  simp only [mWb, bsw]
  have e : ∀ q, 8 ≤ q → swN i j q = q := fun q hq => by simp only [swN]; split_ifs <;> omega
  rw [e 8 (by omega), e 9 (by omega), e 10 (by omega), e 11 (by omega)]

theorem keyWb_bsw {b : ℕ → ℕ → Bool} {i j : ℕ} (hi : 8 ≤ i) (hj : 8 ≤ j) (x : ℕ) :
    keyWb (bsw b i j) x = keyWb b (swN i j x) := by
  simp only [keyWb, bsw]
  have e : ∀ q, q < 8 → swN i j q = q := fun q hq => by simp only [swN]; split_ifs <;> omega
  rw [e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega),
    e 7 (by omega)]

/-! ### The normal form at a maximiser -/

/-- the hypotheses on a labelled 4-regular triangle-free graph -/
structure BRef (b : ℕ → ℕ → Bool) : Prop where
  symm : ∀ p q, b p q = b q p
  irr : ∀ p, b p p = false
  deg : ∀ p, p < 12 → deg12 b p = 4
  tf : ∀ p q r, p < 12 → q < 12 → r < 12 → b p q = true → b q r = true → b p r = true → False

section Norm

variable {b : ℕ → ℕ → Bool} (hb : BRef b)
  (hmax : ∀ i j, i < 12 → j < 12 → Phi (bsw b i j) ≤ Phi b)
include hb hmax

theorem norm_A : ∀ x, 1 ≤ x → x ≤ 4 → b 0 x = true := by
  by_contra hc
  push_neg at hc
  obtain ⟨x, hx1, hx4, hx⟩ := hc
  simp only [ne_eq, Bool.not_eq_true] at hx
  have hy : ∃ y, 5 ≤ y ∧ y < 12 ∧ b 0 y = true := by
    by_contra hy
    push_neg at hy
    have := len_filter_lt (List.range 12) (b 0) (fun q => decide (1 ≤ q ∧ q ≤ 4))
      (fun q hq h => by
        have hq := List.mem_range.mp hq
        simp only [decide_eq_true_eq]
        by_contra hn
        by_cases h0 : q = 0
        · subst h0; rw [hb.irr] at h; cases h
        · exact absurd h (hy q (by omega) hq))
      x (List.mem_range.mpr (by omega)) (by simp; omega) hx
    have h4 : ((List.range 12).filter fun q => decide (1 ≤ q ∧ q ≤ 4)).length = 4 := by decide
    have hd : ((List.range 12).filter (b 0)).length = 4 := hb.deg 0 (by omega)
    omega
  obtain ⟨y, hy5, hy12, hy⟩ := hy
  have := hmax x y (by omega) hy12
  have : Phi b < Phi (bsw b x y) := phi_lt0 (by
    interval_cases x <;> interval_cases y <;> simp [Ps0, bsw, swN, hx, hy] <;> omega)
  omega

theorem norm_A' : ∀ y, y < 12 → (y = 0 ∨ 5 ≤ y) → b 0 y = false := by
  intro y hy hy'
  rcases hy' with rfl | hy'
  · exact hb.irr 0
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have := len_filter_lt (List.range 12) (fun q => decide (1 ≤ q ∧ q ≤ 4)) (b 0)
    (fun q hq h => norm_A hb hmax q (by simp at h; omega) (by simp at h; omega))
    y (List.mem_range.mpr hy) hc (by simp; omega)
  have h4 : ((List.range 12).filter fun q => decide (1 ≤ q ∧ q ≤ 4)).length = 4 := by decide
  have hd : ((List.range 12).filter (b 0)).length = 4 := hb.deg 0 (by omega)
  omega

theorem norm_B0 : ∀ q, q < 5 → b 1 q = decide (q = 0) := by
  intro q hq
  have h10 : b 1 0 = true := by rw [hb.symm]; exact norm_A hb hmax 1 le_rfl (by omega)
  by_cases h0 : q = 0
  · subst h0; simpa using h10
  by_cases h1 : q = 1
  · subst h1; simpa using hb.irr 1
  rw [decide_eq_false h0]
  by_contra hc
  rw [Bool.not_eq_false] at hc
  exact hb.tf 1 0 q (by omega) (by omega) (by omega) h10 (norm_A hb hmax q (by omega) (by omega)) hc

theorem norm_B : ∀ x, 5 ≤ x → x ≤ 7 → b 1 x = true := by
  by_contra hc
  push_neg at hc
  obtain ⟨x, hx5, hx7, hx⟩ := hc
  simp only [ne_eq, Bool.not_eq_true] at hx
  have hy : ∃ y, 8 ≤ y ∧ y < 12 ∧ b 1 y = true := by
    by_contra hy
    push_neg at hy
    have := len_filter_lt (List.range 12) (b 1) (fun q => decide (q = 0 ∨ (5 ≤ q ∧ q ≤ 7)))
      (fun q hq h => by
        have hq := List.mem_range.mp hq
        simp only [decide_eq_true_eq]
        by_contra hn
        by_cases h5 : q < 5
        · rw [norm_B0 hb hmax q h5] at h; simp at h; omega
        · exact absurd h (hy q (by omega) hq))
      x (List.mem_range.mpr (by omega)) (by simp; omega) hx
    have h4 : ((List.range 12).filter fun q => decide (q = 0 ∨ (5 ≤ q ∧ q ≤ 7))).length = 4 := by
      decide
    have hd : ((List.range 12).filter (b 1)).length = 4 := hb.deg 1 (by omega)
    omega
  obtain ⟨y, hy8, hy12, hy⟩ := hy
  have := hmax x y (by omega) hy12
  have : Phi b < Phi (bsw b x y) := phi_lt1 (by
    interval_cases x <;> interval_cases y <;> simp [Ps0, bsw, swN]) (by
    interval_cases x <;> interval_cases y <;> simp [Ps1, bsw, swN, hx, hy] <;> omega)
  omega

theorem norm_B' : ∀ y, y < 12 → 8 ≤ y → b 1 y = false := by
  intro y hy hy'
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have := len_filter_lt (List.range 12) (fun q => decide (q = 0 ∨ (5 ≤ q ∧ q ≤ 7))) (b 1)
    (fun q hq h => by
      simp only [decide_eq_true_eq] at h
      rcases h with rfl | h
      · rw [norm_B0 hb hmax 0 (by omega)]; rfl
      · exact norm_B hb hmax q h.1 h.2)
    y (List.mem_range.mpr hy) hc (by simp; omega)
  have h4 : ((List.range 12).filter fun q => decide (q = 0 ∨ (5 ≤ q ∧ q ≤ 7))).length = 4 := by
    decide
  have hd : ((List.range 12).filter (b 1)).length = 4 := hb.deg 1 (by omega)
  omega

/-- a transposition inside one of the blocks `{2,3,4}`, `{5,6,7}` does not change `Ps0`, `Ps1` -/
theorem norm_swapA {i j : ℕ} (hij : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 5 ∧ j = 6) ∨
    (i = 6 ∧ j = 7)) (h : mWb b i < mWb b j) : False := by
  have := hmax i j (by omega) (by omega)
  have : Phi b < Phi (bsw b i j) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine phi_lt2 (by simp only [Ps0, bsw, swN, Nat.reduceEqDiff, ↓reduceIte] <;> omega)
      (by simp only [Ps1, bsw, swN, Nat.reduceEqDiff, ↓reduceIte] <;> omega) ?_ <;>
    simp (disch := omega) only [Psym, PW, PA, PB, mWb_bsw] <;>
    simp only [keyWb, bsw, swN, Nat.reduceEqDiff, ↓reduceIte] <;> omega
  omega

theorem norm_swapW {i : ℕ} (hi : i = 8 ∨ i = 9 ∨ i = 10) (h : keyWb b i < keyWb b (i + 1)) :
    False := by
  have := hmax i (i + 1) (by omega) (by omega)
  have : Phi b < Phi (bsw b i (i + 1)) := by
    rcases hi with rfl | rfl | rfl <;>
    refine phi_lt2 (by simp only [Ps0, bsw, swN, Nat.reduceEqDiff, ↓reduceIte] <;> omega)
      (by simp only [Ps1, bsw, swN, Nat.reduceEqDiff, ↓reduceIte] <;> omega) (psym_ltW ?_) <;>
    simp (disch := omega) only [PW, keyWb_bsw] <;>
    simp only [swN, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceAdd] at h ⊢ <;> omega
  omega

theorem norm_ref : C1Ref b := by
  refine ⟨hb.symm, hb.irr, hb.deg, hb.tf, fun q hq => ?_, fun q hq => ?_, fun v => ?_⟩
  · interval_cases q
    all_goals first
      | (rw [norm_A hb hmax _ (by omega) (by omega)]; decide)
      | (rw [norm_A' hb hmax _ (by omega) (by omega)]; decide)
  · interval_cases q
    all_goals first
      | (rw [norm_B0 hb hmax _ (by omega)]; decide)
      | (rw [norm_B hb hmax _ (by omega) (by omega)]; decide)
      | (rw [norm_B' hb hmax _ (by omega) (by omega)]; decide)
  · unfold symOKb
    split_ifs
    · exact decide_eq_true (not_lt.mp fun h => norm_swapA hb hmax (by omega) h)
    · exact decide_eq_true (not_lt.mp fun h => norm_swapA hb hmax (by omega) h)
    · exact decide_eq_true (not_lt.mp fun h => norm_swapA hb hmax (by omega) h)
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨not_lt.mp fun h => norm_swapA hb hmax (by omega) h,
        not_lt.mp fun h => norm_swapW hb hmax (i := 8) (by omega) h⟩,
        not_lt.mp fun h => norm_swapW hb hmax (i := 9) (by omega) h⟩,
        not_lt.mp fun h => norm_swapW hb hmax (i := 10) (by omega) h⟩
    · rfl

end Norm

/-! ### Graph level -/

section Graph

variable (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]

/-- the Boolean adjacency of `G` relabelled by `σ` -/
def gOf (σ : Equiv.Perm (Fin 12)) (p q : ℕ) : Bool :=
  if h : p < 12 ∧ q < 12 then decide (G.Adj (σ ⟨p, h.1⟩) (σ ⟨q, h.2⟩)) else false

variable {G}

theorem gOf_fin (σ : Equiv.Perm (Fin 12)) (a c : Fin 12) :
    gOf G σ a c = decide (G.Adj (σ a) (σ c)) := by
  simp [gOf, a.2, c.2]

theorem swN_lt {i j p : ℕ} (hi : i < 12) (hj : j < 12) : swN i j p < 12 ↔ p < 12 := by
  unfold swN; split_ifs <;> omega

theorem gOf_bsw (σ : Equiv.Perm (Fin 12)) (i j : Fin 12) :
    bsw (gOf G σ) i j = gOf G (σ * Equiv.swap i j) := by
  funext p q
  unfold bsw gOf
  have e : ∀ x (hx : x < 12), (Equiv.swap i j ⟨x, hx⟩ : Fin 12) =
      ⟨swN i j x, (swN_lt i.2 j.2).2 hx⟩ := by
    intro x hx
    rw [Equiv.swap_apply_def]
    ext
    simp only [swN, Fin.ext_iff]
    split_ifs <;> simp_all
  by_cases h : p < 12 ∧ q < 12
  · rw [dif_pos ⟨(swN_lt i.2 j.2).2 h.1, (swN_lt i.2 j.2).2 h.2⟩, dif_pos h]
    simp only [Equiv.Perm.mul_apply, e]
  · rw [dif_neg h, dif_neg]
    rwa [swN_lt i.2 j.2, swN_lt i.2 j.2]

theorem len_filter_range_card (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = (Finset.univ.filter (fun q : Fin n => f q = true)).card := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
  rw [← Finset.length_toList]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup _ _).2
  · intro a; simp
  · exact (List.nodup_finRange n).filter _
  · exact Finset.nodup_toList _

theorem gOf_bref (htf : TriFree G) (hdeg : ∀ x, G.degree x = 4) (σ : Equiv.Perm (Fin 12)) :
    BRef (gOf G σ) := by
  have lt : ∀ p q, gOf G σ p q = true → p < 12 ∧ q < 12 := fun p q h => by
    unfold gOf at h; split_ifs at h with hh; exact hh
  refine ⟨fun p q => ?_, fun p => ?_, fun p hp => ?_, fun p q r hp hq hr h1 h2 h3 => ?_⟩
  · unfold gOf
    by_cases h : p < 12 ∧ q < 12
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]; simp only [decide_eq_decide]; exact G.adj_comm _ _
    · rw [dif_neg h, dif_neg (by tauto)]
  · unfold gOf; split_ifs <;> simp
  · unfold deg12
    rw [len_filter_range_card]
    have : (Finset.univ.filter fun q : Fin 12 => gOf G σ p q = true) =
        Finset.univ.filter fun q : Fin 12 => G.Adj (σ ⟨p, hp⟩) (σ q) := by
      ext q; simp [gOf, hp, q.2]
    rw [this, ← hdeg (σ ⟨p, hp⟩), ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp σ (fun y => if G.Adj (σ ⟨p, hp⟩) y then 1 else 0)
  · have e := fun x y (hx : x < 12) (hy : y < 12) (h : gOf G σ x y = true) =>
      (by simpa [gOf, hx, hy] using h : G.Adj (σ ⟨x, hx⟩) (σ ⟨y, hy⟩))
    exact htf _ _ _ (e p q hp hq h1) (e q r hq hr h2) (e p r hp hr h3)

/-- every 4-regular triangle-free graph on `Fin 12` has a labelling in normal form -/
theorem exists_normal (htf : TriFree G) (hdeg : ∀ x, G.degree x = 4) :
    ∃ σ : Equiv.Perm (Fin 12), C1Ref (gOf G σ) := by
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun σ : Equiv.Perm (Fin 12) => Phi (gOf G σ)
  refine ⟨σ, norm_ref (gOf_bref htf hdeg σ) fun i j hi hj => ?_⟩
  have := gOf_bsw (G := G) σ ⟨i, hi⟩ ⟨j, hj⟩
  simp only at this
  rw [this]
  exact hσ _

/-- the relabelling is an isomorphism -/
def gOfIso (σ : Equiv.Perm (Fin 12)) : bgraph 12 (gOf G σ) ≃g G where
  toEquiv := σ
  map_rel_iff' := by
    intro a c
    simp only [bgraph_adj, symB, gOf_fin, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
      decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨fun e => by rw [Fin.ext e] at h; exact G.irrefl h, Or.inl h⟩
    · rintro ⟨-, h | h⟩
      · exact h
      · exact h.symm

end Graph

end ZoomN3
