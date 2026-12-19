/-
General lemmas: paper §2 (remarks in the definitions), Lemma 3.1 (blow-ups, twin quotient;
partly), Lemma 3.2 (counting), Lemma 3.3 (parity).  Lemma numbers 3.x are those of an earlier
draft: Lemmas 3.1, 3.2, 3.3 are paper Lemmas 2.1, 2.4, 2.5.
-/
import ZoomN3.Families

set_option linter.deprecated false

namespace ZoomN3

open Finset

universe u v

/-! ### Triangle-free / MTF -/

section MTF
variable {V : Type u}

theorem triFree_iff_cliqueFree (G : SimpleGraph V) : TriFree G ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact h a b c hab hbc hac
  · intro h a b c hab hbc hac
    exact h {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- The remark in paper §2: MTF (in the "common neighbour" form) is the same as being maximal
among triangle-free graphs on the same vertex set.  (No restriction to "at least 3 vertices" is
needed: the equivalence holds for every number of vertices.) -/
theorem isMTF_iff_maximal (G : SimpleGraph V) :
    IsMTF G ↔ TriFree G ∧ ∀ G' : SimpleGraph V, G ≤ G' → TriFree G' → G' ≤ G := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun G' hle h' a b hab => ?_⟩
    by_contra hna
    obtain ⟨c, hac, hbc⟩ := h2 a b hab.ne hna
    exact h' a c b (hle hac) (hle hbc.symm) hab
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a b hne hna => ?_⟩
    by_contra hno
    -- add the edge ab
    let G' : SimpleGraph V :=
      { Adj := fun x y => G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        symm := ⟨fun x y h => by
          rcases h with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
          · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
        loopless := ⟨fun x h => by
          rcases h with h | h | h
          · exact G.loopless.irrefl _ h
          · exact hne (h.1.symm.trans h.2)
          · exact hne (h.2.symm.trans h.1)⟩ }
    have hle : G ≤ G' := fun x y h => Or.inl h
    have new : ∀ z, G'.Adj a z → G'.Adj b z → False := by
      intro z hz hz'
      have ha : G.Adj a z ∨ z = b := by
        rcases hz with h | h | h
        · exact Or.inl h
        · exact Or.inr h.2
        · exact absurd h.1 hne
      have hb : G.Adj b z ∨ z = a := by
        rcases hz' with h | h | h
        · exact Or.inl h
        · exact absurd h.1 (Ne.symm hne)
        · exact Or.inr h.2
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hno ⟨z, ha, hb⟩
      · rw [hb] at ha; exact G.loopless.irrefl _ ha
      · rw [ha] at hb; exact G.loopless.irrefl _ hb
      · exact hne (hb.symm.trans ha)
    have htf : TriFree G' := by
      intro x y z hxy hyz hxz
      by_cases c1 : x = a ∧ y = b
      · obtain ⟨rfl, rfl⟩ := c1; exact new z hxz hyz
      by_cases c2 : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := c2; exact new z hyz hxz
      by_cases c3 : y = a ∧ z = b
      · obtain ⟨rfl, rfl⟩ := c3; exact new x (G'.adj_symm hxy) (G'.adj_symm hxz)
      by_cases c4 : y = b ∧ z = a
      · obtain ⟨rfl, rfl⟩ := c4; exact new x (G'.adj_symm hxz) (G'.adj_symm hxy)
      by_cases c5 : x = a ∧ z = b
      · obtain ⟨rfl, rfl⟩ := c5; exact new y hxy (G'.adj_symm hyz)
      by_cases c6 : x = b ∧ z = a
      · obtain ⟨rfl, rfl⟩ := c6; exact new y (G'.adj_symm hyz) hxy
      have g1 : G.Adj x y := by
        rcases hxy with h | h | h
        · exact h
        · exact absurd h c1
        · exact absurd h c2
      have g2 : G.Adj y z := by
        rcases hyz with h | h | h
        · exact h
        · exact absurd h c3
        · exact absurd h c4
      have g3 : G.Adj x z := by
        rcases hxz with h | h | h
        · exact h
        · exact absurd h c5
        · exact absurd h c6
      exact h1 x y z g1 g2 g3
    exact hna (h2 G' hle htf (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- An MTF graph on at least two vertices has no isolated vertex. -/
theorem IsMTF.exists_adj [Nontrivial V] {G : SimpleGraph V} (h : IsMTF G) (x : V) :
    ∃ y, G.Adj x y := by
  obtain ⟨y, hy⟩ := exists_ne x
  by_cases hxy : G.Adj x y
  · exact ⟨y, hxy⟩
  · obtain ⟨c, hc, -⟩ := h.2 x y hy.symm hxy
    exact ⟨c, hc⟩

end MTF

/-! ### Blow-ups and the twin quotient (Lemma 3.1) -/

section Blowup
variable {V : Type u}

theorem blowup_triFree {H : SimpleGraph V} (h : TriFree H) (m : V → ℕ) : TriFree (blowup H m) :=
  fun a b c hab hbc hac => h a.1 b.1 c.1 hab hbc hac

/-- Lemma 3.1, converse part: a blow-up (non-empty classes) of an MTF graph on at least two
vertices is MTF. -/
theorem blowup_isMTF [Nontrivial V] {H : SimpleGraph V} (h : IsMTF H) (m : V → ℕ)
    (hm : ∀ v, 0 < m v) : IsMTF (blowup H m) := by
  refine ⟨blowup_triFree h.1 m, fun a b _ hna => ?_⟩
  by_cases e : a.1 = b.1
  · obtain ⟨y, hy⟩ := h.exists_adj a.1
    exact ⟨⟨y, ⟨0, hm y⟩⟩, hy, (show H.Adj b.1 y from e ▸ hy)⟩
  · obtain ⟨c, hac, hbc⟩ := h.2 a.1 b.1 e hna
    exact ⟨⟨c, ⟨0, hm c⟩⟩, hac, hbc⟩

theorem twinQuotient_twinFree (G : SimpleGraph V) : TwinFree (twinQuotient G) := by
  intro x y
  induction x using Quotient.inductionOn with | _ x => ?_
  induction y using Quotient.inductionOn with | _ y => ?_
  intro h
  exact Quotient.sound (fun z => h (Quotient.mk _ z))

theorem twinQuotient_isMTF {G : SimpleGraph V} (h : IsMTF G) : IsMTF (twinQuotient G) := by
  constructor
  · intro a b c
    induction a using Quotient.inductionOn with | _ a => ?_
    induction b using Quotient.inductionOn with | _ b => ?_
    induction c using Quotient.inductionOn with | _ c => ?_
    exact h.1 a b c
  · intro a b
    induction a using Quotient.inductionOn with | _ a => ?_
    induction b using Quotient.inductionOn with | _ b => ?_
    intro hne hna
    have hne' : a ≠ b := fun e => hne (e ▸ rfl)
    obtain ⟨c, hac, hbc⟩ := h.2 a b hne' hna
    exact ⟨Quotient.mk _ c, hac, hbc⟩

/-- Lemma 3.1: every graph is a blow-up of its twin quotient. -/
theorem isBlowupOf_twinQuotient [Fintype V] (G : SimpleGraph V) : IsBlowupOf G (twinQuotient G) :=
  isBlowupOf_of_map G (twinQuotient G) (Quotient.mk _) Quotient.mk_surjective (fun _ _ => Iff.rfl)

end Blowup

/-! ### Weighted degrees -/

section WDeg
variable {V : Type u} [Fintype V]

theorem wdeg_comm {K : Type*} [CommSemiring K] (G : SimpleGraph V) (a w : V → K) :
    ∑ x, a x * wdeg G w x = ∑ y, w y * wdeg G a y := by
  classical
  simp only [wdeg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · rw [if_pos h, if_pos h.symm, mul_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero, mul_zero]

theorem wdeg_natCast {K : Type*} [Semiring K] (G : SimpleGraph V) (c : V → ℕ) (x : V) :
    ((wdeg G c x : ℕ) : K) = wdeg G (fun y => (c y : K)) x := by
  classical
  simp only [wdeg, Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem wdeg_div {K : Type*} [DivisionRing K] (G : SimpleGraph V) (w : V → K) (d : K) (x : V) :
    wdeg G (fun y => w y / d) x = wdeg G w x / d := by
  classical
  simp only [wdeg, Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Blow-up degree: a vertex in the class of `v` has `Σ_{u ∈ N(v)} m u` neighbours. -/
theorem wdeg_blowup_one (H : SimpleGraph V) (m : V → ℕ) (x : Σ v : V, Fin (m v)) :
    wdeg (blowup H m) (fun _ => (1 : ℕ)) x = wdeg H m x.1 := by
  classical
  simp only [wdeg, Fintype.sum_sigma, blowup_adj]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem card_blowup (m : V → ℕ) : Fintype.card (Σ v : V, Fin (m v)) = ∑ v, m v := by
  simp [Fintype.card_sigma]

/-- `wdeg G 1` is the degree. -/
theorem wdeg_one_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    wdeg G (fun _ => (1 : ℕ)) x = G.degree x := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  unfold wdeg
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> rfl

/-- §1: `δ(H[m]) ≥ n/3 ⇔` the integer condition of Theorem A (ii) (all classes non-empty). -/
theorem blowup_minDeg_iff (H : SimpleGraph V) (m : V → ℕ) (hm : ∀ v, 0 < m v) :
    (∀ x, Fintype.card (Σ v : V, Fin (m v)) ≤ 3 * wdeg (blowup H m) (fun _ => (1 : ℕ)) x) ↔
      IntAdmissible H m := by
  simp only [card_blowup, wdeg_blowup_one]
  exact ⟨fun h v => h ⟨v, ⟨0, hm v⟩⟩, fun h x => h x.1⟩

/-- From an integer weighting to a rational positive point of `P_H`. -/
theorem posPoint_of_int [Nonempty V] (G : SimpleGraph V) (m : V → ℕ) (hpos : ∀ v, 0 < m v)
    (h : IntAdmissible G m) : PosPoint G (fun v => (m v : ℚ) / ∑ u, (m u : ℚ)) := by
  have hD : (0 : ℚ) < ∑ u, (m u : ℚ) :=
    Finset.sum_pos (fun u _ => by exact_mod_cast hpos u) Finset.univ_nonempty
  refine ⟨fun v => div_pos (by exact_mod_cast hpos v) hD, ?_, fun v => ?_⟩
  · rw [← Finset.sum_div, div_self hD.ne']
  · rw [wdeg_div, ← wdeg_natCast, le_div_iff₀ hD]
    have := h v
    have h' : ((∑ u, m u : ℕ) : ℚ) ≤ ((3 * wdeg G m v : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at h'
    linarith

end WDeg

/-! ### Lemma 3.2 (counting) and Lemma 3.3 (parity) -/

section Counting
variable {V : Type u} [Fintype V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Lemma 3.2.**  If `c` is a near-frame of order `m` and `w` is a weighting with
`d_w(u) ≥ 1/3` on the support of `c`, then `d_w(u) = 1/3` on the support of `c` and
`(Ac)_y = m` whenever `w y > 0`. -/
theorem counting (G : SimpleGraph V) {m : ℕ} {c : V → ℕ} (hc : IsNearFrame G m c) {w : V → K}
    (hw : IsWeighting w) (hdeg : ∀ x, c x ≠ 0 → 1 / 3 ≤ wdeg G w x) :
    (∀ x, c x ≠ 0 → wdeg G w x = 1 / 3) ∧ (∀ y, 0 < w y → wdeg G c y = m) := by
  have hdc := wdeg_comm G (fun x => (c x : K)) w
  have hsumc : ∑ x, (c x : K) = 3 * m := by
    have := hc.1
    exact_mod_cast congrArg (Nat.cast : ℕ → K) this
  -- the two non-negative sums
  have hA : ∀ x ∈ univ, 0 ≤ (c x : K) * (wdeg G w x - 1 / 3) := by
    intro x _
    by_cases hx : c x = 0
    · simp [hx]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hdeg x hx))
  have hB : ∀ y ∈ univ, 0 ≤ w y * ((m : K) - wdeg G (fun x => (c x : K)) y) := by
    intro y _
    refine mul_nonneg (hw.1 y) (sub_nonneg.mpr ?_)
    rw [← wdeg_natCast]
    exact_mod_cast hc.2 y
  have hsum : ∑ x, (c x : K) * (wdeg G w x - 1 / 3) +
      ∑ y, w y * ((m : K) - wdeg G (fun x => (c x : K)) y) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hdc, hsumc, hw.2]
    ring
  have hA0 : ∑ x, (c x : K) * (wdeg G w x - 1 / 3) = 0 := by
    have h1 := Finset.sum_nonneg hA
    have h2 := Finset.sum_nonneg hB
    linarith
  have hB0 : ∑ y, w y * ((m : K) - wdeg G (fun x => (c x : K)) y) = 0 := by
    have h1 := Finset.sum_nonneg hA
    have h2 := Finset.sum_nonneg hB
    linarith
  constructor
  · intro x hx
    have := (Finset.sum_eq_zero_iff_of_nonneg hA).mp hA0 x (mem_univ x)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by exact_mod_cast h) hx
    · linarith
  · intro y hy
    have := (Finset.sum_eq_zero_iff_of_nonneg hB).mp hB0 y (mem_univ y)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hy.ne'
    · rw [← wdeg_natCast] at h
      have h' : ((wdeg G c y : ℕ) : K) = (m : K) := by linarith
      exact_mod_cast h'

/-- Consequence of Lemma 3.2: a graph with a near-frame of order `m ≥ 1` has `t* ≤ 1/3`; more
precisely every point of `P_H` has weighted degree exactly `1/3` somewhere. -/
theorem exists_wdeg_eq_third (G : SimpleGraph V) {m : ℕ} (hm : 0 < m) {c : V → ℕ}
    (hc : IsNearFrame G m c) {w : V → K} (hw : InP G w) : ∃ x, wdeg G w x = 1 / 3 := by
  have : ∃ x, c x ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := hc.1
    simp [h] at this
    omega
  obtain ⟨x, hx⟩ := this
  exact ⟨x, (counting G hc hw.1 (fun y _ => hw.2 y)).1 x hx⟩

/-- Lemma 3.2: if `P_H` has a positive point, every near-frame is a frame. -/
theorem IsNearFrame.isFrame (G : SimpleGraph V) {m : ℕ} {c : V → ℕ} (hc : IsNearFrame G m c)
    {w : V → K} (hw : PosPoint G w) : IsFrame G m c :=
  ⟨hc.1, fun y => (counting G hc ⟨fun v => (hw.1 v).le, hw.2.1⟩ (fun x _ => hw.2.2 x)).2 y (hw.1 y)⟩

theorem IsFrame.isNearFrame {G : SimpleGraph V} {m : ℕ} {c : V → ℕ} (hc : IsFrame G m c) :
    IsNearFrame G m c := ⟨hc.1, fun v => (hc.2 v).le⟩

omit [Fintype V] in
/-- A sum over ordered pairs of a symmetric function vanishing on the diagonal is even. -/
theorem even_sum_symm [Fintype V] (f : V → V → ℕ) (hs : ∀ x y, f x y = f y x) (h0 : ∀ x, f x x = 0) :
    Even (∑ x, ∑ y, f x y) := by
  classical
  let e := Fintype.equivFin V
  have key : ∀ x y, f x y = (if e x < e y then f x y else 0) + (if e y < e x then f x y else 0) := by
    intro x y
    rcases lt_trichotomy (e x) (e y) with h | h | h
    · simp [h, not_lt.mpr h.le]
    · have : x = y := e.injective h
      subst this
      simp [h0]
    · simp [h, not_lt.mpr h.le]
  have h2 : ∑ x, ∑ y, (if e y < e x then f x y else 0) = ∑ x, ∑ y, (if e x < e y then f x y else 0) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hs]
  have : ∑ x, ∑ y, f x y = 2 * ∑ x, ∑ y, (if e x < e y then f x y else 0) := by
    conv_lhs => enter [2, x, 2, y]; rw [key x y]
    simp only [Finset.sum_add_distrib, h2]
    ring
  rw [this]
  exact even_two_mul _

/-- **Lemma 3.3.**  No graph has a frame of odd order. -/
theorem IsFrame.even (G : SimpleGraph V) {m : ℕ} {c : V → ℕ} (hc : IsFrame G m c) : Even m := by
  classical
  have h1 : ∑ x, c x * wdeg G c x = 3 * m * m := by
    simp only [hc.2, ← Finset.sum_mul, hc.1]
  have h2 : Even (∑ x, c x * wdeg G c x) := by
    simp only [wdeg, Finset.mul_sum]
    refine even_sum_symm (fun x y => c x * if G.Adj x y then c y else 0) ?_ ?_
    · intro x y
      by_cases h : G.Adj x y
      · simp [h, h.symm, mul_comm]
      · have h'' : ¬ G.Adj y x := fun h' => h h'.symm
        simp [h, h'']
    · intro x
      simp
  rw [h1] at h2
  rcases Nat.even_or_odd m with h | h
  · exact h
  · exfalso
    have : Odd (3 * m * m) := (Nat.odd_mul.mpr ⟨Nat.odd_mul.mpr ⟨by decide, h⟩, h⟩)
    exact (Nat.not_even_iff_odd.mpr this) h2

end Counting

/-! ### Packaging of the finite certificates -/

/-- What is checked for each of the 4-chromatic graphs of the classification:
twin-free, MTF, `χ = 4`, `P_H` has a positive rational point, and every (rational) point of `P_H`
has a vertex of weighted degree exactly `1/3` (so `t* = 1/3`: a *boundary graph* with `χ = 4`). -/
structure IsBoundary4 {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop where
  mtf : IsMTF G
  twinFree : TwinFree G
  chi : G.chromaticNumber = 4
  pos : ∃ w : V → ℚ, PosPoint G w
  boundary : ∀ w : V → ℚ, InP G w → ∃ v, wdeg G w v = 1 / 3

theorem isBoundary4_of {n : ℕ} {b : ℕ → ℕ → Bool} {col wt c : ℕ → ℕ} {m : ℕ}
    (h1 : triFreeB n (symB b) = true) (h2 : commonB n (symB b) = true)
    (h3 : twinFreeB n (symB b) = true) (h4 : has3ColB n (symB b) = false)
    (h5 : colB n (symB b) col 4 = true) (h6 : posB n wt = true) (h7 : admB n (symB b) wt = true)
    (h8 : frameB n (symB b) c m = true) (hm : 0 < m) : IsBoundary4 (bgraph n b) := by
  have hf := isFrame_of h8
  have hne : Nonempty (Fin n) := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · have := hf.1
      simp at this
      omega
    · exact h
  refine ⟨isMTF_of h1 h2, twinFree_of h3, chromaticNumber_eq_four_of h4 h5, ?_, ?_⟩
  · refine ⟨_, posPoint_of_int _ (fun i : Fin n => wt i) ?_ (intAdmissible_of h7)⟩
    simp only [posB, allB_iff, Nat.blt_eq] at h6
    exact fun v => h6 v v.2
  · intro w hw
    exact exists_wdeg_eq_third _ hm hf.isNearFrame hw

/-- Some positive integer weighting has all weighted degrees strictly above a third (`t* > 1/3`). -/
def IsAbove {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ m : V → ℕ, (∀ v, 0 < m v) ∧ ∀ v, ∑ u, m u < 3 * wdeg G m v

theorem isAbove_of {n : ℕ} {b : ℕ → ℕ → Bool} {wt : ℕ → ℕ} (h6 : posB n wt = true)
    (h7 : aboveB n (symB b) wt = true) : IsAbove (bgraph n b) := by
  simp only [posB, aboveB, allB_iff, Nat.blt_eq] at h6 h7
  refine ⟨fun i : Fin n => wt i, fun v => h6 v v.2, fun v => ?_⟩
  have := wdeg_bgraph (M := ℕ) (b := b) wt v
  simp only [Nat.cast_id] at this
  rw [this, sumB_fin_nat n wt]
  exact h7 v v.2

theorem wdeg_bgraph_nat {n : ℕ} {b : ℕ → ℕ → Bool} (m : ℕ → ℕ) (v : Fin n) :
    wdeg (bgraph n b) (fun i : Fin n => m i) v = nbrSum n (symB b) m v := by
  have := wdeg_bgraph (M := ℕ) (b := b) m v
  simpa using this

/-! ### The Andrásfai graph: the symmetrisation in `bgraph` adds nothing -/

theorem andrasfai_adj {k : ℕ} (hk : 1 ≤ k) (i j : Fin (3 * k - 1)) :
    (andrasfai k).Adj i j ↔
      k ≤ (j.val + (3 * k - 1) - i.val) % (3 * k - 1) ∧
        (j.val + (3 * k - 1) - i.val) % (3 * k - 1) ≤ 2 * k - 1 := by
  have hd : ∀ a b : ℕ, a < 3 * k - 1 → b < 3 * k - 1 →
      (b + (3 * k - 1) - a) % (3 * k - 1) =
        if a < b then b - a else if b < a then b + (3 * k - 1) - a else 0 := by
    intro a b ha hb
    split_ifs with h1 h2
    · have : b + (3 * k - 1) - a = (b - a) + (3 * k - 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
    · have : b + (3 * k - 1) - a = 3 * k - 1 := by omega
      rw [this, Nat.mod_self]
  change symB (andrasfaiB k) i j = true ↔ _
  simp only [symB, andrasfaiB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Nat.ble_eq,
    hd i j i.2 j.2, hd j i j.2 i.2]
  have hi := i.2
  have hj := j.2
  split_ifs <;> omega

end ZoomN3
