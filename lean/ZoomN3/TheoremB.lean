/-
Theorem B (3-colourable case), forward direction, reduced to Lemma 4.2 (run words), which is
stated here as a proposition `Lemma_4_2`.  The theorems of this file take `Lemma_4_2` as an
explicit hypothesis; Lemma 4.2 itself is proved in `RunWords.lean` (`lemma_4_2 : Lemma_4_2`), which
discharges it (`theoremB1`, `theoremB_forward`; the latter is what Theorem A uses).
-/
import ZoomN3.Rotating

namespace ZoomN3

universe u

/-- `(H, c)` is c-maximal (§4): triangle-free, properly coloured by `c : V → ℤ/3`, and any two
non-adjacent vertices of different colours have a common neighbour. -/
structure IsCMaximal {V : Type u} (H : SimpleGraph V) (c : V → Fin 3) : Prop where
  triFree : TriFree H
  proper : ∀ x y, H.Adj x y → c x ≠ c y
  common : ∀ x y, ¬ H.Adj x y → c x ≠ c y → ∃ z, H.Adj x z ∧ H.Adj y z

theorem IsMTF.isCMaximal {V : Type u} {H : SimpleGraph V} (h : IsMTF H) {c : V → Fin 3}
    (hc : ∀ x y, H.Adj x y → c x ≠ c y) : IsCMaximal H c :=
  ⟨h.1, hc, fun x y hna hne => h.2 x y (fun e => hne (e ▸ rfl)) hna⟩

/-- **Lemma 4.1 (order lemma, "S1")** as a proposition: a c-maximal `(H, c)` without rotating
hexagon has a linear order (given by an injective rank function) such that for `c v = c u + 1`:
`u ∼ v ⇔ u ≺ v`. -/
def Lemma_4_1 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (c : V → Fin 3), IsCMaximal H c →
    (¬ ∃ h, IsRotatingHex H c h) →
    ∃ f : V → ℕ, Function.Injective f ∧ ∀ u v, c v = c u + 1 → (H.Adj u v ↔ f u < f v)

/-- **Lemma 4.2 (run words)** as a proposition: a twin-free MTF graph on at least two vertices with
a proper 3-colouring without rotating hexagon is an Andrásfai graph. -/
def Lemma_4_2 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (c : V → Fin 3), 2 ≤ Fintype.card V →
    TwinFree H → IsMTF H → (∀ x y, H.Adj x y → c x ≠ c y) → (¬ ∃ h, IsRotatingHex H c h) →
    ∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k)

/-- An induced 6-cycle. -/
def HasInducedHexagon {V : Type u} (H : SimpleGraph V) : Prop :=
  ∃ h : Fin 6 → V, ∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j

/-- **Theorem B (1)**, from Lemma 4.2. -/
theorem theoremB1_of_lemma_4_2 (h42 : Lemma_4_2) (V : Type) [Fintype V] (H : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) (htw : TwinFree H) (hm : IsMTF H) (hcol : H.Colorable 3) :
    HasInducedHexagon H ∨ ∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k) := by
  obtain ⟨C⟩ := hcol
  by_cases hrot : ∃ h, IsRotatingHex H C h
  · obtain ⟨h, hr⟩ := hrot
    exact Or.inl ⟨h, hr.adj⟩
  · exact Or.inr (h42 V H C hV htw hm (fun x y hxy => C.valid hxy) hrot)

/-- **Theorem B, forward direction** ("a 3-colourable twin-free MTF graph whose `P_H` has a
positive point is an Andrásfai graph or a strict tower"), from Lemma 4.2.  Proved here:
Lemma 4.3, the passage from a strict hexagon frame to a tower datum with an admissible weighting.
Not proved: Lemma 4.2 (and Lemma 4.1, on which it rests). -/
theorem theoremB_forward_of_lemma_4_2 (h42 : Lemma_4_2) (V : Type) [Fintype V] (H : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) (htw : TwinFree H) (hm : IsMTF H) (hcol : H.Colorable 3)
    {w : V → ℚ} (hw : PosPoint H w) :
    (∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k)) ∨ IsStrictTower H := by
  obtain ⟨C⟩ := hcol
  by_cases hrot : ∃ h, IsRotatingHex H C h
  · obtain ⟨h, hr⟩ := hrot
    exact Or.inr (strictTower_of_rotatingHex htw hm (fun x y hxy => C.valid hxy) hr hw)
  · exact Or.inl (h42 V H C hV htw hm (fun x y hxy => C.valid hxy) hrot)

theorem hex_card_nbrs : ∀ j : Fin 6, (Finset.univ.filter fun i => hexAdj j i).card = 2 := by decide
theorem hex_card_pair : ∀ k : Fin 3,
    (Finset.univ.filter fun i : Fin 6 => k.val = i.val % 3).card = 2 := by decide

/-- Theorem B (2), the statement on weights, for a graph with a strict hexagon frame `h`:
every `w ∈ P_H` has `d_w(h_i) = 1/3`.  (This is Lemma 3.2 applied to the frame; the explicit
formula for `w(h_i)` is `tower_hex_forced`, stated for towers.) -/
theorem strictHexFrame_wdeg {V : Type u} [Fintype V] {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {H : SimpleGraph V} {h : Fin 6 → V} (hf : IsStrictHexFrame H h)
    {w : V → K} (hw : InP H w) (i : Fin 6) : wdeg H w (h i) = 1 / 3 := by
  classical
  have hcard : ∀ y, (Finset.univ.filter fun i => H.Adj y (h i)).card = 2 := by
    intro y
    by_cases hy : ∃ i, y = h i
    · obtain ⟨j, rfl⟩ := hy
      have : (Finset.univ.filter fun i => H.Adj (h j) (h i)) = Finset.univ.filter fun i => hexAdj j i := by
        ext i; simp [hf.adj]
      rw [this]
      convert hex_card_nbrs j
    · obtain ⟨k, hk⟩ := hf.strict y (fun i e => hy ⟨i, e⟩)
      have : (Finset.univ.filter fun i => H.Adj y (h i)) =
          Finset.univ.filter fun i : Fin 6 => k.val = i.val % 3 := by
        ext i; simp [hk]
      rw [this]
      convert hex_card_pair k
  have hnf : IsNearFrame H 2 (cnt h) :=
    ⟨by rw [sum_cnt]; rfl, fun y => by rw [wdeg_cnt, hcard y]⟩
  refine (counting H hnf hw.1 (fun x _ => hw.2 x)).1 (h i) ?_
  unfold cnt
  intro h0
  have := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  simp at this

end ZoomN3
