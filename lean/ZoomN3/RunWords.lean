/-
Lemma 4.2 of the paper (run words), proved in full: `lemma_4_2 : Lemma_4_2`, and with it
Theorem B (1) and the forward direction of Theorem B without any hypothesis.
-/
import ZoomN3.OrderLemma

set_option linter.deprecated false
set_option synthInstance.maxSize 2000

namespace ZoomN3

open Finset

theorem fin3_three : ∀ a b : Fin 3, b ≠ a + 1 → b = a ∨ a = b + 1 := by decide
theorem fin3_La : ∀ a b x : Fin 3, a = b + 1 → x = a + 1 → x = b + 1 → False := by decide
theorem fin3_Lb : ∀ a b x : Fin 3, a = b + 1 → a = x + 1 → x = b + 1 → False := by decide
theorem fin3_Lc : ∀ a b x : Fin 3, a = b + 1 → a = x + 1 → b = x + 1 → False := by decide

/-- The arithmetic behind the isomorphism `W_{3k−1} → Γ_k`, `i ↦ k·i mod (3k − 1)`. -/
theorem kd_lemma (k n d : ℕ) (hn : n + 1 = 3 * k) (hd0 : 0 < d) (hdn : d < n) :
    (k * d) % n ≠ 0 ∧ ((k ≤ (k * d) % n ∧ (k * d) % n ≤ 2 * k - 1) ↔ d % 3 = 1) := by
  obtain ⟨t, ρ, hρ, rfl⟩ : ∃ t ρ, ρ < 3 ∧ d = 3 * t + ρ :=
    ⟨d / 3, d % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod d 3).symm⟩
  have hkd : k * (3 * t + ρ) = t * n + (t + ρ * k) := by
    calc k * (3 * t + ρ) = (3 * k) * t + ρ * k := by ring
      _ = (n + 1) * t + ρ * k := by rw [hn]
      _ = t * n + (t + ρ * k) := by ring
  have hlt : t + ρ * k < n := by interval_cases ρ <;> omega
  rw [hkd, Nat.mul_add_mod_of_lt hlt]
  interval_cases ρ <;> refine ⟨?_, ?_⟩ <;> omega

/-- Lemma 4.2, given the linear order of Lemma 4.1 in the form of a rank function `r`. -/
theorem runWord_core {V : Type} [Fintype V] (H : SimpleGraph V) (c : V → Fin 3)
    (hV : 2 ≤ Fintype.card V) (htw : TwinFree H) (hm : IsMTF H)
    (hc : ∀ x y, H.Adj x y → c x ≠ c y) (r : V → ℕ) (hrinj : Function.Injective r)
    (hrlt : ∀ v, r v < Fintype.card V) (hrsurj : ∀ j, j < Fintype.card V → ∃ v, r v = j)
    (hP : ∀ u v, c v = c u + 1 → (H.Adj u v ↔ r u < r v)) :
    ∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k) := by
  -- neighbourhoods in terms of colours and ranks
  have hN : ∀ u v, H.Adj u v ↔ (c v = c u + 1 ∧ r u < r v) ∨ (c u = c v + 1 ∧ r v < r u) := by
    intro u v
    constructor
    · intro h
      rcases fin3_total _ _ (hc u v h) with e | e
      · exact Or.inl ⟨e, (hP u v e).mp h⟩
      · exact Or.inr ⟨e, (hP v u e).mp h.symm⟩
    · rintro (⟨e, h⟩ | ⟨e, h⟩)
      · exact (hP u v e).mpr h
      · exact ((hP v u e).mpr h).symm
  -- (a), (b): consecutive vertices have consecutive colours
  have hS : ∀ u v, r v = r u + 1 → c v = c u + 1 := by
    intro u v huv
    by_contra hne
    rcases fin3_three (c u) (c v) hne with e | e
    · have huv' : u = v := htw u v fun z => by
        have k1 : c z = c u + 1 → r z ≠ r u + 1 := fun h1 h2 => by
          have hz : z = v := hrinj (h2.trans huv.symm)
          rw [hz, e] at h1
          exact fin3_succ_ne _ h1.symm
        have k2 : c u = c z + 1 → r z ≠ r u := fun h1 h2 => by
          have hz : z = u := hrinj h2
          rw [hz] at h1
          exact fin3_succ_ne _ h1.symm
        rw [hN u z, hN v z, e, huv]
        constructor
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact Or.inl ⟨a, by have := k1 a; omega⟩
          · exact Or.inr ⟨a, by omega⟩
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact Or.inl ⟨a, by omega⟩
          · exact Or.inr ⟨a, by have := k2 a; omega⟩
      rw [huv'] at huv
      omega
    · have hna : ¬ H.Adj u v := by
        rw [hN]
        rintro (⟨a, -⟩ | ⟨-, b⟩)
        · exact fin3_no2 _ _ a e
        · omega
      have hne' : u ≠ v := fun h => by rw [h] at huv; omega
      obtain ⟨x, hux, hvx⟩ := hm.2 u v hne' hna
      rw [hN] at hux hvx
      rcases hux with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hvx with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact fin3_La _ _ _ e a1 a2
      · omega
      · exact fin3_Lb _ _ _ e a1 a2
      · exact fin3_Lc _ _ _ e a1 a2
  -- enumerate the vertices by rank
  have hne0 : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  choose! y hy using hrsurj
  have hn2 := hV
  have hcy : ∀ j, j < Fintype.card V → (c (y j)).val = ((c (y 0)).val + j) % 3 := by
    intro j
    induction j with
    | zero =>
      intro _
      have := (c (y 0)).2
      omega
    | succ j ih =>
      intro hj
      have h1 := hS (y j) (y (j + 1)) (by rw [hy _ hj, hy j (by omega)])
      have h2 := ih (by omega)
      rw [h1, Fin.val_add, h2]
      simp only [Fin.val_one]
      omega
  have hcv : ∀ v, (c v).val = ((c (y 0)).val + r v) % 3 := by
    intro v
    have : y (r v) = v := hrinj (hy _ (hrlt v))
    rw [← hcy (r v) (hrlt v), this]
  have hcol : ∀ u v, c v = c u + 1 ↔ r v % 3 = (r u + 1) % 3 := by
    intro u v
    rw [Fin.ext_iff, Fin.val_add, hcv u, hcv v]
    simp only [Fin.val_one]
    omega
  have hN' : ∀ u v, H.Adj u v ↔
      (r v % 3 = (r u + 1) % 3 ∧ r u < r v) ∨ (r u % 3 = (r v + 1) % 3 ∧ r v < r u) := by
    intro u v
    rw [hN, hcol, hcol]
  -- the number of vertices is 2 mod 3
  have h0 : r (y 0) = 0 := hy 0 (by omega)
  have hl : r (y (Fintype.card V - 1)) = Fintype.card V - 1 := hy _ (by omega)
  have hmod : Fintype.card V % 3 = 2 := by
    by_contra hne
    have h01 : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1 := by omega
    rcases h01 with e | e
    · have htwin : y 0 = y (Fintype.card V - 1) := htw _ _ fun z => by
        rw [hN', hN', h0, hl]
        have := hrlt z
        omega
      have := congrArg r htwin
      rw [h0, hl] at this
      omega
    · have hna : ¬ H.Adj (y 0) (y (Fintype.card V - 1)) := by
        rw [hN', h0, hl]
        omega
      have hne' : y 0 ≠ y (Fintype.card V - 1) := fun h => by
        have := congrArg r h
        rw [h0, hl] at this
        omega
      obtain ⟨x, h1, h2⟩ := hm.2 _ _ hne' hna
      rw [hN', h0] at h1
      rw [hN', hl] at h2
      have := hrlt x
      omega
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V + 1 = 3 * k := ⟨(Fintype.card V + 1) / 3, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hcard : Fintype.card V = 3 * k - 1 := by omega
  have hrlt' : ∀ v, r v < 3 * k - 1 := fun v => by have := hrlt v; omega
  refine ⟨k, hk1, ?_⟩
  have hpos : 0 < 3 * k - 1 := by omega
  let g : V → Fin (3 * k - 1) := fun v => ⟨(k * r v) % (3 * k - 1), Nat.mod_lt _ hpos⟩
  have key : ∀ u v, r u < r v →
      ((andrasfai k).Adj (g u) (g v) ↔ H.Adj u v) ∧ g u ≠ g v := by
    intro u v huv
    have hA : (k * r u) % (3 * k - 1) < 3 * k - 1 := Nat.mod_lt _ hpos
    have hB : (k * r v) % (3 * k - 1) < 3 * k - 1 := Nat.mod_lt _ hpos
    have hD : (k * (r v - r u)) % (3 * k - 1) < 3 * k - 1 := Nat.mod_lt _ hpos
    have hAD : ((k * r u) % (3 * k - 1) + (k * (r v - r u)) % (3 * k - 1)) % (3 * k - 1) =
        (k * r v) % (3 * k - 1) := by
      rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt huv)]
    have hBA : ((k * r v) % (3 * k - 1) + (3 * k - 1) - (k * r u) % (3 * k - 1)) % (3 * k - 1) =
        (k * (r v - r u)) % (3 * k - 1) := by
      generalize (k * r u) % (3 * k - 1) = A at hA hAD ⊢
      generalize (k * r v) % (3 * k - 1) = B at hB hAD ⊢
      generalize (k * (r v - r u)) % (3 * k - 1) = D at hD hAD ⊢
      rcases lt_or_ge (A + D) (3 * k - 1) with h | h
      · rw [Nat.mod_eq_of_lt h] at hAD
        have : B + (3 * k - 1) - A = D + (3 * k - 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hD]
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hAD
        have : B + (3 * k - 1) - A = D := by omega
        rw [this, Nat.mod_eq_of_lt hD]
    have kd := kd_lemma k (3 * k - 1) (r v - r u) (by omega) (by omega)
      (by have := hrlt' v; omega)
    constructor
    · rw [andrasfai_adj hk1]
      show (k ≤ ((k * r v) % (3 * k - 1) + (3 * k - 1) - (k * r u) % (3 * k - 1)) % (3 * k - 1) ∧
        ((k * r v) % (3 * k - 1) + (3 * k - 1) - (k * r u) % (3 * k - 1)) % (3 * k - 1) ≤
          2 * k - 1) ↔ H.Adj u v
      rw [hBA, kd.2, hN']
      omega
    · intro e
      have e' : (k * r u) % (3 * k - 1) = (k * r v) % (3 * k - 1) := congrArg Fin.val e
      rw [e', Nat.add_sub_cancel_left, Nat.mod_self] at hBA
      exact kd.1 hBA.symm
  have hinj : Function.Injective g := by
    intro u v e
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hrinj h)) with h | h
    · exact (key u v h).2 e
    · exact (key v u h).2 e.symm
  have hadj : ∀ u v, (andrasfai k).Adj (g u) (g v) ↔ H.Adj u v := by
    intro u v
    rcases lt_trichotomy (r u) (r v) with h | h | h
    · exact (key u v h).1
    · have : u = v := hrinj h
      subst this
      exact ⟨fun h => absurd h ((andrasfai k).loopless.irrefl _),
        fun h => absurd h (H.loopless.irrefl _)⟩
    · rw [SimpleGraph.adj_comm, (key v u h).1, SimpleGraph.adj_comm]
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  exact ⟨{ toEquiv := Equiv.ofBijective g hbij, map_rel_iff' := hadj _ _ }⟩

/-- **Lemma 4.2 (run words).** -/
theorem lemma_4_2 : Lemma_4_2 := by
  intro V _ H c hV htw hm hc hno
  obtain ⟨f, hinj, hf⟩ := lemma_4_1 V H c (hm.isCMaximal hc) hno
  classical
  let _ : LinearOrder V := LinearOrder.lift' f hinj
  let e : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  refine runWord_core H c hV htw hm hc (fun v => (e.symm v).val) ?_ (fun v => (e.symm v).2) ?_ ?_
  · intro u v h
    exact e.symm.injective (Fin.ext h)
  · intro j hj
    exact ⟨e ⟨j, hj⟩, by simp⟩
  · intro u v hcol
    rw [hf u v hcol]
    exact (show f u < f v ↔ u < v from Iff.rfl).trans (e.symm.lt_iff_lt.symm.trans Fin.lt_def)

/-- **Theorem B (1).**  A twin-free MTF 3-colourable graph on at least two vertices contains an
induced 6-cycle or is an Andrásfai graph. -/
theorem theoremB1 (V : Type) [Fintype V] (H : SimpleGraph V) (hV : 2 ≤ Fintype.card V)
    (htw : TwinFree H) (hm : IsMTF H) (hcol : H.Colorable 3) :
    HasInducedHexagon H ∨ ∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k) :=
  theoremB1_of_lemma_4_2 lemma_4_2 V H hV htw hm hcol

/-- **Theorem B, forward direction** (the 3-colourable case of "(i) ⇒ (ii)" in Theorem A, Step 1
of paper §8): a twin-free MTF 3-colourable graph on at least two vertices whose polytope `P_H` has a
positive rational point is an Andrásfai graph or a strict tower. -/
theorem theoremB_forward (V : Type) [Fintype V] (H : SimpleGraph V) (hV : 2 ≤ Fintype.card V)
    (htw : TwinFree H) (hm : IsMTF H) (hcol : H.Colorable 3) {w : V → ℚ} (hw : PosPoint H w) :
    (∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k)) ∨ IsStrictTower H :=
  theoremB_forward_of_lemma_4_2 lemma_4_2 V H hV htw hm hcol hw

end ZoomN3
