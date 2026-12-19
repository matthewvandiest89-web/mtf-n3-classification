/-
The 3-colourable case of the classification, end to end (the "Consequently" sentence of
Theorem B, and Step 1 of the proof of Theorem A in paper §8):

  a 3-colourable maximal triangle-free graph `G` on `n ≥ 2` vertices with `δ(G) ≥ n/3` is a
  blow-up of an Andrásfai graph or of a strict tower; in the second case `δ(G) = n/3`.

No literature, no computation, no hypothesis.
-/
import ZoomN3.RunWords
import ZoomN3.TheoremA

set_option linter.deprecated false

namespace ZoomN3

open Finset

section Fiber
variable {V W : Type*} [Fintype V] [Fintype W]

open Classical in
/-- size of the fibre of `φ` over `q` -/
noncomputable def fiberCard (φ : V → W) (q : W) : ℕ := (univ.filter fun y => φ y = q).card

open Classical in
/-- If `G` is the blow-up of `H` along `φ`, the weighted degree in `H` w.r.t. the fibre sizes is
the degree in `G`. -/
theorem wdeg_fiber (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W)
    (h : ∀ x y, G.Adj x y ↔ H.Adj (φ x) (φ y)) (x : V) :
    wdeg H (fiberCard φ) (φ x) = wdeg G (fun _ => (1 : ℕ)) x := by
  unfold wdeg fiberCard
  rw [← Finset.sum_fiberwise (s := univ) (g := φ) (f := fun y => if G.Adj x y then 1 else 0)]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : H.Adj (φ x) q
  · rw [if_pos hq]
    show (univ.filter fun y => φ y = q).card = _
    rw [Finset.card_eq_sum_ones]
    refine sum_congr rfl fun y hy => ?_
    rw [if_pos ((h x y).mpr (by rw [(mem_filter.mp hy).2]; exact hq))]
  · rw [if_neg hq]
    symm
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [if_neg (fun h' => hq (by rw [← (mem_filter.mp hy).2]; exact (h x y).mp h'))]

open Classical in
theorem sum_fiber_card (φ : V → W) : ∑ q, fiberCard φ q = Fintype.card V := by
  unfold fiberCard
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ) (fun _ _ => mem_univ _)]

omit [Fintype W] in
theorem fiberCard_pos (φ : V → W) (x : V) : 0 < fiberCard φ (φ x) := by
  classical
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

omit [Fintype W] in
theorem card_fiber_subtype (φ : V → W) (q : W) [Fintype {y // φ y = q}] :
    Fintype.card {y // φ y = q} = fiberCard φ q := by
  classical
  unfold fiberCard
  exact Fintype.card_of_subtype _ (fun y => by simp)

/-- From a tight rational point back to integers. -/
theorem int_tight_of_rat (G : SimpleGraph V) (m : V → ℕ) (hD : (0 : ℚ) < ∑ u, (m u : ℚ)) (v : V)
    (h : wdeg G (fun v => (m v : ℚ) / ∑ u, (m u : ℚ)) v = 1 / 3) : ∑ u, m u = 3 * wdeg G m v := by
  rw [wdeg_div, ← wdeg_natCast, div_eq_iff hD.ne'] at h
  have : ((∑ u, m u : ℕ) : ℚ) = ((3 * wdeg G m v : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast this

end Fiber

/-- Theorem A (b) for strict towers: every admissible multiplicity vector is tight somewhere, i.e.
every blow-up of a strict tower with `δ ≥ n/3` has `δ = n/3`. -/
theorem IsStrictTower.tight {W : Type} [Fintype W] {H : SimpleGraph W} (hT : IsStrictTower H)
    {m : W → ℕ} (hm : ∀ v, 0 < m v) (hadm : IntAdmissible H m) :
    ∃ v, ∑ u, m u = 3 * wdeg H m v := by
  obtain ⟨M, _, L, p, -, -, ⟨e⟩⟩ := hT
  have hne : Nonempty W := ⟨e.symm (Sum.inl 0)⟩
  have hpos := posPoint_of_int H m hm hadm
  have hD : (0 : ℚ) < ∑ u, (m u : ℚ) :=
    Finset.sum_pos (fun u _ => by exact_mod_cast hm u) Finset.univ_nonempty
  have hpos' := posPoint_iso e.symm hpos
  have h3 := (tower_hex_forced ⟨⟨fun v => (hpos'.1 v).le, hpos'.2.1⟩, hpos'.2.2⟩).1 0
  have h4 := wdeg_iso e.symm (fun v => (m v : ℚ) / ∑ u, (m u : ℚ)) (Sum.inl 0)
  exact ⟨_, int_tight_of_rat H m hD _ (h4.symm.trans h3)⟩

/-- Theorem A (b) for the graphs certified as `IsBoundary4` (L1–L6, X16, F_r for r ≤ 3). -/
theorem IsBoundary4.tight {W : Type} [Fintype W] {H : SimpleGraph W} (hB : IsBoundary4 H)
    {m : W → ℕ} (hm : ∀ v, 0 < m v) (hadm : IntAdmissible H m) :
    ∃ v, ∑ u, m u = 3 * wdeg H m v := by
  obtain ⟨w0, hw0⟩ := hB.pos
  have hne : Nonempty W := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have := hw0.2.1
    simp at this
  have hpos := posPoint_of_int H m hm hadm
  have hD : (0 : ℚ) < ∑ u, (m u : ℚ) :=
    Finset.sum_pos (fun u _ => by exact_mod_cast hm u) Finset.univ_nonempty
  obtain ⟨v, hv⟩ := hB.boundary _ ⟨⟨fun v => (hpos.1 v).le, hpos.2.1⟩, hpos.2.2⟩
  exact ⟨v, int_tight_of_rat H m hD v hv⟩

/-- **The 3-colourable case of Theorem A, (i) ⇒ (ii), with (b).**  A 3-colourable maximal
triangle-free graph `G` on `n ≥ 2` vertices with `δ(G) ≥ n/3` is a blow-up (non-empty classes) of
a twin-free graph `H` which is an Andrásfai graph or a strict tower; the multiplicities satisfy
the integer condition of (ii); and if `H` is a strict tower then some vertex of `G` has degree
exactly `n/3`. -/
theorem classification_three_colourable (V : Type) [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) (hG : CondI G) (hcol : G.Colorable 3) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (m : W → ℕ),
      ((∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k)) ∨ IsStrictTower H) ∧ TwinFree H ∧
      (∀ v, 0 < m v) ∧ IntAdmissible H m ∧ Nonempty (G ≃g blowup H m) ∧
      (IsStrictTower H → ∃ x, Fintype.card V = 3 * wdeg G (fun _ => (1 : ℕ)) x) := by
  classical
  let W := Quotient (twinSetoid G)
  let φ : V → W := Quotient.mk _
  let H : SimpleGraph W := twinQuotient G
  have hφ : ∀ x y, G.Adj x y ↔ H.Adj (φ x) (φ y) := fun _ _ => Iff.rfl
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x0⟩ : Nonempty V := inferInstance
  obtain ⟨y0, hxy⟩ := hG.1.exists_adj x0
  have hW : 2 ≤ Fintype.card W := by
    have hne : φ x0 ≠ φ y0 := by
      intro e
      have h1 : H.Adj (φ x0) (φ y0) := hxy
      rw [e] at h1
      exact H.loopless.irrefl _ h1
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  let m : W → ℕ := fiberCard φ
  have hmpos : ∀ q, 0 < m q := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact fiberCard_pos φ x
  have hadm : IntAdmissible H m := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have h1 : ∑ u, m u = Fintype.card V := sum_fiber_card φ
    have h2 : wdeg H m (φ x) = wdeg G (fun _ => (1 : ℕ)) x := wdeg_fiber G H φ hφ x
    show ∑ u, m u ≤ 3 * wdeg H m (φ x)
    rw [h1, h2]
    exact hG.2 x
  have hneW : Nonempty W := ⟨φ x0⟩
  have hpos := posPoint_of_int H m hmpos hadm
  have hcolH : H.Colorable 3 := by
    obtain ⟨C⟩ := hcol
    refine ⟨SimpleGraph.Coloring.mk (fun q => C (Quotient.out q)) ?_⟩
    intro a b hab
    have hab' : H.Adj (φ (Quotient.out a)) (φ (Quotient.out b)) := by
      simpa [φ, Quotient.out_eq] using hab
    exact C.valid hab'
  have hB := theoremB_forward W H hW (twinQuotient_twinFree G) (twinQuotient_isMTF hG.1) hcolH hpos
  -- G ≅ H[m]
  have hblow : Nonempty (G ≃g blowup H m) := by
    let e : V ≃ Σ q, Fin (m q) :=
      (Equiv.sigmaFiberEquiv φ).symm.trans (Equiv.sigmaCongrRight fun q =>
        (Fintype.equivFinOfCardEq (card_fiber_subtype φ q)))
    exact ⟨{ toEquiv := e, map_rel_iff' := Iff.rfl }⟩
  refine ⟨W, inferInstance, H, m, hB, twinQuotient_twinFree G, hmpos, hadm, hblow, fun hT => ?_⟩
  obtain ⟨q, hq⟩ := hT.tight hmpos hadm
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have h1 : ∑ u, m u = Fintype.card V := sum_fiber_card φ
  have h2 : wdeg H m (φ x) = wdeg G (fun _ => (1 : ℕ)) x := wdeg_fiber G H φ hφ x
  refine ⟨x, ?_⟩
  rw [← h2, ← h1]
  exact hq

end ZoomN3
