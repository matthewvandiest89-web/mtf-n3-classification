/-
The top-level statement of Theorem A as a Lean proposition.  The theorem of
Łuczak–Polcyn–Reiher [LPR, Theorem 1.2] is an explicit hypothesis (`LPR_Theorem_1_2`), not an
axiom.  `TheoremA` is a `Prop`; it is proved in `TheoremAProof.lean` (`theoremA`), and the
version without literature hypothesis (`TheoremA_all`) is proved there from Corollary (T).
Proved here: the easy half of "(ii) ⇒ (i)" (a blow-up of an MTF graph by an admissible
multiplicity vector is MTF with δ ≥ n/3).
-/
import ZoomN3.TheoremB

namespace ZoomN3

/-! ### The six classes of Theorem A (ii) -/

section Classes
variable {W : Type} (H : SimpleGraph W)

/-- (A) an Andrásfai graph `Γ_k`, `k ≥ 1` -/
def ClsA : Prop := ∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k)
/-- (V) a Vega graph `Υ_i^{μν}`, `i ≥ 2` -/
def ClsV : Prop := ∃ i μ ν, 2 ≤ i ∧ Nonempty (H ≃g vega i μ ν)
/-- (T) a strict tower -/
def ClsT : Prop := IsStrictTower H
/-- (S) one of the six sporadic graphs -/
def ClsS : Prop :=
  Nonempty (H ≃g L1) ∨ Nonempty (H ≃g L2) ∨ Nonempty (H ≃g L3) ∨
  Nonempty (H ≃g L4) ∨ Nonempty (H ≃g L5) ∨ Nonempty (H ≃g L6)
/-- (F) `F_r(0120)` or `F_r(01201)`, `r ≥ 1` -/
def ClsF : Prop := ∃ r, 1 ≤ r ∧ (Nonempty (H ≃g F0120 r) ∨ Nonempty (H ≃g F01201 r))
/-- (X) `X16` -/
def ClsX : Prop := Nonempty (H ≃g X16)

/-- `H` is one of the graphs listed in Theorem A (ii). -/
def IsListed : Prop := ClsA H ∨ ClsV H ∨ ClsT H ∨ ClsS H ∨ ClsF H ∨ ClsX H

end Classes

/-- **[LPR, Theorem 1.2]** (Łuczak–Polcyn–Reiher), as quoted in the paper: "a maximal
triangle-free graph satisfies `D_4` if and only if it is a blow-up of either an Andrásfai or a
Vega graph".  Used only as a hypothesis.  (`Nonempty V` is needed: the empty graph satisfies `D_4`
vacuously.) -/
def LPR_Theorem_1_2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), IsMTF G →
    (PropD G 4 ↔
      (∃ k, 1 ≤ k ∧ IsBlowupOf G (andrasfai k)) ∨ (∃ i μ ν, 2 ≤ i ∧ IsBlowupOf G (vega i μ ν)))

/-- Condition (i): `G` is MTF and `δ(G) ≥ n/3` (`wdeg G 1 v` is the degree of `v`). -/
def CondI {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsMTF G ∧ ∀ v, Fintype.card V ≤ 3 * wdeg G (fun _ => (1 : ℕ)) v

/-- Condition (ii): `G ≅ H[m]` with `H` listed, `m ≥ 1`, `3 Σ_{u ∈ N(v)} m(u) ≥ Σ m`. -/
def CondII {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (m : W → ℕ),
    IsListed H ∧ (∀ v, 0 < m v) ∧ IntAdmissible H m ∧ Nonempty (G ≃g blowup H m)

/-- Theorem A, main equivalence. -/
def TheoremA_main : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 2 ≤ Fintype.card V → (CondI G ↔ CondII G)

/-- Theorem A (a): the listed graphs are twin-free (so `H` is the twin quotient of `G`), and the
six classes are pairwise disjoint. -/
def TheoremA_a : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    (IsListed H → TwinFree H) ∧
    [ClsA H, ClsV H, ClsT H, ClsS H, ClsF H, ClsX H].Pairwise (fun P Q => ¬ (P ∧ Q))

/-- Theorem A (b): in the cases (T), (S), (F), (X) every admissible `m` has equality somewhere
(`δ = n/3`; then `3 ∣ n`); in the cases (A), (V) both `δ = n/3` and `δ > n/3` occur. -/
def TheoremA_b : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    ((ClsT H ∨ ClsS H ∨ ClsF H ∨ ClsX H) → ∀ m : W → ℕ, (∀ v, 0 < m v) → IntAdmissible H m →
      ∃ v, ∑ u, m u = 3 * wdeg H m v) ∧
    ((ClsA H ∨ ClsV H) →
      (∃ m : W → ℕ, (∀ v, 0 < m v) ∧ IntAdmissible H m ∧ ∃ v, ∑ u, m u = 3 * wdeg H m v) ∧
      (∃ m : W → ℕ, (∀ v, 0 < m v) ∧ ∀ v, ∑ u, m u < 3 * wdeg H m v))

/-- Theorem A (c): chromatic numbers (of `H`; a blow-up with non-empty classes has the same). -/
def TheoremA_c : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    (Nonempty (H ≃g andrasfai 1) → H.chromaticNumber = 2) ∧
    ((∃ k, 2 ≤ k ∧ Nonempty (H ≃g andrasfai k)) → H.chromaticNumber = 3) ∧
    (ClsT H → H.chromaticNumber = 3) ∧
    ((ClsV H ∨ ClsS H ∨ ClsF H ∨ ClsX H) → H.chromaticNumber = 4)

/-- Theorem A (d): every listed graph has a weighting as in (ii). -/
def TheoremA_d : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), IsListed H →
    ∃ m : W → ℕ, (∀ v, 0 < m v) ∧ IntAdmissible H m

/-- **Theorem A** of the paper, with [LPR, Theorem 1.2] as an explicit hypothesis.
This is a statement only. -/
def TheoremA : Prop :=
  LPR_Theorem_1_2 → TheoremA_main ∧ TheoremA_a ∧ TheoremA_b ∧ TheoremA_c ∧ TheoremA_d

/-! ### What is proved towards Theorem A -/

/-- "(ii) ⇒ (i)", the part that does not depend on the list: if `H` is MTF on at least two
vertices, `m ≥ 1` and `m` satisfies the integer condition, then `H[m]` is MTF with `δ ≥ n/3`. -/
theorem condI_blowup {W : Type} [Fintype W] [Nontrivial W] {H : SimpleGraph W} (hH : IsMTF H)
    {m : W → ℕ} (hm : ∀ v, 0 < m v) (hadm : IntAdmissible H m) : CondI (blowup H m) :=
  ⟨blowup_isMTF hH m hm, (blowup_minDeg_iff H m hm).mpr hadm⟩

/-- Condition (i) is invariant under isomorphism. -/
theorem CondI.of_iso {V V' : Type} [Fintype V] [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') (h : CondI G') : CondI G := by
  refine ⟨⟨fun a b c h1 h2 h3 => h.1.1 (e a) (e b) (e c) (e.map_rel_iff.mpr h1)
    (e.map_rel_iff.mpr h2) (e.map_rel_iff.mpr h3), fun a b hne hna => ?_⟩, fun v => ?_⟩
  · obtain ⟨z, h1, h2⟩ := h.1.2 (e a) (e b) (fun e' => hne (e.injective e'))
      (fun h' => hna (e.map_rel_iff.mp h'))
    refine ⟨e.symm z, ?_, ?_⟩
    · exact e.map_rel_iff.mp (by simpa using h1)
    · exact e.map_rel_iff.mp (by simpa using h2)
  · have := h.2 (e v)
    rw [← wdeg_iso e (fun _ => (1 : ℕ)) v] at this
    rwa [Fintype.card_congr e.toEquiv]

/-- "(ii) ⇒ (i)" of Theorem A for every MTF graph `H` on at least two vertices; so the direction
"(ii) ⇒ (i)" of Theorem A is reduced to: *every listed graph is MTF* (proved here for strict
towers, `L1`–`L6`, `X16`, `F_r(0120)`, `F_r(01201)` with `r ≤ 3`, and small Andrásfai / Vega
graphs). -/
theorem condI_of_blowup_iso {V W : Type} [Fintype V] [Fintype W] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : IsMTF H) {m : W → ℕ} (hm : ∀ v, 0 < m v)
    (hadm : IntAdmissible H m) (e : G ≃g blowup H m) : CondI G :=
  (condI_blowup hH hm hadm).of_iso e

end ZoomN3
