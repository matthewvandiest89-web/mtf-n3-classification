/-
Copies of Vega graphs (on names, `VVal`/`VA` of `Vega.lean`), and **Lemma G** (paper
Lemma 7.3, proved in Appendix A.3; [LPR, Lemma 3.1]): if `H` is MTF with `D_3` and has an induced
6-cycle, then `H` contains a copy of the Grötzsch graph `Υ_2^{11}`.

A *copy* is an edge-preserving map on names (`VHom`).  Because `H` is triangle-free and the Vega
graph is MTF and twin-free, such a map is automatically induced and injective (`VHom.adj_iff`,
`VHom.inj`).
-/
import ZoomN3.Labels
import ZoomN3.Vega4

namespace ZoomN3

variable {V : Type} {H : SimpleGraph V}

/-- an edge-preserving map from `Υ_i^{μν}` (on names) to `H` -/
def VHom (H : SimpleGraph V) (i : ℕ) (μ ν : Bool) (f : ℕ → V) : Prop :=
  ∀ p q, VVal i μ ν p → VVal i μ ν q → VA i p q → H.Adj (f p) (f q)

theorem VHom.adj_iff {i : ℕ} {μ ν : Bool} {f : ℕ → V} (h : VHom H i μ ν f) (htf : TriFree H)
    (hi : 2 ≤ i) {p q : ℕ} (hp : VVal i μ ν p) (hq : VVal i μ ν q) :
    H.Adj (f p) (f q) ↔ VA i p q := by
  refine ⟨fun hadj => ?_, h p q hp hq⟩
  by_contra hn
  by_cases hpq : p = q
  · subst hpq; exact H.loopless.irrefl _ hadj
  obtain ⟨z, hz, h1, h2⟩ := V_common i μ ν hi p q hp hq hpq hn
  exact htf _ _ _ hadj (h q z hq hz h2) (h p z hp hz h1)

theorem VHom.inj {i : ℕ} {μ ν : Bool} {f : ℕ → V} (h : VHom H i μ ν f) (htf : TriFree H)
    (hi : 2 ≤ i) {p q : ℕ} (hp : VVal i μ ν p) (hq : VVal i μ ν q) (he : f p = f q) : p = q :=
  V_twin i μ ν hi p q hp hq fun z hz => by
    rw [← h.adj_iff htf hi hp hz, ← h.adj_iff htf hi hq hz, he]

/-! ### Lemma G -/

section LemmaG
variable (htf : TriFree H)
include htf

/-- the final step: the eleven vertices and the map onto the names of `Υ_2^{11}`
(`a = 5, v = 6, c = 7, u = 8, b = 9, w = 10, x = 11`; `Γ = {0, 1, 2, 4}`) -/
theorem lemmaG_core3 {h : Fin 6 → V} (hh : ∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j) {x c0 c1 c2 q : V}
    (hx0 : H.Adj x (h 0)) (hx2 : H.Adj x (h 2)) (hx4 : H.Adj x (h 4))
    (h00 : H.Adj c0 (h 0)) (h03 : H.Adj c0 (h 3)) (h12 : H.Adj c1 (h 2)) (h15 : H.Adj c1 (h 5))
    (h24 : H.Adj c2 (h 4)) (h21 : H.Adj c2 (h 1)) (h01 : H.Adj c0 c1) (h02 : H.Adj c0 c2)
    (hq2 : H.Adj q (h 2)) (hq5 : H.Adj q (h 5)) (hqc : H.Adj q c2) :
    ∃ f : ℕ → V, VHom H 2 true true f := by
  let f : ℕ → V := fun p => [q, c1, c2, x, c0, h 2, h 1, h 0, h 5, h 4, h 3, x].getD p x
  refine ⟨f, fun p r hp hr hpr => ?_⟩
  have E : ∀ i j : Fin 6, hexAdj i j → H.Adj (h i) (h j) := fun i j e => (hh i j).mpr e
  have hp13 : p < 13 := hp.1
  have hr13 : r < 13 := hr.1
  have hp3 : p ≠ 3 := fun e => hp.2.2 ⟨rfl, e⟩
  have hr3 : r ≠ 3 := fun e => hr.2.2 ⟨rfl, e⟩
  have hp12 : p ≠ 12 := fun e => hp.2.1 ⟨rfl, e⟩
  have hr12 : r ≠ 12 := fun e => hr.2.1 ⟨rfl, e⟩
  interval_cases p <;> interval_cases r <;> simp only [f, List.getD_cons_succ, List.getD_cons_zero] <;>
    first
    | exact absurd rfl hp3 | exact absurd rfl hr3 | exact absurd rfl hp12 | exact absurd rfl hr12
    | exact absurd hpr (by unfold VA V1; omega)
    | assumption | exact SimpleGraph.Adj.symm ‹_›
    | exact E _ _ (by decide)

theorem lemmaG_core2 {h : Fin 6 → V} (hh : ∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j)
    (hD : PropD H 2) {x c0 c1 c2 : V}
    (hx0 : H.Adj x (h 0)) (hx2 : H.Adj x (h 2)) (hx4 : H.Adj x (h 4))
    (h00 : H.Adj c0 (h 0)) (h03 : H.Adj c0 (h 3)) (h12 : H.Adj c1 (h 2)) (h15 : H.Adj c1 (h 5))
    (h24 : H.Adj c2 (h 4)) (h21 : H.Adj c2 (h 1)) (h01 : H.Adj c0 c1) (h02 : H.Adj c0 c2) :
    ∃ f : ℕ → V, VHom H 2 true true f := by
  have E : ∀ i j : Fin 6, hexAdj i j → H.Adj (h i) (h j) := fun i j e => (hh i j).mpr e
  -- the hexagon `a_1 c_1 u_1 a_2 c_2 u_2`
  let y : ℕ → V := fun p => [h 2, c1, h 5, h 4, c2, h 1].getD p x
  obtain ⟨q, T, hT, hq⟩ := dm_labels hD (by norm_num) htf y
    (Kof [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)])
    (fun i j => Kof_sound (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, y,
        List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨h12.symm, h15, E 5 4 (by decide), h24.symm, h21, E 1 2 (by decide)⟩))
    [[0, 2, 4], [1, 3, 5]] (by decide +kernel)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, y,
      List.getD_cons_succ, List.getD_cons_zero] at hq
    exact lemmaG_core3 htf hh hx0 hx2 hx4 h00 h03 h12 h15 h24 h21 h01 h02 hq.1 hq.2.1 hq.2.2
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, y,
      List.getD_cons_succ, List.getD_cons_zero] at hq
    -- reflect: `1 ↔ 2`
    let h' : Fin 6 → V := fun i => h (-i)
    have hh' : ∀ i j, H.Adj (h' i) (h' j) ↔ hexAdj i j := fun i j => by
      rw [hh]; revert i j; decide
    exact lemmaG_core3 htf (h := h') hh' hx0 hx4 hx2 h00 h03 h24 h21 h12 h15 h02 h01
      hq.2.1 hq.2.2 hq.1

theorem hex_ne {h : Fin 6 → V} (hh : ∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j) (i : Fin 6) :
    h i ≠ h (i + 3) := fun e => by
  have key : hexAdj i (i + 1) ∧ ¬ hexAdj (i + 3) (i + 1) :=
    (by decide : ∀ i : Fin 6, hexAdj i (i + 1) ∧ ¬ hexAdj (i + 3) (i + 1)) i
  have := (hh i (i + 1)).mpr key.1
  rw [e, hh] at this
  exact key.2 this

theorem lemmaG_core1 (hcn : CommonNbr H) {h : Fin 6 → V}
    (hh : ∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j)
    (hD : PropD H 3) {x : V} (hx0 : H.Adj x (h 0)) (hx2 : H.Adj x (h 2)) (hx4 : H.Adj x (h 4)) :
    ∃ f : ℕ → V, VHom H 2 true true f := by
  have hD2 : PropD H 2 := fun m h1 h2 => hD m h1 (by omega)
  have E : ∀ i j : Fin 6, hexAdj i j → H.Adj (h i) (h j) := fun i j e => (hh i j).mpr e
  have N : ∀ i : Fin 6, ∃ c, H.Adj (h i) c ∧ H.Adj (h (i + 3)) c := fun i =>
    hcn _ _ (hex_ne htf hh i) (by rw [hh]; revert i; decide)
  obtain ⟨p0, h00, h03⟩ := N 0
  obtain ⟨p1, h12, h15⟩ := N 2
  obtain ⟨p2, h24, h21⟩ := N 4
  let y : ℕ → V := fun p => [h 0, h 1, h 2, h 3, h 4, h 5, p0, p1, p2].getD p x
  obtain ⟨t, T, hT, ht⟩ := dm_labels hD (by norm_num) htf y
    (Kof [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (6, 0), (6, 3), (7, 2), (7, 5),
      (8, 4), (8, 1)])
    (fun i j => Kof_sound (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, y,
        List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨E 0 1 (by decide), E 1 2 (by decide), E 2 3 (by decide), E 3 4 (by decide),
        E 4 5 (by decide), E 5 0 (by decide), h00.symm, h03.symm, h12.symm, h15.symm,
        h24.symm, h21.symm⟩))
    [[0, 3, 7, 8], [2, 5, 8, 6], [4, 1, 6, 7]] (by decide +kernel)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, y,
      List.getD_cons_succ, List.getD_cons_zero] at ht
  · exact lemmaG_core2 htf hh hD2 hx0 hx2 hx4 ht.1 ht.2.1 h12.symm h15.symm h24.symm h21.symm
      ht.2.2.1 ht.2.2.2
  · -- rotate by 2
    let h' : Fin 6 → V := fun i => h (i + 2)
    have hh' : ∀ i j, H.Adj (h' i) (h' j) ↔ hexAdj i j := fun i j => by
      rw [hh]; revert i j; decide
    exact lemmaG_core2 htf (h := h') hh' hD2 hx2 hx4 hx0 ht.1 ht.2.1 h24.symm h21.symm
      h00.symm h03.symm ht.2.2.1 ht.2.2.2
  · let h' : Fin 6 → V := fun i => h (i + 4)
    have hh' : ∀ i j, H.Adj (h' i) (h' j) ↔ hexAdj i j := fun i j => by
      rw [hh]; revert i j; decide
    exact lemmaG_core2 htf (h := h') hh' hD2 hx4 hx0 hx2 ht.1 ht.2.1 h00.symm h03.symm
      h12.symm h15.symm ht.2.2.1 ht.2.2.2

/-- **Lemma G** ([LPR, Lemma 3.1]): MTF + `D_3` + an induced hexagon give a copy of the Grötzsch
graph `Υ_2^{11}`. -/
theorem lemmaG (hcn : CommonNbr H) (hD : PropD H 3) (hhex : HasInducedHexagon H) :
    ∃ f : ℕ → V, VHom H 2 true true f := by
  obtain ⟨h, hh⟩ := hhex
  have hD2 : PropD H 2 := fun m h1 h2 => hD m h1 (by omega)
  have E : ∀ i j : Fin 6, hexAdj i j → H.Adj (h i) (h j) := fun i j e => (hh i j).mpr e
  let y : ℕ → V := fun p => [h 0, h 1, h 2, h 3, h 4, h 5].getD p (h 0)
  obtain ⟨x, T, hT, hx⟩ := dm_labels hD2 (by norm_num) htf y
    (Kof [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)])
    (fun i j => Kof_sound (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, y,
        List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨E 0 1 (by decide), E 1 2 (by decide), E 2 3 (by decide), E 3 4 (by decide),
        E 4 5 (by decide), E 5 0 (by decide)⟩))
    [[0, 2, 4], [1, 3, 5]] (by decide +kernel)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, y,
      List.getD_cons_succ, List.getD_cons_zero] at hx
  · exact lemmaG_core1 htf hcn hh hD hx.1 hx.2.1 hx.2.2
  · let h' : Fin 6 → V := fun i => h (i + 1)
    have hh' : ∀ i j, H.Adj (h' i) (h' j) ↔ hexAdj i j := fun i j => by
      rw [hh]; revert i j; decide
    exact lemmaG_core1 htf hcn hh' hD hx.1 hx.2.1 hx.2.2

end LemmaG

end ZoomN3
