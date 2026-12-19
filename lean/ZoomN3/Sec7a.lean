/-
Paper §5.3, first part: Lemma 7.1 (port order; paper Lemma 5.7).
In the files `Sec7*.lean` and `Theorem79.lean` the numbers 7.x are those of an earlier draft:
Lemma/Proposition/Theorem 7.x is paper 5.(x+6) (e.g. Theorem 7.9 = paper Theorem 5.15).
-/
import ZoomN3.Prop6
import ZoomN3.OrderLemma

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ZoomN3

open Classical

variable {V : Type} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

/-- `Q` is fat: it has an extra. -/
def FatFr (H : SimpleGraph V) (a u : Fin 3 → V) : Prop :=
  ∃ k y, (ACl H a u k y ∧ y ≠ a k) ∨ (UCl H a u k y ∧ y ≠ u k)

theorem fatFr_iff_not_strict : FatFr H a u ↔ ¬ StrictFr H a u := by
  unfold FatFr StrictFr
  constructor
  · rintro ⟨k, y, h | h⟩ hs
    · exact h.2 ((hs k y).1 h.1)
    · exact h.2 ((hs k y).2 h.1)
  · intro hs
    by_contra hcon
    apply hs
    intro k y
    constructor
    · intro h; by_contra hne; exact hcon ⟨k, y, Or.inl ⟨h, hne⟩⟩
    · intro h; by_contra hne; exact hcon ⟨k, y, Or.inr ⟨h, hne⟩⟩

/-- A fat frame of a twin-free MTF graph has adjacent extras `v ∈ X_k`, `x ∈ Y_k`. -/
theorem HexFr.fat_pair (hQ : HexFr H a u) (hc : CommonNbr H) (htw : TwinFree H)
    (hfat : FatFr H a u) :
    ∃ k v x, ACl H a u k v ∧ v ≠ a k ∧ UCl H a u k x ∧ x ≠ u k ∧ H.Adj v x := by
  obtain ⟨k, y, h | h⟩ := hfat
  · obtain ⟨⟨x, hx, vx⟩, -⟩ := hQ.E0 hc htw h.1 h.2
    exact ⟨k, y, x, h.1, h.2, hx, fun e => by rw [e] at vx; exact (h.1 k).2.mp vx rfl, vx⟩
  · obtain ⟨v, hv, hne⟩ := hQ.swap.E0' hc htw ⟨y, h⟩
    obtain ⟨⟨x, hx, vx⟩, -⟩ := hQ.E0 hc htw hv hne
    exact ⟨k, v, x, hv, hne, hx, fun e => by rw [e] at vx; exact (hv k).2.mp vx rfl, vx⟩

theorem fin3_cover : ∀ j k1 k2 k3 : Fin 3, k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 →
    j = k1 ∨ j = k2 ∨ j = k3 := by decide

/-- no vertex is adjacent to ports of three different classes -/
theorem HexFr.no_three (hQ : HexFr H a u) {k1 k2 k3 : Fin 3} {z1 z2 z3 y : V}
    (h1 : PCl H a u k1 z1) (h2 : PCl H a u k2 z2) (h3 : PCl H a u k3 z3)
    (n12 : k1 ≠ k2) (n13 : k1 ≠ k3) (n23 : k2 ≠ k3)
    (e1 : H.Adj y z1) (e2 : H.Adj y z2) (e3 : H.Adj y z3) : False := by
  rcases hQ.cls y with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · by_cases h : j = k1
    · subst h; exact hQ.PA h2 hj n12 e2.symm
    · exact hQ.PA h1 hj h e1.symm
  · by_cases h : j = k1
    · subst h; exact hQ.PU h2 hj n12 e2.symm
    · exact hQ.PU h1 hj h e1.symm
  · rcases fin3_cover j k1 k2 k3 n12 n13 n23 with rfl | rfl | rfl
    · exact hQ.PP hj h1 e1
    · exact hQ.PP hj h2 e2
    · exact hQ.PP hj h3 e3

theorem fin3_pick (cl : Fin 3 → Fin 3) (hinj : Function.Injective cl) (k : Fin 3) :
    ∃ m, ∀ m', m' ≠ m → cl m' ≠ k := by
  by_cases h : ∃ m, cl m = k
  · obtain ⟨m, rfl⟩ := h
    exact ⟨m, fun m' hm' e => hm' (hinj e)⟩
  · exact ⟨0, fun m' _ e => h ⟨m', e⟩⟩

/-- the port graph `W = H[P]` -/
abbrev PortT (H : SimpleGraph V) (a u : Fin 3 → V) : Type := {y : V // ∃ k, PCl H a u k y}

noncomputable def portCol (z : PortT H a u) : Fin 3 := z.2.choose

theorem portCol_spec (z : PortT H a u) : PCl H a u (portCol z) z.1 := z.2.choose_spec

theorem portCol_eq {z : PortT H a u} {k : Fin 3} (h : PCl H a u k z.1) : portCol z = k :=
  (portCol_spec z).idx h

/-- **Lemma 7.1 (port order).** In normal form, for a fat hexagon frame there is an injective
rank function `f` on the ports with `z ∼ z' ⇔ f z < f z'` for `z ∈ P_k`, `z' ∈ P_{k+1}`. -/
theorem HexFr.lemma_7_1 (hQ : HexFr H a u) (hn : NormalForm H) (hfat : FatFr H a u) :
    ∃ f : V → ℕ, (∀ k k' z z', PCl H a u k z → PCl H a u k' z' → f z = f z' → z = z') ∧
      ∀ k z z', PCl H a u k z → PCl H a u (k + 1) z' → (H.Adj z z' ↔ f z < f z') := by
  have hc := hn.2.1.2
  have htw := hn.1
  let W : SimpleGraph (PortT H a u) := H.comap Subtype.val
  have hmax : IsCMaximal W portCol := by
    refine ⟨fun x y z e1 e2 e3 => hQ.tf x.1 y.1 z.1 e1 e2 e3, ?_, ?_⟩
    · intro x y e hxy
      have := portCol_spec y
      rw [← hxy] at this
      exact hQ.PP (portCol_spec x) this e
    · intro x y e hxy
      have hne : x.1 ≠ y.1 := fun h => hxy (by rw [Subtype.ext h])
      obtain ⟨c, c1, c2⟩ := hc x.1 y.1 hne e
      obtain ⟨i, -, -, hi⟩ := hQ.P_common (portCol_spec x) (portCol_spec y) hxy c1 c2
      exact ⟨⟨c, i, hi⟩, c1, c2⟩
  have hno : ¬ ∃ h, IsRotatingHex W portCol h := by
    rintro ⟨h, hr⟩
    -- colours along the hexagon
    have hcl : portCol (h 0) = portCol (h 3) ∧ portCol (h 2) = portCol (h 5) ∧
        portCol (h 4) = portCol (h 1) ∧ portCol (h 0) ≠ portCol (h 2) ∧
        portCol (h 0) ≠ portCol (h 4) ∧ portCol (h 2) ≠ portCol (h 4) := by
      have b0 := (portCol (h 0)).2
      rcases hr.colour with hcol | hcol
      · have e1 := hcol 1; have e2 := hcol 2; have e3 := hcol 3; have e4 := hcol 4
        have e5 := hcol 5
        simp only [Fin.ext_iff, ne_eq]
        simp at e1 e2 e3 e4 e5
        omega
      · have e1 := hcol 1; have e2 := hcol 2; have e3 := hcol 3; have e4 := hcol 4
        have e5 := hcol 5
        simp only [Fin.ext_iff, ne_eq]
        simp at e1 e2 e3 e4 e5
        omega
    obtain ⟨c03, c25, c41, n02, n04, n24⟩ := hcl
    have adjW : ∀ i j, H.Adj (h i).1 (h j).1 ↔ hexAdj i j := fun i j => hr.adj i j
    have hQ1 := hexFr_of_walk hn (fun i => (h i).1)
      (fun i => (adjW _ _).mpr ((fin6_adj _ _).mp (Or.inl rfl)))
      (fun y ⟨e1, e2, e3⟩ => hQ.no_three (portCol_spec (h 0)) (portCol_spec (h 2))
        (portCol_spec (h 4)) n02 n04 n24 e1 e2 e3)
      (fun y ⟨e1, e2, e3⟩ => hQ.no_three (portCol_spec (h 1)) (portCol_spec (h 3))
        (portCol_spec (h 5)) (by rw [← c41, ← c03]; exact Ne.symm n04)
        (by rw [← c41, ← c25]; exact Ne.symm n24) (by rw [← c03, ← c25]; exact n02) e1 e2 e3)
    have hQ1' : HexFr H ![(h 0).1, (h 2).1, (h 4).1] ![(h 3).1, (h 5).1, (h 1).1] := by
      simpa using hQ1
    obtain ⟨k, v, x, hv, hvne, hx, hxne, vx⟩ := hQ.fat_pair hc htw hfat
    let cl : Fin 3 → Fin 3 := ![portCol (h 0), portCol (h 2), portCol (h 4)]
    have clinj : Function.Injective cl := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp [cl] at e <;> first | rfl | (exfalso; tauto)
    obtain ⟨m, hm⟩ := fin3_pick cl clinj k
    have hA : ∀ m' : Fin 3, PCl H a u (cl m') ((![(h 0).1, (h 2).1, (h 4).1] : Fin 3 → V) m') ∧
        PCl H a u (cl m') ((![(h 3).1, (h 5).1, (h 1).1] : Fin 3 → V) m') := by
      intro m'
      fin_cases m'
      · exact ⟨portCol_spec (h 0), by show PCl H a u (portCol (h 0)) _; rw [c03]; exact portCol_spec (h 3)⟩
      · exact ⟨portCol_spec (h 2), by show PCl H a u (portCol (h 2)) _; rw [c25]; exact portCol_spec (h 5)⟩
      · exact ⟨portCol_spec (h 4), by show PCl H a u (portCol (h 4)) _; rw [c41]; exact portCol_spec (h 1)⟩
    have pv := hQ1'.port_of_nonadj m v fun m' hm' =>
      ⟨fun e => hQ.PA (hA m').1 hv (Ne.symm (hm m' hm')) e.symm,
        fun e => hQ.PA (hA m').2 hv (Ne.symm (hm m' hm')) e.symm⟩
    have px := hQ1'.port_of_nonadj m x fun m' hm' =>
      ⟨fun e => hQ.PU (hA m').1 hx (Ne.symm (hm m' hm')) e.symm,
        fun e => hQ.PU (hA m').2 hx (Ne.symm (hm m' hm')) e.symm⟩
    exact hQ1'.PP pv px vx
  obtain ⟨f, finj, hf⟩ := lemma_4_1 (PortT H a u) W portCol hmax hno
  refine ⟨fun y => if h : ∃ k, PCl H a u k y then f ⟨y, h⟩ else 0, ?_, ?_⟩
  · intro k k' z z' hz hz' e
    have h1 : ∃ k, PCl H a u k z := ⟨k, hz⟩
    have h2 : ∃ k, PCl H a u k z' := ⟨k', hz'⟩
    simp only [dif_pos h1, dif_pos h2] at e
    exact congrArg Subtype.val (finj e)
  · intro k z z' hz hz'
    have h1 : ∃ k, PCl H a u k z := ⟨k, hz⟩
    have h2 : ∃ k, PCl H a u k z' := ⟨k + 1, hz'⟩
    simp only [dif_pos h1, dif_pos h2]
    have := hf ⟨z, h1⟩ ⟨z', h2⟩ (by rw [portCol_eq (z := ⟨z, h1⟩) hz, portCol_eq (z := ⟨z', h2⟩) hz'])
    exact this

end ZoomN3
