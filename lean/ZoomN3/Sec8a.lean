/-
Paper §6, part 1: a frame `c` of order 4 of a graph `H` in normal form.  By Fact 8.1 (`fact_8_1`)
the blow-up `F[c]` is one of the patterns `Rg i`; `vtx : Fin 12 → V` is the projection.  The
*type* of a vertex `y` is `T y = {x | y ∼ vtx x} ⊆ Fin 12` (in the paper: `S_y`, counted with
multiplicity `c`).  Lemma 8.2 (T), (N), (F) and Lemmas 8.3, 8.4, Corollary 8.5 (separators, the
hexagon `Q°`, modes).  Numbering of an earlier draft: Fact 8.1, Lemmas 8.2–8.4, Corollary 8.5 are
paper Fact 6.1, Lemmas 6.2–6.4, Corollary 6.5.
-/
import ZoomN3.C1Thm
import ZoomN3.HexStructure2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ZoomN3

open Finset Classical

section Setup
variable {V : Type} [Fintype V] {H : SimpleGraph V}

/-- the data of a frame of order 4 -/
structure F4Data (H : SimpleGraph V) where
  i : ℕ
  hi : i < 12
  vtx : Fin 12 → V
  adj : ∀ x y, H.Adj (vtx x) (vtx y) ↔ (Rg i).Adj x y
  deg : ∀ y, (univ.filter fun x => H.Adj y (vtx x)).card = 4

variable (D : F4Data H)

/-- the type of `y` -/
noncomputable def F4Data.T (y : V) : Finset (Fin 12) := univ.filter fun x => H.Adj y (D.vtx x)

theorem F4Data.mem_T {y : V} {x : Fin 12} : x ∈ D.T y ↔ H.Adj y (D.vtx x) := by
  simp [F4Data.T]

theorem F4Data.card_T (y : V) : (D.T y).card = 4 := D.deg y

theorem F4Data.mem_T_vtx {x x' : Fin 12} : x' ∈ D.T (D.vtx x) ↔ (Rg D.i).Adj x x' := by
  rw [D.mem_T, D.adj]

variable {D}

/-- Lemma 8.2 (T): a type is independent in the pattern. -/
theorem F4Data.T_indep (htf : TriFree H) {y : V} {x x' : Fin 12} (hx : x ∈ D.T y)
    (hx' : x' ∈ D.T y) : ¬ (Rg D.i).Adj x x' := fun h =>
  htf _ _ _ (D.mem_T.mp hx) ((D.adj x x').mpr h) (D.mem_T.mp hx')

/-- Lemma 8.2 (N) -/
theorem F4Data.nonadj_of_meet (htf : TriFree H) {y z : V} {x : Fin 12} (hy : x ∈ D.T y)
    (hz : x ∈ D.T z) : ¬ H.Adj y z := fun h =>
  htf _ _ _ h (D.mem_T.mp hz) (D.mem_T.mp hy)

theorem F4Data.disj_of_adj (htf : TriFree H) {y z : V} (h : H.Adj y z) : Disjoint (D.T y) (D.T z) :=
  Finset.disjoint_left.mpr fun _ hy hz => D.nonadj_of_meet htf hy hz h

/-- Lemma 8.2 (F) -/
theorem F4Data.common (hm : IsMTF H) {y z : V} (hne : y ≠ z) (hna : ¬ H.Adj y z)
    (hd : Disjoint (D.T y) (D.T z)) :
    ∃ w, H.Adj y w ∧ H.Adj z w ∧ D.T w = (D.T y ∪ D.T z)ᶜ := by
  obtain ⟨w, hyw, hzw⟩ := hm.2 y z hne hna
  refine ⟨w, hyw, hzw, ?_⟩
  have hsub : D.T w ⊆ (D.T y ∪ D.T z)ᶜ := by
    intro x hx
    simp only [mem_compl, mem_union, not_or]
    exact ⟨fun h => D.nonadj_of_meet hm.1 h hx hyw, fun h => D.nonadj_of_meet hm.1 h hx hzw⟩
  refine (Finset.eq_of_subset_of_card_le hsub ?_)
  rw [card_compl, card_union_of_disjoint hd, D.card_T, D.card_T, D.card_T]
  simp

/-- two vertices with the same projection are twins of the pattern -/
theorem F4Data.twins_of_eq {x x' : Fin 12} (h : D.vtx x = D.vtx x') (z : Fin 12) :
    (Rg D.i).Adj x z ↔ (Rg D.i).Adj x' z := by
  rw [← D.adj, ← D.adj, h]

end Setup

/-! ### Lemmas 8.3, 8.4 and Corollary 8.5 -/

section Modes
variable {V : Type} [Fintype V] {H : SimpleGraph V} {D : F4Data H}

/-- a split pair: twins `u ≠ u'` of the pattern with different projections -/
structure SplitPair (D : F4Data H) (u u' : Fin 12) : Prop where
  ne : D.vtx u ≠ D.vtx u'
  tw : ∀ z, (Rg D.i).Adj u z ↔ (Rg D.i).Adj u' z

/-- `S_0 = N(u)` -/
noncomputable def nbF (D : F4Data H) (u : Fin 12) : Finset (Fin 12) := D.T (D.vtx u)

/-- `G′ = F ∖ (S_0 ∪ {u, u'})` -/
noncomputable def Gp (D : F4Data H) (u u' : Fin 12) : Finset (Fin 12) :=
  (nbF D u ∪ {u, u'})ᶜ

variable {u u' : Fin 12} (sp : SplitPair D u u')
include sp

theorem SplitPair.uu' : u ≠ u' := fun e => sp.ne (by rw [e])

theorem SplitPair.nadj : ¬ H.Adj (D.vtx u) (D.vtx u') := by
  rw [D.adj]
  intro h
  have := (sp.tw u').mp h
  exact (Rg D.i).loopless.irrefl _ this

theorem SplitPair.nb_eq : nbF D u' = nbF D u := by
  ext x; simp only [nbF, D.mem_T_vtx]; exact (sp.tw x).symm

theorem SplitPair.u_nb : u ∉ nbF D u := by
  simp only [nbF, D.mem_T_vtx]; exact (Rg D.i).loopless.irrefl _

theorem SplitPair.u'_nb : u' ∉ nbF D u := by
  rw [← sp.nb_eq]; simp only [nbF, D.mem_T_vtx]; exact (Rg D.i).loopless.irrefl _

theorem SplitPair.card_Gp : (Gp D u u').card = 6 := by
  rw [Gp, card_compl, card_union_of_disjoint]
  · rw [card_pair sp.uu']; simp [nbF, D.card_T]
  · rw [disjoint_insert_right, disjoint_singleton_right]; exact ⟨sp.u_nb, sp.u'_nb⟩

/-- the shape of a type that contains `u` but not `u'` -/
theorem SplitPair.shape (hm : IsMTF H) {a : V} (hu : u ∈ D.T a) (hu' : u' ∉ D.T a) :
    D.T a = insert u (D.T a ∩ Gp D u u') ∧ (D.T a ∩ Gp D u u').card = 3 := by
  have hS0 : Disjoint (D.T a) (nbF D u) := by
    refine disjoint_left.mpr fun x hx hx0 => ?_
    rw [nbF, D.mem_T_vtx] at hx0
    exact D.T_indep hm.1 hu hx hx0
  have e : D.T a = insert u (D.T a ∩ Gp D u u') := by
    ext x
    simp only [mem_insert, mem_inter, Gp, mem_compl, mem_union, mem_insert, mem_singleton, not_or]
    constructor
    · intro hx
      by_cases h : x = u
      · exact Or.inl h
      · exact Or.inr ⟨hx, disjoint_left.mp hS0 hx, h, fun h' => hu' (h' ▸ hx)⟩
    · rintro (rfl | ⟨hx, -⟩) <;> assumption
  refine ⟨e, ?_⟩
  have := D.card_T a
  rw [e, card_insert_of_notMem] at this
  · omega
  · simp [Gp]

/-- **Lemma 8.3**: the partner `b` of a vertex `a` that sees `u` but not `u'`. -/
theorem SplitPair.partner (hm : IsMTF H) {a : V} (hu : u ∈ D.T a) (hu' : u' ∉ D.T a) :
    ∃ b, H.Adj a b ∧ D.T b = insert u' (Gp D u u' \ D.T a) := by
  have hna : ¬ H.Adj a (D.vtx u') := fun h => hu' (D.mem_T.mpr h)
  have hne : a ≠ D.vtx u' := by
    rintro rfl
    exact sp.nadj (D.mem_T.mp hu).symm
  have hd : Disjoint (D.T a) (D.T (D.vtx u')) := by
    refine disjoint_left.mpr fun x hx hx0 => ?_
    have : x ∈ nbF D u := by rw [← sp.nb_eq]; exact hx0
    rw [nbF, D.mem_T_vtx] at this
    exact D.T_indep hm.1 hu hx this
  obtain ⟨b, hab, hub, hT⟩ := D.common hm hne hna hd
  refine ⟨b, hab, ?_⟩
  rw [hT]
  ext x
  have h0 : D.T (D.vtx u') = nbF D u := sp.nb_eq
  rw [h0]
  simp only [mem_compl, mem_union, mem_insert, mem_sdiff, Gp, mem_singleton, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : x = u'
    · exact Or.inl hx
    · refine Or.inr ⟨⟨h2, fun e => h1 (e ▸ hu), hx⟩, h1⟩
  · rintro (rfl | ⟨⟨h2, h3, h4⟩, h1⟩)
    · exact ⟨hu', sp.u'_nb⟩
    · exact ⟨h1, h2⟩

/-- the roles of `u` and `u'` can be exchanged -/
theorem SplitPair.symm : SplitPair D u' u := ⟨Ne.symm sp.ne, fun z => (sp.tw z).symm⟩

theorem SplitPair.Gp_comm : Gp D u' u = Gp D u u' := by
  rw [Gp, Gp, sp.nb_eq, pair_comm]

theorem SplitPair.u_Gp : u ∉ Gp D u u' := by simp [Gp]
theorem SplitPair.u'_Gp : u' ∉ Gp D u u' := by simp [Gp]

/-- **Lemma 8.4**: the hexagon `u a b u' a* b*` is a hexagon frame when `X ∩ X* ≠ ∅`. -/
theorem SplitPair.hexQ (hn : NormalForm H) {a b a' b' : V} {X X' : Finset (Fin 12)}
    (hX : X ⊆ Gp D u u') (hX' : X' ⊆ Gp D u u') (cX : X.card = 3) (cX' : X'.card = 3)
    (ha : D.T a = insert u X) (hb : D.T b = insert u' (Gp D u u' \ X))
    (ha' : D.T a' = insert u' X') (hb' : D.T b' = insert u (Gp D u u' \ X'))
    (hab : H.Adj a b) (hab' : H.Adj a' b') (hmeet : (X ∩ X').Nonempty) :
    IsHexFrame H ![D.vtx u, a, b, D.vtx u', a', b'] := by
  have hm := hn.2.1
  have htf := hm.1
  have inT : ∀ {y x}, x ∈ D.T y → H.Adj y (D.vtx x) := fun h => D.mem_T.mp h
  have e1 : H.Adj (D.vtx u) a := (inT (by rw [ha]; exact mem_insert_self _ _)).symm
  have e3 : H.Adj b (D.vtx u') := inT (by rw [hb]; exact mem_insert_self _ _)
  have e4 : H.Adj (D.vtx u') a' := (inT (by rw [ha']; exact mem_insert_self _ _)).symm
  have e6 : H.Adj b' (D.vtx u) := inT (by rw [hb']; exact mem_insert_self _ _)
  have cG := sp.card_Gp
  refine isHexFrame_of_walk hn _ (fun i => ?_) (fun y => ?_) (fun y => ?_)
  · fin_cases i
    · exact e1
    · exact hab
    · exact e3
    · exact e4
    · exact hab'
    · exact e6
  · -- `y` sees `u`, `b`, `a'`
    rintro ⟨h0, h2, h4⟩
    simp only [Matrix.cons_val] at h0 h2 h4
    have hu : u ∈ D.T y := D.mem_T.mpr h0
    have hu' : u' ∉ D.T y := fun h => htf _ _ _ h2 e3 (D.mem_T.mp h)
    obtain ⟨eY, cY⟩ := sp.shape hm hu hu'
    set Y := D.T y ∩ Gp D u u'
    have dyb := D.disj_of_adj htf h2
    have dya := D.disj_of_adj htf h4
    have hYX : Y ⊆ X := by
      intro x hx
      by_contra hn'
      have hxG : x ∈ Gp D u u' := (mem_inter.mp hx).2
      exact disjoint_left.mp dyb (mem_inter.mp hx).1 (by rw [hb]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxG, hn'⟩))
    have : Y = X := eq_of_subset_of_card_le hYX (by omega)
    obtain ⟨x, hx⟩ := hmeet
    have hxY : x ∈ Y := this ▸ (mem_inter.mp hx).1
    exact disjoint_left.mp dya (mem_inter.mp hxY).1
      (by rw [ha']; exact mem_insert_of_mem (mem_inter.mp hx).2)
  · -- `y` sees `a`, `u'`, `b'`
    rintro ⟨h1, h3, h5⟩
    simp only [Matrix.cons_val] at h1 h3 h5
    have hu' : u' ∈ D.T y := D.mem_T.mpr h3
    have hu : u ∉ D.T y := fun h => htf _ _ _ h1 e1.symm (D.mem_T.mp h)
    obtain ⟨eY, cY⟩ := sp.symm.shape hm hu' hu
    rw [sp.Gp_comm] at eY cY
    set Y := D.T y ∩ Gp D u u'
    have dya := D.disj_of_adj htf h1
    have dyb := D.disj_of_adj htf h5
    have cGX : (Gp D u u' \ X).card = 3 := by rw [card_sdiff_of_subset hX]; omega
    have hY : Y ⊆ Gp D u u' \ X := by
      intro x hx
      refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxX => ?_⟩
      exact disjoint_left.mp dya (mem_inter.mp hx).1 (by rw [ha]; exact mem_insert_of_mem hxX)
    have eY' : Y = Gp D u u' \ X := eq_of_subset_of_card_le hY (by omega)
    have hYX' : Gp D u u' \ X ⊆ X' := by
      intro x hx
      by_contra hn'
      have hxY : x ∈ Y := eY' ▸ hx
      exact disjoint_left.mp dyb (mem_inter.mp hxY).1
        (by rw [hb']; exact mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hn'⟩))
    have : Gp D u u' \ X = X' := eq_of_subset_of_card_le hYX' (by omega)
    obtain ⟨x, hx⟩ := hmeet
    have := this ▸ (mem_inter.mp hx).2
    exact (mem_sdiff.mp this).2 (mem_inter.mp hx).1

/-- **Corollary 8.5 (modes)** -/
theorem SplitPair.mode (hn : NormalForm H) (hno : ¬ ∃ h, IsHexFrame H h) :
    ∃ X ⊆ Gp D u u', X.card = 3 ∧ (∃ a, D.T a = insert u X) ∧
      (∃ b, D.T b = insert u' (Gp D u u' \ X)) ∧
      ∀ y, (u ∈ D.T y → u' ∉ D.T y → D.T y = insert u X) ∧
        (u' ∈ D.T y → u ∉ D.T y → D.T y = insert u' (Gp D u u' \ X)) := by
  have hm := hn.2.1
  have cG := sp.card_Gp
  have sdG : ∀ a, Gp D u u' \ (D.T a ∩ Gp D u u') = Gp D u u' \ D.T a := fun a => by
    ext x; simp only [mem_sdiff, mem_inter]; tauto
  -- a vertex seeing `u` and not `u'`
  have ha0 : ∃ a, u ∈ D.T a ∧ u' ∉ D.T a := by
    have : ¬ Twins H (D.vtx u) (D.vtx u') := fun h => sp.ne (hn.1 _ _ h)
    simp only [Twins, not_forall] at this
    obtain ⟨z, hz⟩ := this
    by_cases h1 : H.Adj (D.vtx u) z
    · have h2 : ¬ H.Adj (D.vtx u') z := fun h => hz ⟨fun _ => h, fun _ => h1⟩
      exact ⟨z, D.mem_T.mpr h1.symm, fun h => h2 (D.mem_T.mp h).symm⟩
    · have h2 : H.Adj (D.vtx u') z := by
        by_contra h2; exact hz ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      obtain ⟨b, -, hb⟩ := sp.symm.partner hm (a := z) (D.mem_T.mpr h2.symm)
        (fun h => h1 (D.mem_T.mp h).symm)
      refine ⟨b, by rw [hb]; exact mem_insert_self _ _, ?_⟩
      rw [hb, sp.Gp_comm]
      simp only [mem_insert, mem_sdiff, not_or]
      exact ⟨Ne.symm sp.uu', fun h => sp.u'_Gp h.1⟩
  obtain ⟨a0, hu0, hu0'⟩ := ha0
  obtain ⟨e0, c0⟩ := sp.shape hm hu0 hu0'
  set X := D.T a0 ∩ Gp D u u' with hXdef
  have hXG : X ⊆ Gp D u u' := inter_subset_right
  obtain ⟨b0, hab0, hb0⟩ := sp.partner hm hu0 hu0'
  rw [← sdG a0] at hb0
  have cGX : (Gp D u u' \ X).card = 3 := by rw [card_sdiff_of_subset hXG]; omega
  -- types containing `u'` but not `u`
  have part2 : ∀ y, u' ∈ D.T y → u ∉ D.T y → D.T y = insert u' (Gp D u u' \ X) := by
    intro y hy hy'
    obtain ⟨eY, cY⟩ := sp.symm.shape hm hy hy'
    rw [sp.Gp_comm] at eY cY
    obtain ⟨b', hyb', hb'⟩ := sp.symm.partner hm hy hy'
    rw [sp.Gp_comm, ← sdG y] at hb'
    have hdis : ¬ (X ∩ (D.T y ∩ Gp D u u')).Nonempty := fun hne =>
      hno ⟨_, sp.hexQ hn hXG inter_subset_right c0 cY e0 hb0 eY hb' hab0 hyb' hne⟩
    rw [not_nonempty_iff_eq_empty] at hdis
    have hsub : D.T y ∩ Gp D u u' ⊆ Gp D u u' \ X := by
      intro x hx
      refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxX => ?_⟩
      have : x ∈ X ∩ (D.T y ∩ Gp D u u') := mem_inter.mpr ⟨hxX, hx⟩
      rw [hdis] at this; simp at this
    rw [eY, eq_of_subset_of_card_le hsub (by omega)]
  refine ⟨X, hXG, c0, ⟨a0, e0⟩, ⟨b0, hb0⟩, fun y => ⟨fun hy hy' => ?_, part2 y⟩⟩
  -- types containing `u` but not `u'`
  obtain ⟨eY, cY⟩ := sp.shape hm hy hy'
  obtain ⟨b2, hyb2, hb2⟩ := sp.partner hm hy hy'
  rw [← sdG y] at hb2
  have hb0u' : u' ∈ D.T b0 := by rw [hb0]; exact mem_insert_self _ _
  have hb0u : u ∉ D.T b0 := by
    rw [hb0]; simp only [mem_insert, mem_sdiff, not_or]; exact ⟨sp.uu', fun h => sp.u_Gp h.1⟩
  obtain ⟨b0', hb0b0', hb0'⟩ := sp.symm.partner hm hb0u' hb0u
  rw [sp.Gp_comm] at hb0'
  have e1 : Gp D u u' \ D.T b0 = X := by
    rw [hb0]; ext x
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨h1, h2, h3⟩; by_contra h; exact h3 ⟨h1, h⟩
    · intro hx; exact ⟨hXG hx, fun e => sp.u'_Gp (e ▸ hXG hx), fun h => h.2 hx⟩
  rw [e1] at hb0'
  have e2 : Gp D u u' \ (Gp D u u' \ X) = X := _root_.sdiff_sdiff_eq_self hXG
  rw [← e2] at hb0'
  have hdis : ¬ ((D.T y ∩ Gp D u u') ∩ (Gp D u u' \ X)).Nonempty := fun hne =>
    hno ⟨_, sp.hexQ hn inter_subset_right sdiff_subset cY cGX eY hb2 hb0 hb0' hyb2 hb0b0' hne⟩
  rw [not_nonempty_iff_eq_empty] at hdis
  have hsub : D.T y ∩ Gp D u u' ⊆ X := by
    intro x hx
    by_contra hxX
    have : x ∈ (D.T y ∩ Gp D u u') ∩ (Gp D u u' \ X) :=
      mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxX⟩⟩
    rw [hdis] at this; simp at this
  rw [eY, eq_of_subset_of_card_le hsub (by omega)]

end Modes

end ZoomN3
