/-
Paper §5.1: the structure around a hexagon frame.

A hexagon frame is recorded as two triples `a u : Fin 3 → V` (`a k`, `u k` antipodal,
`a k ∼ u l ↔ k ≠ l`) such that every vertex lies in one of the nine classes
`ACl k` (= Ā_k), `UCl k` (= Ū_k), `PCl k` (= P_k, the ports).  `HexFr H a u` is symmetric under
exchanging `a` and `u` (`HexFr.swap`), which gives "all statements hold with the roles of 𝔸 and 𝕌
exchanged" for free.

Contents: Lemma 5.1 (F1–F3), Lemma 5.2 (F4, E1–E3, E0, E0′, P), Lemma 5.3 (colourings).
-/
import ZoomN3.Hex2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ZoomN3

section Classes
variable {V : Type*} (H : SimpleGraph V) (a u : Fin 3 → V)

/-- `Ā_k`: the vertices whose neighbours on `Q` are `u_l, u_l'` (`{k,l,l'} = {1,2,3}`). -/
def ACl (k : Fin 3) (y : V) : Prop := ∀ l, ¬ H.Adj y (a l) ∧ (H.Adj y (u l) ↔ l ≠ k)

/-- `Ū_k`: the vertices whose neighbours on `Q` are `a_l, a_l'`. -/
def UCl (k : Fin 3) (y : V) : Prop := ∀ l, ¬ H.Adj y (u l) ∧ (H.Adj y (a l) ↔ l ≠ k)

/-- `P_k`, the ports of class `k`: the vertices whose neighbours on `Q` are `a_k, u_k`. -/
def PCl (k : Fin 3) (y : V) : Prop := ∀ l, (H.Adj y (a l) ↔ l = k) ∧ (H.Adj y (u l) ↔ l = k)

/-- `Q = a_1 u_3 a_2 u_1 a_3 u_2` is a hexagon frame of the triangle-free graph `H`
(setting of §5–§7; (F1) is the field `cls` together with the disjointness lemmas below). -/
structure HexFr : Prop where
  tf : TriFree H
  au : ∀ k l, H.Adj (a k) (u l) ↔ k ≠ l
  aa : ∀ k l, ¬ H.Adj (a k) (a l)
  uu : ∀ k l, ¬ H.Adj (u k) (u l)
  cls : ∀ y, (∃ k, ACl H a u k y) ∨ (∃ k, UCl H a u k y) ∨ (∃ k, PCl H a u k y)

theorem PCl_swap (k : Fin 3) (y : V) : PCl H u a k y ↔ PCl H a u k y :=
  forall_congr' fun _ => and_comm

variable {H a u}

theorem HexFr.swap (hQ : HexFr H a u) : HexFr H u a :=
  ⟨hQ.tf, fun k l => by rw [SimpleGraph.adj_comm, hQ.au, ne_comm], hQ.uu, hQ.aa, fun y => by
    rcases hQ.cls y with h | h | ⟨k, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨k, (PCl_swap H a u k y).mpr h⟩)⟩

variable {k j : Fin 3} {y y' v x z : V}

theorem fin3_ne : ∀ k : Fin 3, ∃ l, l ≠ k := by decide
theorem fin3_other : ∀ j k : Fin 3, ∃ i, i ≠ j ∧ i ≠ k := by decide

/-! ### (F1): the classes are disjoint -/

theorem ACl.idx (h : ACl H a u k y) (h' : ACl H a u j y) : k = j := by
  by_contra hne
  exact ((h' j).2.mp ((h j).2.mpr fun e => hne e.symm)) rfl

theorem UCl.idx (h : UCl H a u k y) (h' : UCl H a u j y) : k = j :=
  ACl.idx (H := H) (a := u) (u := a) h h'

theorem PCl.idx (h : PCl H a u k y) (h' : PCl H a u j y) : k = j :=
  (h' k).1.mp ((h k).1.mpr rfl)

theorem ACl.not_UCl (h : ACl H a u k y) (h' : UCl H a u j y) : False := by
  obtain ⟨l, hl⟩ := fin3_ne k
  exact (h' l).1 ((h l).2.mpr hl)

theorem ACl.not_PCl (h : ACl H a u k y) (h' : PCl H a u j y) : False :=
  (h j).1 ((h' j).1.mpr rfl)

theorem UCl.not_PCl (h : UCl H a u k y) (h' : PCl H a u j y) : False :=
  (h j).1 ((h' j).2.mpr rfl)

theorem HexFr.a_mem (hQ : HexFr H a u) (k : Fin 3) : ACl H a u k (a k) :=
  fun l => ⟨hQ.aa k l, (hQ.au k l).trans ne_comm⟩

theorem HexFr.u_mem (hQ : HexFr H a u) (k : Fin 3) : UCl H a u k (u k) :=
  hQ.swap.a_mem k

/-! ### Lemma 5.1 (F2), (F3) -/

theorem HexFr.AA (hQ : HexFr H a u) (h : ACl H a u k y) (h' : ACl H a u j y') : ¬ H.Adj y y' := by
  obtain ⟨i, hi, hi'⟩ := fin3_other k j
  intro e
  exact hQ.tf y y' (u i) e ((h' i).2.mpr hi') ((h i).2.mpr hi)

theorem HexFr.UU (hQ : HexFr H a u) (h : UCl H a u k y) (h' : UCl H a u j y') : ¬ H.Adj y y' :=
  hQ.swap.AA h h'

theorem HexFr.PP (hQ : HexFr H a u) (h : PCl H a u k y) (h' : PCl H a u k y') : ¬ H.Adj y y' :=
  fun e => hQ.tf y y' (a k) e ((h' k).1.mpr rfl) ((h k).1.mpr rfl)

theorem HexFr.PA (hQ : HexFr H a u) (h : PCl H a u k y) (h' : ACl H a u j v) (hne : j ≠ k) :
    ¬ H.Adj y v :=
  fun e => hQ.tf y v (u k) e ((h' k).2.mpr hne.symm) ((h k).2.mpr rfl)

theorem HexFr.PU (hQ : HexFr H a u) (h : PCl H a u k y) (h' : UCl H a u j x) (hne : j ≠ k) :
    ¬ H.Adj y x :=
  hQ.swap.PA ((PCl_swap H a u k y).mpr h) h' hne

/-- neighbours of a vertex of `Ā_k` lie in `𝕌 ∪ P_k` -/
theorem HexFr.nbrA (hQ : HexFr H a u) (h : ACl H a u k v) (e : H.Adj v y) :
    (∃ l, UCl H a u l y) ∨ PCl H a u k y := by
  rcases hQ.cls y with ⟨j, hj⟩ | hU | ⟨j, hj⟩
  · exact absurd e (hQ.AA h hj)
  · exact Or.inl hU
  · by_cases hjk : k = j
    · subst hjk; exact Or.inr hj
    · exact absurd e.symm (hQ.PA hj h hjk)

theorem HexFr.nbrU (hQ : HexFr H a u) (h : UCl H a u k x) (e : H.Adj x y) :
    (∃ l, ACl H a u l y) ∨ PCl H a u k y := by
  rcases hQ.swap.nbrA h e with h | h
  · exact Or.inl h
  · exact Or.inr ((PCl_swap H a u k y).mp h)

/-- neighbours of a port of class `k` lie in `Ā_k ∪ Ū_k` or in another port class -/
theorem HexFr.nbrP (hQ : HexFr H a u) (h : PCl H a u k z) (e : H.Adj z y) :
    ACl H a u k y ∨ UCl H a u k y ∨ ∃ j, j ≠ k ∧ PCl H a u j y := by
  rcases hQ.cls y with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · by_cases hjk : j = k
    · subst hjk; exact Or.inl hj
    · exact absurd e (hQ.PA h hj hjk)
  · by_cases hjk : j = k
    · subst hjk; exact Or.inr (Or.inl hj)
    · exact absurd e (hQ.PU h hj hjk)
  · refine Or.inr (Or.inr ⟨j, ?_, hj⟩)
    rintro rfl
    exact hQ.PP h hj e

/-- (F3): `N(a_k) = Ū_l ∪ Ū_l' ∪ P_k`. -/
theorem HexFr.F3 (hQ : HexFr H a u) (k : Fin 3) (y : V) :
    H.Adj (a k) y ↔ (∃ l, l ≠ k ∧ UCl H a u l y) ∨ PCl H a u k y := by
  constructor
  · intro e
    rcases hQ.nbrA (hQ.a_mem k) e with ⟨l, hl⟩ | h
    · exact Or.inl ⟨l, Ne.symm ((hl k).2.mp e.symm), hl⟩
    · exact Or.inr h
  · rintro (⟨l, hl, h⟩ | h)
    · exact ((h k).2.mpr hl.symm).symm
    · exact ((h k).1.mpr rfl).symm

/-- (F3) for `u_k`. -/
theorem HexFr.F3' (hQ : HexFr H a u) (k : Fin 3) (y : V) :
    H.Adj (u k) y ↔ (∃ l, l ≠ k ∧ ACl H a u l y) ∨ PCl H a u k y := by
  rw [hQ.swap.F3, PCl_swap]
  rfl

/-! ### Lemma 5.2 -/

/-- (F4): `Ā_j` and `Ū_k` are completely joined for `j ≠ k`. -/
theorem HexFr.F4 (hQ : HexFr H a u) (hc : CommonNbr H) (hv : ACl H a u j v)
    (hx : UCl H a u k x) (hne : j ≠ k) : H.Adj v x := by
  by_contra e
  have hvx : v ≠ x := by rintro rfl; exact hv.not_UCl hx
  obtain ⟨c, c1, c2⟩ := hc v x hvx e
  rcases hQ.nbrA hv c1 with ⟨l, hl⟩ | hp <;> rcases hQ.nbrU hx c2 with ⟨l', hl'⟩ | hp'
  · exact hl'.not_UCl hl
  · exact hl.not_PCl hp'
  · exact hl'.not_PCl hp
  · exact hne (hp.idx hp')

/-- (E2), the non-trivial inclusion: `P_k ∖ S_v ⊆ ⋃_{x ∈ T_v} S_x`.  ("⊇" is (E1), i.e.
triangle-freeness.) -/
theorem HexFr.E2 (hQ : HexFr H a u) (hc : CommonNbr H) (hv : ACl H a u k v)
    (hz : PCl H a u k z) (e : ¬ H.Adj v z) : ∃ x, UCl H a u k x ∧ H.Adj v x ∧ H.Adj x z := by
  have hvz : v ≠ z := by rintro rfl; exact hv.not_PCl hz
  obtain ⟨y, y1, y2⟩ := hc v z hvz e
  rcases hQ.nbrA hv y1 with ⟨l, hl⟩ | hp
  · rcases hQ.nbrP hz y2 with h | h | ⟨j, _, h⟩
    · exact (h.not_UCl hl).elim
    · exact ⟨y, h, y1, y2.symm⟩
    · exact (hl.not_PCl h).elim
  · exact absurd y2 (hQ.PP hz hp)

theorem HexFr.E2' (hQ : HexFr H a u) (hc : CommonNbr H) (hx : UCl H a u k x)
    (hz : PCl H a u k z) (e : ¬ H.Adj x z) : ∃ v, ACl H a u k v ∧ H.Adj x v ∧ H.Adj v z :=
  hQ.swap.E2 hc hx ((PCl_swap H a u k z).mpr hz) e

/-- (E3): `v ∈ Ā_k`, `x ∈ Ū_k`, `v ≁ x` ⟹ `S_v ∩ S_x ≠ ∅`. -/
theorem HexFr.E3 (hQ : HexFr H a u) (hc : CommonNbr H) (hv : ACl H a u k v)
    (hx : UCl H a u k x) (e : ¬ H.Adj v x) : ∃ z, PCl H a u k z ∧ H.Adj v z ∧ H.Adj x z := by
  have hvx : v ≠ x := by rintro rfl; exact hv.not_UCl hx
  obtain ⟨y, y1, y2⟩ := hc v x hvx e
  rcases hQ.nbrA hv y1 with ⟨l, hl⟩ | hp
  · rcases hQ.nbrU hx y2 with ⟨l', hl'⟩ | hp'
    · exact (hl'.not_UCl hl).elim
    · exact (hl.not_PCl hp').elim
  · exact ⟨y, hp, y1, y2⟩

/-- (E0): for an extra `v ∈ X_k` of a twin-free MTF graph: `T_v ≠ ∅` and `∅ ≠ S_v ≠ P_k`. -/
theorem HexFr.E0 (hQ : HexFr H a u) (hc : CommonNbr H) (htw : TwinFree H)
    (hv : ACl H a u k v) (hne : v ≠ a k) :
    (∃ x, UCl H a u k x ∧ H.Adj v x) ∧ (∃ z, PCl H a u k z ∧ H.Adj v z) ∧
      (∃ z, PCl H a u k z ∧ ¬ H.Adj v z) := by
  have h1 : ∃ x, UCl H a u k x ∧ H.Adj v x := by
    by_contra hT
    apply hne
    apply htw
    intro y
    rw [hQ.F3]
    constructor
    · intro e
      rcases hQ.nbrA hv e with ⟨l, hl⟩ | h
      · refine Or.inl ⟨l, ?_, hl⟩
        rintro rfl
        exact hT ⟨y, hl, e⟩
      · exact Or.inr h
    · rintro (⟨l, hl, h⟩ | h)
      · exact hQ.F4 hc hv h hl.symm
      · by_contra e
        obtain ⟨x, x1, x2, _⟩ := hQ.E2 hc hv h e
        exact hT ⟨x, x1, x2⟩
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨z, z1, z2, _⟩ := hQ.E3 hc hv (hQ.u_mem k) (fun e => (hv k).2.mp e rfl)
    exact ⟨z, z1, z2⟩
  · obtain ⟨x, x1, x2⟩ := h1
    obtain ⟨z, z1, z2, z3⟩ := hQ.E3 hc (hQ.a_mem k) x1 (fun e => (x1 k).2.mp e.symm rfl)
    exact ⟨z, z1, fun e => hQ.tf v x z x2 z3 e⟩

/-- (E0′), one direction (the other is this one for `hQ.swap`). -/
theorem HexFr.E0' (hQ : HexFr H a u) (hc : CommonNbr H) (htw : TwinFree H)
    (h : ∃ v, ACl H a u k v ∧ v ≠ a k) : ∃ x, UCl H a u k x ∧ x ≠ u k := by
  obtain ⟨v, hv, hne⟩ := h
  obtain ⟨⟨x, x1, x2⟩, -⟩ := hQ.E0 hc htw hv hne
  refine ⟨x, x1, ?_⟩
  rintro rfl
  exact (hv k).2.mp x2 rfl

/-- (P), first part: `P_k ≠ ∅`. -/
theorem HexFr.P_nonempty (hQ : HexFr H a u) (hc : CommonNbr H) (k : Fin 3) :
    ∃ z, PCl H a u k z := by
  obtain ⟨z, z1, -⟩ := hQ.E3 hc (hQ.a_mem k) (hQ.u_mem k) (by rw [hQ.au]; simp)
  exact ⟨z, z1⟩

/-- (P), second part: a common neighbour of ports of two different classes is a port of the
third class.  (Existence of a common neighbour of two non-adjacent ports is `CommonNbr`.) -/
theorem HexFr.P_common (hQ : HexFr H a u) {z' : V} (hz : PCl H a u j z) (hz' : PCl H a u k z')
    (hjk : j ≠ k) (y1 : H.Adj z y) (y2 : H.Adj z' y) : ∃ i, i ≠ j ∧ i ≠ k ∧ PCl H a u i y := by
  rcases hQ.nbrP hz y1 with h | h | ⟨i, hi, h⟩ <;>
    rcases hQ.nbrP hz' y2 with h' | h' | ⟨i', hi', h'⟩
  · exact absurd (h.idx h') hjk
  · exact (h.not_UCl h').elim
  · exact (h.not_PCl h').elim
  · exact (h'.not_UCl h).elim
  · exact absurd (h.idx h') hjk
  · exact (h.not_PCl h').elim
  · exact (h'.not_PCl h).elim
  · exact (h'.not_PCl h).elim
  · exact ⟨i, hi, by rw [h.idx h']; exact hi', h⟩

/-! ### Lemma 5.3 (colourings) -/

open Classical in
/-- the 3-colouring of Lemma 5.3 (a) -/
noncomputable def col3 (H : SimpleGraph V) (a u : Fin 3 → V) (y : V) : Fin 3 :=
  if h : ∃ k, PCl H a u k y then h.choose + 1
  else if h : ∃ k, ACl H a u k y ∨ UCl H a u k y then h.choose else 0

theorem col3_P (h : PCl H a u k y) : col3 H a u y = k + 1 := by
  have h' : ∃ k, PCl H a u k y := ⟨k, h⟩
  unfold col3
  rw [dif_pos h', h'.choose_spec.idx h]

theorem col3_AU (h : ACl H a u k y ∨ UCl H a u k y) : col3 H a u y = k := by
  have h' : ∃ k, ACl H a u k y ∨ UCl H a u k y := ⟨k, h⟩
  have hn : ¬ ∃ k, PCl H a u k y := by
    rintro ⟨j, hj⟩
    rcases h with h | h
    · exact h.not_PCl hj
    · exact h.not_PCl hj
  unfold col3
  rw [dif_neg hn, dif_pos h']
  rcases h'.choose_spec with h1 | h1 <;> rcases h with h | h
  · exact h1.idx h
  · exact (h1.not_UCl h).elim
  · exact (h.not_UCl h1).elim
  · exact h1.idx h

/-- **Lemma 5.3 (a)**: a triangle-free graph with a strict hexagon frame is 3-colourable. -/
theorem HexFr.colorable3 (hQ : HexFr H a u)
    (hs : ∀ k y, (ACl H a u k y → y = a k) ∧ (UCl H a u k y → y = u k)) : H.Colorable 3 := by
  have c1 : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have c2 : ∀ i j : Fin 3, i ≠ j → i + 1 ≠ j + 1 := by decide
  have key : ∀ y y', H.Adj y y' → ∀ i j, (ACl H a u i y ∨ UCl H a u i y) →
      (ACl H a u j y' ∨ UCl H a u j y') → i ≠ j := by
    intro y y' e i j hi hj hij
    subst hij
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hQ.AA hi hj e
    · rw [(hs i y).1 hi, (hs i y').2 hj, hQ.au] at e
      exact e rfl
    · rw [(hs i y).2 hi, (hs i y').1 hj, SimpleGraph.adj_comm, hQ.au] at e
      exact e rfl
    · exact hQ.UU hi hj e
  have key2 : ∀ y y', H.Adj y y' → ∀ i j, (ACl H a u i y ∨ UCl H a u i y) →
      PCl H a u j y' → i = j := by
    intro y y' e i j hi hj
    by_contra hij
    rcases hi with hi | hi
    · exact hQ.PA hj hi hij e.symm
    · exact hQ.PU hj hi hij e.symm
  refine ⟨SimpleGraph.Coloring.mk (col3 H a u) fun {y y'} e => ?_⟩
  have hy : (∃ i, ACl H a u i y ∨ UCl H a u i y) ∨ ∃ i, PCl H a u i y := by
    rcases hQ.cls y with ⟨i, h⟩ | ⟨i, h⟩ | h
    · exact Or.inl ⟨i, Or.inl h⟩
    · exact Or.inl ⟨i, Or.inr h⟩
    · exact Or.inr h
  have hy' : (∃ i, ACl H a u i y' ∨ UCl H a u i y') ∨ ∃ i, PCl H a u i y' := by
    rcases hQ.cls y' with ⟨i, h⟩ | ⟨i, h⟩ | h
    · exact Or.inl ⟨i, Or.inl h⟩
    · exact Or.inl ⟨i, Or.inr h⟩
    · exact Or.inr h
  rcases hy with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases hy' with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [col3_AU hi, col3_AU hj]; exact key y y' e i j hi hj
  · rw [col3_AU hi, col3_P hj, key2 y y' e i j hi hj]; exact c1 j
  · rw [col3_P hi, col3_AU hj, key2 y' y e.symm j i hj hi]; exact (c1 i).symm
  · rw [col3_P hi, col3_P hj]
    refine c2 i j ?_
    rintro rfl
    exact hQ.PP hi hj e

open Classical in
/-- the 4-colouring of Lemma 5.3 (b), with `k = 0`, `l = 1`, `l' = 2`: the colour classes are
`Ā_0 ∪ Ā_2 ∪ P_1`, `Ū_0 ∪ Ū_1 ∪ P_2`, `Ā_1 ∪ P_0`, `Ū_2`. -/
noncomputable def col4 (H : SimpleGraph V) (a u : Fin 3 → V) (y : V) : Fin 4 :=
  if h : ∃ k, ACl H a u k y then (if h.choose = 1 then 2 else 0)
  else if h : ∃ k, UCl H a u k y then (if h.choose = 2 then 3 else 1)
  else if h : ∃ k, PCl H a u k y then (if h.choose = 1 then 0 else if h.choose = 2 then 1 else 2)
  else 0

theorem col4_A (h : ACl H a u k y) : col4 H a u y = if k = 1 then 2 else 0 := by
  have h' : ∃ k, ACl H a u k y := ⟨k, h⟩
  unfold col4
  rw [dif_pos h', h'.choose_spec.idx h]

theorem col4_U (h : UCl H a u k y) : col4 H a u y = if k = 2 then 3 else 1 := by
  have h' : ∃ k, UCl H a u k y := ⟨k, h⟩
  unfold col4
  rw [dif_neg (fun ⟨j, hj⟩ => hj.not_UCl h), dif_pos h', h'.choose_spec.idx h]

theorem col4_P (h : PCl H a u k y) :
    col4 H a u y = if k = 1 then 0 else if k = 2 then 1 else 2 := by
  have h' : ∃ k, PCl H a u k y := ⟨k, h⟩
  unfold col4
  rw [dif_neg (fun ⟨j, hj⟩ => hj.not_PCl h), dif_neg (fun ⟨j, hj⟩ => hj.not_PCl h), dif_pos h',
    h'.choose_spec.idx h]

/-- **Lemma 5.3 (b)**, in a stronger form: *every* triangle-free graph with a hexagon frame is
4-colourable (the hypothesis `E(Q) = {k}` of the paper is not needed: `Ā_l ∪ P_k` is independent
by (F2) whether or not `Ā_l = {a_l}`). -/
theorem HexFr.colorable4 (hQ : HexFr H a u) : H.Colorable 4 := by
  have c1 : ∀ j i : Fin 3, (if j = 1 then (2 : Fin 4) else 0) ≠ (if i = 2 then 3 else 1) := by
    decide
  have c2 : ∀ j : Fin 3, (if j = 1 then (2 : Fin 4) else 0) ≠
      (if j = 1 then 0 else if j = 2 then 1 else 2) := by decide
  have c3 : ∀ j : Fin 3, (if j = 2 then (3 : Fin 4) else 1) ≠
      (if j = 1 then 0 else if j = 2 then 1 else 2) := by decide
  have c4 : ∀ i j : Fin 3, i ≠ j → (if i = 1 then (0 : Fin 4) else if i = 2 then 1 else 2) ≠
      (if j = 1 then 0 else if j = 2 then 1 else 2) := by decide
  have kA : ∀ y y' i j, H.Adj y y' → ACl H a u i y → PCl H a u j y' → i = j := by
    intro y y' i j e hi hj
    by_contra hij
    exact hQ.PA hj hi hij e.symm
  have kU : ∀ y y' i j, H.Adj y y' → UCl H a u i y → PCl H a u j y' → i = j := by
    intro y y' i j e hi hj
    by_contra hij
    exact hQ.PU hj hi hij e.symm
  refine ⟨SimpleGraph.Coloring.mk (col4 H a u) fun {y y'} e => ?_⟩
  rcases hQ.cls y with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases hQ.cls y' with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact absurd e (hQ.AA hi hj)
  · rw [col4_A hi, col4_U hj]; exact c1 i j
  · rw [col4_A hi, col4_P hj, kA y y' i j e hi hj]; exact c2 j
  · rw [col4_U hi, col4_A hj]; exact (c1 j i).symm
  · exact absurd e (hQ.UU hi hj)
  · rw [col4_U hi, col4_P hj, kU y y' i j e hi hj]; exact c3 j
  · rw [col4_P hi, col4_A hj, kA y' y j i e.symm hj hi]; exact (c2 i).symm
  · rw [col4_P hi, col4_U hj, kU y' y j i e.symm hj hi]; exact (c3 i).symm
  · rw [col4_P hi, col4_P hj]
    refine c4 i j ?_
    rintro rfl
    exact hQ.PP hi hj e

end Classes

end ZoomN3
