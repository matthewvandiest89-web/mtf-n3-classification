/-
Paper §5.1, continued: producing hexagon frames (closed 6-walks on which every vertex has at
most two neighbours, in a graph in normal form), the passage `IsHexFrame → HexFr`,
Lemma 5.4 (staircase) and Lemma 5.5 (2K_2).
-/
import ZoomN3.HexStructure
import ZoomN3.FamiliesAll2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ZoomN3

open Finset

/-! ### Hexagon frames from closed walks -/

section Walk
variable {V : Type*} [Fintype V] {H : SimpleGraph V}

theorem bool_hex_le_two : ∀ b : Fin 6 → Bool, (∀ i, ¬ (b i = true ∧ b (i + 1) = true)) →
    ¬ (b 0 = true ∧ b 2 = true ∧ b 4 = true) → ¬ (b 1 = true ∧ b 3 = true ∧ b 5 = true) →
    (univ.filter fun i => b i = true).card ≤ 2 := by decide +kernel

theorem fin6_a : ∀ i : Fin 6, i + 5 + 1 = i := by decide
theorem fin6_b : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide
theorem fin6_adj : ∀ i j : Fin 6, (j = i + 1 ∨ j = i + 5) ↔ hexAdj i j := by decide

open Classical in
/-- In a graph in normal form, a closed walk `h 0, …, h 5` such that no vertex is adjacent to
`h 0, h 2, h 4` or to `h 1, h 3, h 5` is a hexagon frame.  (This is how Lemmas 3.2 and 3.4 are
used in §5–§7: by triangle-freeness a vertex has no two neighbours at consecutive positions, so
it has at most two neighbours on the walk unless it sees one of the two alternating triples.) -/
theorem isHexFrame_of_walk (hn : NormalForm H) (h : Fin 6 → V)
    (walk : ∀ i, H.Adj (h i) (h (i + 1)))
    (ev : ∀ y, ¬ (H.Adj y (h 0) ∧ H.Adj y (h 2) ∧ H.Adj y (h 4)))
    (od : ∀ y, ¬ (H.Adj y (h 1) ∧ H.Adj y (h 3) ∧ H.Adj y (h 5))) : IsHexFrame H h := by
  obtain ⟨htw, ⟨htf, hc⟩, w, hw⟩ := hn
  have le2 : ∀ y, (univ.filter fun i => H.Adj y (h i)).card ≤ 2 := by
    intro y
    have := bool_hex_le_two (fun i => decide (H.Adj y (h i)))
      (fun i ⟨e1, e2⟩ => htf y (h i) (h (i + 1)) (of_decide_eq_true e1) (walk i)
        (of_decide_eq_true e2))
      (fun ⟨e1, e2, e3⟩ => ev y ⟨of_decide_eq_true e1, of_decide_eq_true e2, of_decide_eq_true e3⟩)
      (fun ⟨e1, e2, e3⟩ => od y ⟨of_decide_eq_true e1, of_decide_eq_true e2, of_decide_eq_true e3⟩)
    simpa using this
  have hnf : IsNearFrame H 2 (cnt h) := by
    refine ⟨by rw [sum_cnt']; simp, fun y => ?_⟩
    rw [wdeg_cnt']
    convert le2 y
  have hf := hnf.isFrame H hw
  have eq2 : ∀ y, (univ.filter fun i => H.Adj y (h i)).card = 2 := by
    intro y
    have := hf.2 y
    rw [wdeg_cnt'] at this
    convert this
  refine ⟨fun i j => ?_, fun y => by convert eq2 y⟩
  rw [← fin6_adj]
  have hsub : ({i + 1, i + 5} : Finset (Fin 6)) ⊆ univ.filter fun j => H.Adj (h i) (h j) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    simp only [mem_filter, mem_univ, true_and]
    rcases hj with rfl | rfl
    · exact walk i
    · have := walk (i + 5)
      rw [fin6_a] at this
      exact this.symm
  have hcard : ({i + 1, i + 5} : Finset (Fin 6)).card = 2 :=
    card_pair (fin6_b i)
  have heq := eq_of_subset_of_card_le hsub (by rw [eq2, hcard])
  have : j ∈ (univ.filter fun j => H.Adj (h i) (h j)) ↔ j ∈ ({i + 1, i + 5} : Finset (Fin 6)) := by
    rw [heq]
  simpa using this

theorem bool_hex_classes : ∀ b : Fin 6 → Bool, (∀ i, ¬ (b i = true ∧ b (i + 1) = true)) →
    (univ.filter fun i => b i = true).card = 2 →
    (∃ k : Fin 3, ∀ l : Fin 3, ¬ (![b 0, b 2, b 4] l = true) ∧
        (![b 3, b 5, b 1] l = true ↔ l ≠ k)) ∨
      (∃ k : Fin 3, ∀ l : Fin 3, ¬ (![b 3, b 5, b 1] l = true) ∧
        (![b 0, b 2, b 4] l = true ↔ l ≠ k)) ∨
      (∃ k : Fin 3, ∀ l : Fin 3, (![b 0, b 2, b 4] l = true ↔ l = k) ∧
        (![b 3, b 5, b 1] l = true ↔ l = k)) := by decide +kernel

open Classical in
/-- A hexagon frame `h 0, …, h 5` in the labelling of §5: `a = (h 0, h 2, h 4)`,
`u = (h 3, h 5, h 1)`. -/
theorem IsHexFrame.hexFr (htf : TriFree H) {h : Fin 6 → V} (hh : IsHexFrame H h) :
    HexFr H ![h 0, h 2, h 4] ![h 3, h 5, h 1] := by
  refine ⟨htf, ?_, ?_, ?_, ?_⟩
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [hh.1] <;> decide
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [hh.1] <;> decide
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [hh.1] <;> decide
  · intro y
    have key := bool_hex_classes (fun i => decide (H.Adj y (h i)))
      (fun i ⟨e1, e2⟩ => htf y (h i) (h (i + 1)) (of_decide_eq_true e1)
        ((hh.1 _ _).mpr ((fin6_adj _ _).mp (Or.inl rfl))) (of_decide_eq_true e2))
      (by have := hh.2 y; simp only [decide_eq_true_eq]; convert this)
    have eA : ∀ l : Fin 3, (![decide (H.Adj y (h 0)), decide (H.Adj y (h 2)),
        decide (H.Adj y (h 4))] l = true) ↔ H.Adj y (![h 0, h 2, h 4] l) := by
      intro l; fin_cases l <;> simp
    have eU : ∀ l : Fin 3, (![decide (H.Adj y (h 3)), decide (H.Adj y (h 5)),
        decide (H.Adj y (h 1))] l = true) ↔ H.Adj y (![h 3, h 5, h 1] l) := by
      intro l; fin_cases l <;> simp
    simp only [eA, eU] at key
    exact key

/-- Combination used in §5–§7. -/
theorem hexFr_of_walk (hn : NormalForm H) (h : Fin 6 → V)
    (walk : ∀ i, H.Adj (h i) (h (i + 1)))
    (ev : ∀ y, ¬ (H.Adj y (h 0) ∧ H.Adj y (h 2) ∧ H.Adj y (h 4)))
    (od : ∀ y, ¬ (H.Adj y (h 1) ∧ H.Adj y (h 3) ∧ H.Adj y (h 5))) :
    HexFr H ![h 0, h 2, h 4] ![h 3, h 5, h 1] :=
  (isHexFrame_of_walk hn h walk ev od).hexFr hn.2.1.1

end Walk

/-! ### Chains of neighbourhoods in a bipartite relation -/

section Chain
open Classical

variable {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)

/-- size of the row of `v` -/
noncomputable def rowCard (v : α) : ℕ := (B.filter (R v)).card

theorem chain_mono
    (comp : ∀ v ∈ A, ∀ v' ∈ A, (∀ x ∈ B, R v x → R v' x) ∨ (∀ x ∈ B, R v' x → R v x))
    {v v' : α} (hv : v ∈ A) (hv' : v' ∈ A) (hle : rowCard B R v ≤ rowCard B R v') :
    ∀ x ∈ B, R v x → R v' x := by
  rcases comp v hv v' hv' with h | h
  · exact h
  · have hsub : B.filter (R v') ⊆ B.filter (R v) := by
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, h x hx.1 hx.2⟩
    have heq := eq_of_subset_of_card_le hsub hle
    intro x hx hR
    have : x ∈ B.filter (R v') := by rw [heq, mem_filter]; exact ⟨hx, hR⟩
    exact (mem_filter.mp this).2

theorem chain_inj
    (comp : ∀ v ∈ A, ∀ v' ∈ A, (∀ x ∈ B, R v x → R v' x) ∨ (∀ x ∈ B, R v' x → R v x))
    (dA : ∀ v ∈ A, ∀ v' ∈ A, (∀ x ∈ B, R v x ↔ R v' x) → v = v')
    {v v' : α} (hv : v ∈ A) (hv' : v' ∈ A) (he : rowCard B R v = rowCard B R v') : v = v' :=
  dA v hv v' hv' fun x hx =>
    ⟨chain_mono A B R comp hv hv' he.le x hx, chain_mono A B R comp hv' hv he.ge x hx⟩

theorem chain_card_le
    (comp : ∀ v ∈ A, ∀ v' ∈ A, (∀ x ∈ B, R v x → R v' x) ∨ (∀ x ∈ B, R v' x → R v x))
    (dA : ∀ v ∈ A, ∀ v' ∈ A, (∀ x ∈ B, R v x ↔ R v' x) → v = v')
    {u0 : β} (hu0 : u0 ∈ B) (hu : ∀ v ∈ A, ¬ R v u0) :
    (∀ v ∈ A, rowCard B R v < B.card) ∧ A.card ≤ B.card := by
  have hlt : ∀ v ∈ A, rowCard B R v < B.card := by
    intro v hv
    refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
    exact hu v hv (mem_filter.mp (hsub hu0)).2
  refine ⟨hlt, ?_⟩
  have := card_le_card_of_injOn (s := A) (t := range B.card) (rowCard B R)
    (fun v hv => mem_range.mpr (hlt v hv))
    (fun v hv v' hv' he => chain_inj A B R comp dA hv hv' he)
  simpa using this

/-- **Enumeration of a chain** (the combinatorial core of Lemma 5.4).  A bipartite relation
between finite sets `A ∋ a0` and `B ∋ u0` whose rows are pairwise comparable, with distinct rows,
distinct columns, an empty row `a0` and an empty column `u0`, is a staircase:
`A = {v_0 = a0, …, v_r}`, `B = {x_1, …, x_{r+1} = u0}` with `v_i R x_j ⇔ j ≤ i`. -/
theorem chain_enum {a0 : α} {u0 : β} (ha0 : a0 ∈ A) (hu0 : u0 ∈ B)
    (ha : ∀ x ∈ B, ¬ R a0 x) (hu : ∀ v ∈ A, ¬ R v u0)
    (comp : ∀ v ∈ A, ∀ v' ∈ A, (∀ x ∈ B, R v x → R v' x) ∨ (∀ x ∈ B, R v' x → R v x))
    (dA : ∀ v ∈ A, ∀ v' ∈ A, (∀ x ∈ B, R v x ↔ R v' x) → v = v')
    (dB : ∀ x ∈ B, ∀ x' ∈ B, (∀ v ∈ A, R v x ↔ R v x') → x = x') :
    ∃ (r : ℕ) (f : α → ℕ) (g : β → ℕ),
      (∀ v ∈ A, f v ≤ r) ∧ (∀ v ∈ A, ∀ v' ∈ A, f v = f v' → v = v') ∧
      (∀ i, i ≤ r → ∃ v ∈ A, f v = i) ∧ f a0 = 0 ∧
      (∀ x ∈ B, 1 ≤ g x ∧ g x ≤ r + 1) ∧ (∀ x ∈ B, ∀ x' ∈ B, g x = g x' → x = x') ∧
      (∀ j, 1 ≤ j → j ≤ r + 1 → ∃ x ∈ B, g x = j) ∧ g u0 = r + 1 ∧
      ∀ v ∈ A, ∀ x ∈ B, (R v x ↔ g x ≤ f v) := by
  -- the columns are comparable too
  have comp' : ∀ x ∈ B, ∀ x' ∈ B,
      (∀ v ∈ A, R v x → R v x') ∨ (∀ v ∈ A, R v x' → R v x) := by
    intro x hx x' hx'
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨v, hv, v1, v2⟩, ⟨v', hv', v3, v4⟩⟩ := hcon
    rcases comp v hv v' hv' with h | h
    · exact v4 (h x hx v1)
    · exact v2 (h x' hx' v3)
  obtain ⟨hlt, hAB⟩ := chain_card_le A B R comp dA hu0 hu
  obtain ⟨-, hBA⟩ := chain_card_le B A (fun x v => R v x) comp'
    (fun x hx x' hx' h => dB x hx x' hx' h) ha0 ha
  have hcard : A.card = B.card := le_antisymm hAB hBA
  have hApos : 0 < A.card := card_pos.mpr ⟨a0, ha0⟩
  obtain ⟨r, hr⟩ : ∃ r, A.card = r + 1 := ⟨A.card - 1, by omega⟩
  have hfr : ∀ v ∈ A, rowCard B R v ≤ r := fun v hv => by have := hlt v hv; omega
  have hfinj : ∀ v ∈ A, ∀ v' ∈ A, rowCard B R v = rowCard B R v' → v = v' :=
    fun v hv v' hv' he => chain_inj A B R comp dA hv hv' he
  have hfsurj : ∀ i, i ≤ r → ∃ v ∈ A, rowCard B R v = i := by
    have himg : A.image (rowCard B R) = range (r + 1) := by
      apply eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (by have := hfr v hv; omega)
      · rw [card_image_of_injOn (fun v hv v' hv' he => hfinj v hv v' hv' he), card_range, hr]
    intro i hi
    have : i ∈ A.image (rowCard B R) := by rw [himg]; exact mem_range.mpr (by omega)
    obtain ⟨v, hv, he⟩ := mem_image.mp this
    exact ⟨v, hv, he⟩
  have hf0 : rowCard B R a0 = 0 := by
    unfold rowCard
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun x hx => ha x hx
  -- the index of a column: the least row size that meets it, or `r + 1`
  have hex : ∀ x : β, ∃ i, i = r + 1 ∨ ∃ v ∈ A, R v x ∧ rowCard B R v = i :=
    fun x => ⟨r + 1, Or.inl rfl⟩
  let g : β → ℕ := fun x => Nat.find (hex x)
  have gspec : ∀ x, g x = r + 1 ∨ ∃ v ∈ A, R v x ∧ rowCard B R v = g x :=
    fun x => Nat.find_spec (hex x)
  have gle : ∀ x, g x ≤ r + 1 := fun x => Nat.find_min' (hex x) (Or.inl rfl)
  have gR : ∀ v ∈ A, ∀ x ∈ B, (R v x ↔ g x ≤ rowCard B R v) := by
    intro v hv x hx
    constructor
    · intro hR
      exact Nat.find_min' (hex x) (Or.inr ⟨v, hv, hR, rfl⟩)
    · intro hle
      rcases gspec x with h | ⟨v', hv', hR', he⟩
      · have := hfr v hv; omega
      · exact chain_mono A B R comp hv' hv (by omega) x hx hR'
  have gpos : ∀ x ∈ B, 1 ≤ g x := by
    intro x hx
    rcases gspec x with h | ⟨v', hv', hR', he⟩
    · omega
    · rw [← he]
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hR'⟩⟩
  have ginj : ∀ x ∈ B, ∀ x' ∈ B, g x = g x' → x = x' := by
    intro x hx x' hx' he
    refine dB x hx x' hx' fun v hv => ?_
    rw [gR v hv x hx, gR v hv x' hx', he]
  have gsurj : ∀ j, 1 ≤ j → j ≤ r + 1 → ∃ x ∈ B, g x = j := by
    have himg : B.image g = Icc 1 (r + 1) := by
      apply eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        exact mem_Icc.mpr ⟨gpos x hx, gle x⟩
      · rw [card_image_of_injOn (fun x hx x' hx' he => ginj x hx x' hx' he), Nat.card_Icc,
          ← hcard, hr]
        omega
    intro j h1 h2
    have : j ∈ B.image g := by rw [himg]; exact mem_Icc.mpr ⟨h1, h2⟩
    obtain ⟨x, hx, he⟩ := mem_image.mp this
    exact ⟨x, hx, he⟩
  have gu0 : g u0 = r + 1 := by
    rcases gspec u0 with h | ⟨v', hv', hR', -⟩
    · exact h
    · exact absurd hR' (hu v' hv')
  exact ⟨r, rowCard B R, g, hfr, hfinj, hfsurj, hf0, fun x hx => ⟨gpos x hx, gle x⟩, ginj, gsurj,
    gu0, gR⟩

end Chain

/-! ### Lemma 5.4 (staircase) -/

section Staircase
open Classical

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

/-- Position `k` is a *chain*: the sets `T_v` (`v ∈ Ā_k`) are pairwise comparable.
(`T_{a_k} = ∅`, so including `a_k` changes nothing.) -/
def IsChainPos (H : SimpleGraph V) (a u : Fin 3 → V) (k : Fin 3) : Prop :=
  ∀ v v', ACl H a u k v → ACl H a u k v' →
    (∀ x, UCl H a u k x → H.Adj v x → H.Adj v' x) ∨ (∀ x, UCl H a u k x → H.Adj v' x → H.Adj v x)

/-- The conclusion of Lemma 5.4: position `k` is a staircase of size `r`, with
`iv v_i = i` (`0 ≤ i ≤ r`, `v_0 = a_k`), `ix x_j = j` (`1 ≤ j ≤ r + 1`, `x_{r+1} = u_k`) and
`lab z = l` for a port `z ∈ B_l`. -/
structure Staircase (H : SimpleGraph V) (a u : Fin 3 → V) (k : Fin 3) (r : ℕ)
    (iv ix lab : V → ℕ) : Prop where
  iv_le : ∀ v, ACl H a u k v → iv v ≤ r
  iv_inj : ∀ v v', ACl H a u k v → ACl H a u k v' → iv v = iv v' → v = v'
  iv_surj : ∀ i, i ≤ r → ∃ v, ACl H a u k v ∧ iv v = i
  iv_a : iv (a k) = 0
  ix_bd : ∀ x, UCl H a u k x → 1 ≤ ix x ∧ ix x ≤ r + 1
  ix_inj : ∀ x x', UCl H a u k x → UCl H a u k x' → ix x = ix x' → x = x'
  ix_surj : ∀ j, 1 ≤ j → j ≤ r + 1 → ∃ x, UCl H a u k x ∧ ix x = j
  ix_u : ix (u k) = r + 1
  adj_vx : ∀ v x, ACl H a u k v → UCl H a u k x → (H.Adj v x ↔ ix x ≤ iv v)
  lab_le : ∀ z, PCl H a u k z → lab z ≤ r
  adj_vz : ∀ v z, ACl H a u k v → PCl H a u k z → (H.Adj v z ↔ iv v ≤ lab z)
  adj_xz : ∀ x z, UCl H a u k x → PCl H a u k z → (H.Adj x z ↔ lab z < ix x)
  lab_surj : ∀ l, l ≤ r → ∃ z, PCl H a u k z ∧ lab z = l

/-- Step (1) of the proof of Lemma 5.4: `T_v = T_{v'}` implies `v = v'`. -/
theorem HexFr.T_inj (hQ : HexFr H a u) (hc : CommonNbr H) (htw : TwinFree H) {k : Fin 3}
    {v v' : V} (hv : ACl H a u k v) (hv' : ACl H a u k v')
    (hT : ∀ x, UCl H a u k x → (H.Adj v x ↔ H.Adj v' x)) : v = v' := by
  have key : ∀ v v', ACl H a u k v → ACl H a u k v' →
      (∀ x, UCl H a u k x → (H.Adj v x ↔ H.Adj v' x)) → ∀ y, H.Adj v y → H.Adj v' y := by
    intro v v' hv hv' hT y e
    rcases hQ.nbrA hv e with ⟨l, hl⟩ | hp
    · by_cases hlk : l = k
      · subst hlk; exact (hT y hl).mp e
      · exact hQ.F4 hc hv' hl (Ne.symm hlk)
    · by_contra e'
      obtain ⟨x, x1, x2, x3⟩ := hQ.E2 hc hv' hp e'
      exact hQ.tf v x y ((hT x x1).mpr x2) x3 e
  exact htw v v' fun y => ⟨key v v' hv hv' hT y, key v' v hv' hv (fun x hx => (hT x hx).symm) y⟩

/-- **Lemma 5.4 (staircase)**: in a twin-free MTF graph a chain position is a staircase.
(`r = |X_k|`; `r = 0` is allowed here and gives the trivial staircase of a position that is not
fat.) -/
theorem HexFr.staircase (hQ : HexFr H a u) (hc : CommonNbr H) (htw : TwinFree H) (k : Fin 3)
    (hch : IsChainPos H a u k) : ∃ r iv ix lab, Staircase H a u k r iv ix lab := by
  set A : Finset V := univ.filter (ACl H a u k) with hA
  set B : Finset V := univ.filter (UCl H a u k) with hB
  have mA : ∀ v, v ∈ A ↔ ACl H a u k v := fun v => by simp [hA]
  have mB : ∀ x, x ∈ B ↔ UCl H a u k x := fun x => by simp [hB]
  obtain ⟨r, f, g, f_le, f_inj, f_surj, f_a, g_bd, g_inj, g_surj, g_u, hR⟩ :=
    chain_enum A B (fun v x => H.Adj v x) ((mA _).mpr (hQ.a_mem k)) ((mB _).mpr (hQ.u_mem k))
      (fun x hx e => ((mB x).mp hx k).2.mp e.symm rfl)
      (fun v hv e => ((mA v).mp hv k).2.mp e rfl)
      (fun v hv v' hv' => by
        rcases hch v v' ((mA v).mp hv) ((mA v').mp hv') with h | h
        · exact Or.inl fun x hx => h x ((mB x).mp hx)
        · exact Or.inr fun x hx => h x ((mB x).mp hx))
      (fun v hv v' hv' h => hQ.T_inj hc htw ((mA v).mp hv) ((mA v').mp hv')
        fun x hx => h x ((mB x).mpr hx))
      (fun x hx x' hx' h => hQ.swap.T_inj hc htw ((mB x).mp hx) ((mB x').mp hx')
        fun v hv => by
          have := h v ((mA v).mpr hv)
          rw [SimpleGraph.adj_comm, this, SimpleGraph.adj_comm])
  -- the label of a port: the largest index of a neighbour in `Ā_k`
  let lab : V → ℕ := fun z => (A.filter fun v => H.Adj v z).sup f
  have adj_vx : ∀ v x, ACl H a u k v → UCl H a u k x → (H.Adj v x ↔ g x ≤ f v) :=
    fun v x hv hx => hR v ((mA v).mpr hv) x ((mB x).mpr hx)
  have lab_le : ∀ z, lab z ≤ r := fun z =>
    Finset.sup_le fun v hv => f_le v (mem_filter.mp hv).1
  have adj_vz : ∀ v z, ACl H a u k v → PCl H a u k z → (H.Adj v z ↔ f v ≤ lab z) := by
    intro v z hv hz
    constructor
    · intro e
      exact Finset.le_sup (f := f) (mem_filter.mpr ⟨(mA v).mpr hv, e⟩)
    · intro hle
      have hne : (A.filter fun v => H.Adj v z).Nonempty :=
        ⟨a k, mem_filter.mpr ⟨(mA _).mpr (hQ.a_mem k), ((hz k).1.mpr rfl).symm⟩⟩
      obtain ⟨v', hv', he⟩ := Finset.exists_mem_eq_sup _ hne f
      rw [mem_filter, mA] at hv'
      by_contra e
      obtain ⟨x, x1, x2, x3⟩ := hQ.E2 hc hv hz e
      have h1 : g x ≤ f v := (adj_vx v x hv x1).mp x2
      have h2 : H.Adj v' x := (adj_vx v' x hv'.1 x1).mpr (by
        have : lab z = f v' := he
        omega)
      exact hQ.tf v' x z h2 x3 hv'.2
  have lab_att : ∀ z, PCl H a u k z → ∃ v, ACl H a u k v ∧ H.Adj v z ∧ f v = lab z := by
    intro z hz
    have hne : (A.filter fun v => H.Adj v z).Nonempty :=
      ⟨a k, mem_filter.mpr ⟨(mA _).mpr (hQ.a_mem k), ((hz k).1.mpr rfl).symm⟩⟩
    obtain ⟨v', hv', he⟩ := Finset.exists_mem_eq_sup _ hne f
    rw [mem_filter, mA] at hv'
    exact ⟨v', hv'.1, hv'.2, he.symm⟩
  have adj_xz : ∀ x z, UCl H a u k x → PCl H a u k z → (H.Adj x z ↔ lab z < g x) := by
    intro x z hx hz
    constructor
    · intro e
      obtain ⟨v, hv, v1, v2⟩ := lab_att z hz
      by_contra hle
      have : H.Adj v x := (adj_vx v x hv hx).mpr (by omega)
      exact hQ.tf v x z this e v1
    · intro hlt
      by_contra e
      obtain ⟨v, hv, v1, v2⟩ := hQ.E2' hc hx hz e
      have h1 := (adj_vx v x hv hx).mp v1.symm
      have h2 := (adj_vz v z hv hz).mp v2
      omega
  refine ⟨r, f, g, lab, ⟨fun v hv => f_le v ((mA v).mpr hv),
    fun v v' hv hv' => f_inj v ((mA v).mpr hv) v' ((mA v').mpr hv'), ?_, f_a,
    fun x hx => g_bd x ((mB x).mpr hx),
    fun x x' hx hx' => g_inj x ((mB x).mpr hx) x' ((mB x').mpr hx'), ?_, g_u, adj_vx,
    fun z _ => lab_le z, adj_vz, adj_xz, ?_⟩⟩
  · intro i hi
    obtain ⟨v, hv, he⟩ := f_surj i hi
    exact ⟨v, (mA v).mp hv, he⟩
  · intro j h1 h2
    obtain ⟨x, hx, he⟩ := g_surj j h1 h2
    exact ⟨x, (mB x).mp hx, he⟩
  · intro l hl
    obtain ⟨v, hv, he⟩ := f_surj l hl
    obtain ⟨x, hx, he'⟩ := g_surj (l + 1) (by omega) (by omega)
    rw [mA] at hv
    rw [mB] at hx
    have hnadj : ¬ H.Adj v x := fun e => by
      have := (adj_vx v x hv hx).mp e
      omega
    obtain ⟨z, z1, z2, z3⟩ := hQ.E3 hc hv hx hnadj
    have h1 := (adj_vz v z hv z1).mp z2
    have h2 := (adj_xz x z hx z1).mp z3
    exact ⟨z, z1, by omega⟩

end Staircase

/-! ### Lemma 5.5 (2K_2) -/

section TwoK2
variable {V : Type*} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

/-- **Lemma 5.5 (2K_2)**: if position `k` is not a chain (`x ∈ T_v ∖ T_{v'}`,
`x' ∈ T_{v'} ∖ T_v`), there are ports `z ∈ S_v ∩ S_{x'}`, `z' ∈ S_{v'} ∩ S_x` such that
`Q' = v z x' v' z' x` is a hexagon frame (in the labelling of §5: `a' = (v, x', z')`,
`u' = (v', x, z)`), and every port outside `P_k` is adjacent to `z` and `z'`. -/
theorem HexFr.lemma_5_5 (hQ : HexFr H a u) (hn : NormalForm H) {k : Fin 3} {v v' x x' : V}
    (hv : ACl H a u k v) (hv' : ACl H a u k v') (hx : UCl H a u k x) (hx' : UCl H a u k x')
    (vx : H.Adj v x) (v'x' : H.Adj v' x') (nvx' : ¬ H.Adj v x') (nv'x : ¬ H.Adj v' x) :
    ∃ z z', PCl H a u k z ∧ PCl H a u k z' ∧ H.Adj v z ∧ H.Adj x' z ∧ H.Adj v' z' ∧ H.Adj x z' ∧
      HexFr H ![v, x', z'] ![v', x, z] ∧
      ∀ j y, j ≠ k → PCl H a u j y → H.Adj y z ∧ H.Adj y z' := by
  have hc := hn.2.1.2
  obtain ⟨z, hz, vz, x'z⟩ := hQ.E3 hc hv hx' nvx'
  obtain ⟨z', hz', v'z', xz'⟩ := hQ.E3 hc hv' hx nv'x
  have hfr := hexFr_of_walk hn ![v, z, x', v', z', x]
    (by
      intro i
      fin_cases i
      · exact vz
      · exact x'z.symm
      · exact v'x'.symm
      · exact v'z'
      · exact xz'.symm
      · exact vx.symm)
    (by
      -- no vertex sees `v, x', z'`
      rintro y ⟨e1, e2, e3⟩
      have e1 : H.Adj v y := e1.symm
      have e2 : H.Adj x' y := e2.symm
      rcases hQ.nbrA hv e1 with ⟨l, hl⟩ | hp
      · rcases hQ.nbrU hx' e2 with ⟨l', hl'⟩ | hp'
        · exact hl'.not_UCl hl
        · exact hl.not_PCl hp'
      · exact hQ.PP hp hz' e3)
    (by
      rintro y ⟨e1, e2, e3⟩
      have e2 : H.Adj v' y := e2.symm
      have e3 : H.Adj x y := e3.symm
      rcases hQ.nbrA hv' e2 with ⟨l, hl⟩ | hp
      · rcases hQ.nbrU hx e3 with ⟨l', hl'⟩ | hp'
        · exact hl'.not_UCl hl
        · exact hl.not_PCl hp'
      · exact hQ.PP hp hz e1)
  have hfr' : HexFr H ![v, x', z'] ![v', x, z] := by simpa using hfr
  refine ⟨z, z', hz, hz', vz, x'z, v'z', xz', hfr', ?_⟩
  intro j y hjk hy
  have n1 : ¬ H.Adj y v := hQ.PA hy hv (Ne.symm hjk)
  have n2 : ¬ H.Adj y v' := hQ.PA hy hv' (Ne.symm hjk)
  have n3 : ¬ H.Adj y x := hQ.PU hy hx (Ne.symm hjk)
  have n4 : ¬ H.Adj y x' := hQ.PU hy hx' (Ne.symm hjk)
  rcases hfr'.cls y with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · have h0 := (hi 0).2
    have h1 := (hi 1).2
    fin_cases i <;> simp_all
  · have h0 := (hi 0).2
    have h1 := (hi 1).2
    fin_cases i <;> simp_all
  · have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    fin_cases i <;> simp_all

end TwoK2

end ZoomN3
