/-
Fat word graphs through their vertex NAMES: a graph `fatWord r groups` lives on
`Fin (fwVerts r groups).length`; here statements about it are reduced to statements about the
names in the list `fwVerts r groups` and the symmetric relation `FA` on names.
-/
import ZoomN3.Andrasfai

set_option linter.deprecated false

namespace ZoomN3

deriving instance DecidableEq for FWV

/-- Symmetrised fat-word adjacency on vertex names. -/
def FA (x y : FWV) : Prop := fwAdj x y = true ∨ fwAdj y x = true

instance : DecidableRel FA := fun x y => by unfold FA; infer_instance

theorem FA_symm {x y : FWV} (h : FA x y) : FA y x := h.symm

theorem FA_irrefl (x : FWV) : ¬ FA x x := by cases x <;> simp [FA, fwAdj]

section Generic
variable (l : List FWV)

/-- The name of vertex `i`. -/
def nmOf (i : ℕ) : FWV := l.getD i (.A 0 0)

/-- The graph on `Fin l.length` with adjacency `FA` on names. -/
def FG : SimpleGraph (Fin l.length) :=
  bgraph _ (fun i j => fwAdj (l.getD i (.A 0 0)) (l.getD j (.A 0 0)))

theorem fatWord_eq (r : ℕ × ℕ × ℕ) (g : List (ℕ × List ℕ)) : fatWord r g = FG (fwVerts r g) := rfl

theorem nmOf_eq (i : Fin l.length) : nmOf l i = l[i.val] := List.getD_eq_getElem _ _ i.2

theorem nm_mem (i : Fin l.length) : nmOf l i ∈ l := by
  rw [nmOf_eq]; exact List.getElem_mem _

variable {l} in
theorem nm_inj (hl : l.Nodup) {i j : Fin l.length} (h : nmOf l i = nmOf l j) : i = j := by
  rw [nmOf_eq, nmOf_eq] at h
  exact Fin.ext ((hl.getElem_inj_iff).mp h)

theorem FG_adj (i j : Fin l.length) : (FG l).Adj i j ↔ FA (nmOf l i) (nmOf l j) := by
  change symB _ i.val j.val = true ↔ _
  simp only [symB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun e => ?_, h⟩
    have : i = j := Fin.ext e
    subst this
    exact FA_irrefl _ h

/-- The vertex with a given name. -/
def ixOf (x : FWV) (hx : x ∈ l) : Fin l.length := ⟨l.idxOf x, List.idxOf_lt_length_of_mem hx⟩

theorem nm_ix (x : FWV) (hx : x ∈ l) : nmOf l (ixOf l x hx) = x := by
  rw [nmOf_eq]; exact List.getElem_idxOf _

theorem FG_triFree
    (h : ∀ x y z, x ∈ l → y ∈ l → z ∈ l → FA x y → FA y z → FA x z → False) : TriFree (FG l) := by
  intro a b c h1 h2 h3
  rw [FG_adj] at h1 h2 h3
  exact h _ _ _ (nm_mem l a) (nm_mem l b) (nm_mem l c) h1 h2 h3

variable {l} in
theorem FG_common (hl : l.Nodup)
    (h : ∀ x y, x ∈ l → y ∈ l → x ≠ y → ¬ FA x y → ∃ z, z ∈ l ∧ FA x z ∧ FA y z) :
    CommonNbr (FG l) := by
  intro a b hne hna
  rw [FG_adj] at hna
  obtain ⟨z, hz, h1, h2⟩ := h _ _ (nm_mem l a) (nm_mem l b) (fun e => hne (nm_inj hl e)) hna
  refine ⟨ixOf l z hz, ?_, ?_⟩ <;> rw [FG_adj, nm_ix] <;> assumption

variable {l} in
theorem FG_twinFree (hl : l.Nodup)
    (h : ∀ x y, x ∈ l → y ∈ l → (∀ z, z ∈ l → (FA x z ↔ FA y z)) → x = y) : TwinFree (FG l) := by
  intro a b ht
  refine nm_inj hl (h _ _ (nm_mem l a) (nm_mem l b) fun z hz => ?_)
  have := ht (ixOf l z hz)
  rwa [FG_adj, FG_adj, nm_ix] at this

theorem FG_colorable {k : ℕ} (c : FWV → Fin k)
    (h : ∀ x y, x ∈ l → y ∈ l → FA x y → c x ≠ c y) : (FG l).Colorable k :=
  ⟨SimpleGraph.Coloring.mk (fun i => c (nmOf l i)) fun {a b} hab =>
    h _ _ (nm_mem l a) (nm_mem l b) ((FG_adj l a b).mp hab)⟩

/-- A map of names that preserves `FA` transports colourings backwards. -/
theorem FG_colorable_of_map (l' : List FWV) (φ : FWV → FWV) (h1 : ∀ x, x ∈ l' → φ x ∈ l)
    (h2 : ∀ x y, x ∈ l' → y ∈ l' → FA x y → FA (φ x) (φ y)) {k : ℕ}
    (hc : (FG l).Colorable k) : (FG l').Colorable k := by
  obtain ⟨C⟩ := hc
  refine ⟨SimpleGraph.Coloring.mk (fun i => C (ixOf l (φ (nmOf l' i)) (h1 _ (nm_mem l' i))))
    fun {a b} hab => C.valid ?_⟩
  rw [FG_adj, nm_ix, nm_ix]
  exact h2 _ _ (nm_mem l' a) (nm_mem l' b) ((FG_adj l' a b).mp hab)

theorem FG_sum {M : Type*} [AddCommMonoid M] (f : FWV → M) :
    ∑ i : Fin l.length, f (nmOf l i) = (l.map f).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by rw [nmOf_eq]

theorem FG_wdeg {M : Type*} [Semiring M] (μ : FWV → M) (i : Fin l.length) :
    wdeg (FG l) (fun j => μ (nmOf l j)) i =
      (l.map fun y => if FA (nmOf l i) y then μ y else 0).sum := by
  rw [← FG_sum]
  unfold wdeg
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (FG l).Adj i j
  · rw [if_pos h, if_pos ((FG_adj l i j).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((FG_adj l i j).mpr h'))]

open Classical in
/-- Number of neighbours of `y` on six named vertices. -/
theorem FG_card6 (h : Fin 6 → FWV) (hh : ∀ i, h i ∈ l) (y : Fin l.length) :
    (Finset.univ.filter fun i => (FG l).Adj y (ixOf l (h i) (hh i))).card =
      ∑ i : Fin 6, if FA (nmOf l y) (h i) then 1 else 0 := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h' : FA (nmOf l y) (h i)
  · rw [if_pos h', if_pos ((FG_adj l _ _).mpr (by rwa [nm_ix]))]
  · rw [if_neg h', if_neg (fun h'' => h' (by rwa [FG_adj, nm_ix] at h''))]

end Generic

end ZoomN3
