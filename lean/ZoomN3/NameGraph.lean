/-
Graphs `bgraph l.length (fun p q => b (lst l p) (lst l q))` through the NAMES in the list `l`
(natural numbers); used for the Vega graphs.
-/
import ZoomN3.Andrasfai

set_option linter.deprecated false

namespace ZoomN3

/-- Symmetrised Boolean adjacency on distinct names. -/
def BA (b : ℕ → ℕ → Bool) (x y : ℕ) : Prop := x ≠ y ∧ (b x y = true ∨ b y x = true)

instance (b : ℕ → ℕ → Bool) : DecidableRel (BA b) := fun x y => by unfold BA; infer_instance

theorem BA_symm {b : ℕ → ℕ → Bool} {x y : ℕ} (h : BA b x y) : BA b y x := ⟨h.1.symm, h.2.symm⟩

section Generic
variable (b : ℕ → ℕ → Bool) (l : List ℕ)

/-- The graph on `Fin l.length` whose vertex `p` has the name `lst l p`. -/
def LG : SimpleGraph (Fin l.length) := bgraph _ (fun p q => b (lst l p) (lst l q))

theorem lst_eq (i : Fin l.length) : lst l i = l[i.val] := List.getD_eq_getElem _ _ i.2

theorem lnm_mem (i : Fin l.length) : lst l i ∈ l := by
  rw [lst_eq]; exact List.getElem_mem _

variable {l} in
theorem lnm_inj (hl : l.Nodup) {i j : Fin l.length} (h : lst l i = lst l j) : i = j := by
  rw [lst_eq, lst_eq] at h
  exact Fin.ext ((hl.getElem_inj_iff).mp h)

variable {l} in
theorem LG_adj (hl : l.Nodup) (i j : Fin l.length) :
    (LG b l).Adj i j ↔ BA b (lst l i) (lst l j) := by
  change symB _ i.val j.val = true ↔ _
  simp only [symB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, BA]
  constructor
  · exact fun h => ⟨fun e => h.1 (congrArg Fin.val (lnm_inj hl e)), h.2⟩
  · exact fun h => ⟨fun e => h.1 (by rw [Fin.ext e]), h.2⟩

/-- The vertex with a given name. -/
def lix (x : ℕ) (hx : x ∈ l) : Fin l.length := ⟨l.idxOf x, List.idxOf_lt_length_of_mem hx⟩

theorem lnm_ix (x : ℕ) (hx : x ∈ l) : lst l (lix l x hx) = x := by
  rw [lst_eq]; exact List.getElem_idxOf _

variable {l}

theorem LG_triFree (hl : l.Nodup)
    (h : ∀ x y z, x ∈ l → y ∈ l → z ∈ l → BA b x y → BA b y z → BA b x z → False) :
    TriFree (LG b l) := by
  intro a c d h1 h2 h3
  rw [LG_adj b hl] at h1 h2 h3
  exact h _ _ _ (lnm_mem l a) (lnm_mem l c) (lnm_mem l d) h1 h2 h3

theorem LG_common (hl : l.Nodup)
    (h : ∀ x y, x ∈ l → y ∈ l → x ≠ y → ¬ BA b x y → ∃ z, z ∈ l ∧ BA b x z ∧ BA b y z) :
    CommonNbr (LG b l) := by
  intro a c hne hna
  rw [LG_adj b hl] at hna
  obtain ⟨z, hz, h1, h2⟩ := h _ _ (lnm_mem l a) (lnm_mem l c) (fun e => hne (lnm_inj hl e)) hna
  refine ⟨lix l z hz, ?_, ?_⟩ <;> rw [LG_adj b hl, lnm_ix] <;> assumption

theorem LG_twinFree (hl : l.Nodup)
    (h : ∀ x y, x ∈ l → y ∈ l → (∀ z, z ∈ l → (BA b x z ↔ BA b y z)) → x = y) :
    TwinFree (LG b l) := by
  intro a c ht
  refine lnm_inj hl (h _ _ (lnm_mem l a) (lnm_mem l c) fun z hz => ?_)
  have := ht (lix l z hz)
  rwa [LG_adj b hl, LG_adj b hl, lnm_ix] at this

theorem LG_colorable (hl : l.Nodup) {k : ℕ} (c : ℕ → Fin k)
    (h : ∀ x y, x ∈ l → y ∈ l → BA b x y → c x ≠ c y) : (LG b l).Colorable k :=
  ⟨SimpleGraph.Coloring.mk (fun i => c (lst l i)) fun {a d} hab =>
    h _ _ (lnm_mem l a) (lnm_mem l d) ((LG_adj b hl a d).mp hab)⟩

/-- A map of names that preserves adjacency transports colourings backwards. -/
theorem LG_colorable_of_map (hl : l.Nodup) {b' : ℕ → ℕ → Bool} {l' : List ℕ} (hl' : l'.Nodup)
    (φ : ℕ → ℕ) (h1 : ∀ x, x ∈ l' → φ x ∈ l)
    (h2 : ∀ x y, x ∈ l' → y ∈ l' → BA b' x y → BA b (φ x) (φ y)) {k : ℕ}
    (hc : (LG b l).Colorable k) : (LG b' l').Colorable k := by
  obtain ⟨C⟩ := hc
  refine ⟨SimpleGraph.Coloring.mk (fun i => C (lix l (φ (lst l' i)) (h1 _ (lnm_mem l' i))))
    fun {a d} hab => C.valid ?_⟩
  rw [LG_adj b hl, lnm_ix, lnm_ix]
  exact h2 _ _ (lnm_mem l' a) (lnm_mem l' d) ((LG_adj b' hl' a d).mp hab)

variable (l) in
theorem LG_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin l.length, f (lst l i) = (l.map f).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by rw [lst_eq]

theorem LG_wdeg (hl : l.Nodup) {M : Type*} [Semiring M] (μ : ℕ → M) (i : Fin l.length) :
    wdeg (LG b l) (fun j => μ (lst l j)) i =
      (l.map fun y => if BA b (lst l i) y then μ y else 0).sum := by
  rw [← LG_sum]
  unfold wdeg
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (LG b l).Adj i j
  · rw [if_pos h, if_pos ((LG_adj b hl i j).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((LG_adj b hl i j).mpr h'))]

end Generic

end ZoomN3
