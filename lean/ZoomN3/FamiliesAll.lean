/-
The families `F_r(0120)` and `F_r(01201)` for ALL `r ≥ 1` (Step 4 of the proof of Theorem A in
paper §8, and paper Proposition 9.1; "Proposition 11.1" in the comments below).
-/
import ZoomN3.FatWordGen

namespace ZoomN3

/-- The vertex names of `F_r(0120)` (`t = false`) and `F_r(01201)` (`t = true`). -/
def FVal (t : Bool) (r : ℕ) : FWV → Prop
  | .A k i => ((k = 1 ∨ k = 2) ∧ i = 0) ∨ (k = 3 ∧ i ≤ r)
  | .U k j => ((k = 1 ∨ k = 2) ∧ j = 1) ∨ (k = 3 ∧ 1 ≤ j ∧ j ≤ r + 1)
  | .P k g l => (k = 1 ∧ g = 0 ∧ l = 0) ∨ (k = 2 ∧ g = 1 ∧ l = 0) ∨ (k = 3 ∧ g = 2 ∧ l ≤ r) ∨
      (k = 1 ∧ g = 3 ∧ l = 0) ∨ (t = true ∧ k = 2 ∧ g = 4 ∧ l = 0)

set_option maxHeartbeats 2000000 in
theorem F_triFree (t : Bool) (r : ℕ) (x y z : FWV) (hx : FVal t r x) (hy : FVal t r y)
    (hz : FVal t r z) (h1 : FA x y) (h2 : FA y z) (h3 : FA x z) : False := by
  rcases x with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, g, i⟩ <;> rcases y with ⟨k', i'⟩ | ⟨k', i'⟩ | ⟨k', g', i'⟩ <;>
  rcases z with ⟨k'', i''⟩ | ⟨k'', i''⟩ | ⟨k'', g'', i''⟩ <;>
  simp only [FA, fwAdj, FVal, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    Nat.ble_eq, Nat.blt_eq, ne_eq, or_self, Bool.false_eq_true, false_or, or_false] at hx hy hz h1 h2 h3 <;>
  omega

/-- The index of a vertex name. -/
def fidx : FWV → ℕ
  | .A _ i => i
  | .U _ j => j
  | .P _ _ l => l

/-- Case split of a vertex name of `F_r` into its kinds. -/
theorem FVal_cases {t : Bool} {r : ℕ} {x : FWV} (hx : FVal t r x) :
    x = .A 1 0 ∨ x = .A 2 0 ∨ (∃ i, i ≤ r ∧ x = .A 3 i) ∨ x = .U 1 1 ∨ x = .U 2 1 ∨
      (∃ j, 1 ≤ j ∧ j ≤ r + 1 ∧ x = .U 3 j) ∨ x = .P 1 0 0 ∨ x = .P 2 1 0 ∨
      (∃ l, l ≤ r ∧ x = .P 3 2 l) ∨ x = .P 1 3 0 ∨ (t = true ∧ x = .P 2 4 0) := by
  rcases x with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, g, i⟩ <;> simp only [FVal] at hx
  · rcases hx with ⟨rfl | rfl, rfl⟩ | ⟨rfl, hi⟩ <;> simp [*]
  · rcases hx with ⟨rfl | rfl, rfl⟩ | ⟨rfl, hi⟩ <;> simp [*]
  · rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨ht, rfl, rfl, rfl⟩ <;> simp [*]

set_option maxHeartbeats 8000000 in
theorem F_common (t : Bool) (r : ℕ) (x y : FWV) (hx : FVal t r x) (hy : FVal t r y)
    (hne : x ≠ y) (hna : ¬ FA x y) : ∃ z, FVal t r z ∧ FA x z ∧ FA y z := by
  by_contra h
  push Not at h
  have c1 := h (.A 1 0)
  have c2 := h (.A 2 0)
  have c3 := h (.U 1 1)
  have c4 := h (.U 2 1)
  have c5 := h (.P 1 0 0)
  have c6 := h (.P 2 1 0)
  have c7 := h (.P 1 3 0)
  have c8 := h (.P 2 4 0)
  have c9 := h (.U 3 1)
  have c10 := h (.A 3 (fidx x))
  have c11 := h (.A 3 (fidx y))
  have c12 := h (.A 3 (fidx x - 1))
  have c13 := h (.A 3 (fidx y - 1))
  have c14 := h (.U 3 (fidx x + 1))
  have c15 := h (.U 3 (fidx y + 1))
  have c16 := h (.P 3 2 (fidx x))
  have c17 := h (.P 3 2 (fidx y))
  have c18 := h (.P 3 2 (fidx x - 1))
  have c19 := h (.P 3 2 (fidx y - 1))
  have c20 := h (.P 3 2 (fidx x + 1))
  clear h
  rcases FVal_cases hx with rfl | rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨i, hi, hi', rfl⟩ | rfl | rfl |
    ⟨i, hi, rfl⟩ | rfl | ⟨ht, rfl⟩ <;>
  rcases FVal_cases hy with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl | ⟨j, hj, hj', rfl⟩ | rfl | rfl |
    ⟨j, hj, rfl⟩ | rfl | ⟨ht', rfl⟩ <;>
  simp [FA, fwAdj, FVal, fidx]
    at hx hy hne hna c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 <;>
  omega

/-! ### The vertex list -/

/-- The word of `F_r(0120)` (`t = false`) or `F_r(01201)` (`t = true`). -/
def FWord (t : Bool) (r : ℕ) : List (ℕ × List ℕ) := if t then F01201w r else F0120w r

/-- The vertex list of `F_r`, written out. -/
def FL (t : Bool) (r : ℕ) : List FWV :=
  [.A 1 0, .A 2 0, .A 3 0, .U 1 1, .U 2 1, .U 3 (r + 1)] ++
  ((List.range r).map fun i => FWV.A 3 (i + 1)) ++ ((List.range r).map fun j => FWV.U 3 (j + 1)) ++
  [.P 1 0 0, .P 2 1 0] ++ ((List.range (r + 1)).map fun l => FWV.P 3 2 l) ++ [.P 1 3 0] ++
  (if t then [.P 2 4 0] else [])

theorem fwVerts_FL (t : Bool) (r : ℕ) : fwVerts (0, 0, r) (FWord t r) = FL t r := by
  cases t <;> simp [fwVerts, FWord, FL, F0120w, F01201w, sel3, List.zipIdx]

theorem mem_FL (t : Bool) (r : ℕ) (x : FWV) : x ∈ FL t r ↔ FVal t r x := by
  have e : ∀ k i : ℕ, (∃ a < r, 3 = k ∧ a + 1 = i) ↔ (k = 3 ∧ 1 ≤ i ∧ i ≤ r) := fun k i =>
    ⟨by rintro ⟨a, h1, h2, h3⟩; omega, fun h => ⟨i - 1, by omega, by omega, by omega⟩⟩
  rcases x with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, g, i⟩ <;> cases t <;> simp [FL, FVal, e] <;> omega

theorem FL_nodup (t : Bool) (r : ℕ) : (FL t r).Nodup := by
  cases t <;> simp [FL, List.nodup_append, List.nodup_cons, List.nodup_range,
    List.Nodup.map_on] <;>
  refine ⟨?_, ?_⟩ <;> · intro a ha b hb e; subst e; simp at hb

/-! ### Twin-free, colourings -/

set_option maxHeartbeats 8000000 in
theorem F_twin (t : Bool) (r : ℕ) (x y : FWV) (hx : FVal t r x) (hy : FVal t r y)
    (h : ∀ z, FVal t r z → (FA x z ↔ FA y z)) : x = y := by
  have c1 := h (.A 1 0)
  have c2 := h (.A 2 0)
  have c3 := h (.U 1 1)
  have c4 := h (.U 2 1)
  have c5 := h (.A 3 0)
  have c6 := h (.U 3 (r + 1))
  have c7 := h (.P 2 1 0)
  have c8 := h (.P 3 2 0)
  have c9 := h (.A 3 (fidx x))
  have c10 := h (.A 3 (fidx y))
  have c11 := h (.U 3 (fidx x))
  have c12 := h (.U 3 (fidx y))
  clear h
  rcases FVal_cases hx with rfl | rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨i, hi, hi', rfl⟩ | rfl | rfl |
    ⟨i, hi, rfl⟩ | rfl | ⟨ht, rfl⟩ <;>
  rcases FVal_cases hy with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl | ⟨j, hj, hj', rfl⟩ | rfl | rfl |
    ⟨j, hj, rfl⟩ | rfl | ⟨ht', rfl⟩ <;>
  simp [FA, fwAdj, FVal, fidx] at hx hy c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⊢ <;>
  omega

/-- A proper 4-colouring of the names. -/
def Fcol : FWV → Fin 4
  | .A k _ => if k = 3 then 3 else 0
  | .U k _ => if k = 1 then 2 else 1
  | .P k _ _ => if k = 1 then 1 else if k = 2 then 2 else 0

theorem F_col (t : Bool) (r : ℕ) (x y : FWV) (hx : FVal t r x) (hy : FVal t r y) (h : FA x y) :
    Fcol x ≠ Fcol y := by
  rcases FVal_cases hx with rfl | rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨i, hi, hi', rfl⟩ | rfl | rfl |
    ⟨i, hi, rfl⟩ | rfl | ⟨ht, rfl⟩ <;>
  rcases FVal_cases hy with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl | ⟨j, hj, hj', rfl⟩ | rfl | rfl |
    ⟨j, hj, rfl⟩ | rfl | ⟨ht', rfl⟩ <;>
  simp [FA, fwAdj, Fcol] at h ⊢

/-- The embedding of the names of `F_1` into those of `F_r`. -/
def Fphi (r : ℕ) : FWV → FWV
  | .A k i => .A k (if i = 0 then 0 else r)
  | .U k j => .U k (if k = 3 then (if j = 1 then 1 else r + 1) else j)
  | .P k g l => .P k g (if l = 0 then 0 else r)

theorem Fphi_val (t : Bool) (r : ℕ) (x : FWV) (hx : FVal t 1 x) : FVal t r (Fphi r x) := by
  cases t <;> rcases x with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, g, i⟩ <;> simp [FVal, Fphi] at hx ⊢ <;>
  split_ifs <;> omega

theorem Fphi_adj (t : Bool) (r : ℕ) (hr : 1 ≤ r) (x y : FWV) (hx : FVal t 1 x) (hy : FVal t 1 y)
    (h : FA x y) : FA (Fphi r x) (Fphi r y) := by
  cases t <;>
  rcases x with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, g, i⟩ <;> rcases y with ⟨k', i'⟩ | ⟨k', i'⟩ | ⟨k', g', i'⟩ <;>
  simp [FA, fwAdj, FVal, Fphi] at hx hy h ⊢ <;>
  (try split_ifs) <;> omega

end ZoomN3
