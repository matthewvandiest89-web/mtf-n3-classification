/-
From any positive admissible integer weighting to one with `δ = n/3` exactly
(used for Theorem A (b): in the classes (A), (V) both `δ > n/3` and `δ = n/3` occur).
-/
import ZoomN3.Vega5

set_option linter.deprecated false

namespace ZoomN3

open Classical in
theorem wdeg_add_single {V : Type*} [Fintype V] (G : SimpleGraph V) (m : V → ℕ) (v0 v : V) :
    wdeg G (fun u => m u + if u = v0 then 1 else 0) v =
      wdeg G m v + if G.Adj v v0 then 1 else 0 := by
  have e : (if G.Adj v v0 then 1 else 0) =
      ∑ u, if u = v0 then (if G.Adj v u then 1 else 0) else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ v0 (fun u => if G.Adj v u then 1 else 0)]
    simp
  unfold wdeg
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h2 : u = v0
  · subst h2; by_cases h1 : G.Adj v u <;> simp [h1]
  · by_cases h1 : G.Adj v u <;> simp [h1, h2]

open Classical in
/-- A positive admissible integer weighting can be modified to one with equality somewhere. -/
theorem exists_tight {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∀ (k : ℕ) (m : V → ℕ) (v0 : V), (∀ v, 0 < m v) → IntAdmissible G m →
      3 * wdeg G m v0 ≤ ∑ u, m u + k →
      ∃ m' : V → ℕ, (∀ v, 0 < m' v) ∧ IntAdmissible G m' ∧ ∃ v, ∑ u, m' u = 3 * wdeg G m' v := by
  intro k
  induction k with
  | zero =>
    intro m v0 hpos hadm hk
    exact ⟨m, hpos, hadm, v0, le_antisymm (hadm v0) (by simpa using hk)⟩
  | succ k ih =>
    intro m v0 hpos hadm hk
    by_cases heq : ∃ v, ∑ u, m u = 3 * wdeg G m v
    · exact ⟨m, hpos, hadm, heq⟩
    · push Not at heq
      have hsum : ∑ u, (m u + if u = v0 then 1 else 0) = ∑ u, m u + 1 := by
        rw [Finset.sum_add_distrib]; simp
      refine ih (fun u => m u + if u = v0 then 1 else 0) v0 (fun v => by have := hpos v; omega)
        (fun v => ?_) ?_
      · rw [hsum, wdeg_add_single]
        have h1 := hadm v
        have h2 := heq v
        omega
      · rw [hsum, wdeg_add_single, if_neg (G.loopless.irrefl v0)]
        omega

theorem tight_of_isAbove {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (h : IsAbove G) :
    ∃ m' : V → ℕ, (∀ v, 0 < m' v) ∧ IntAdmissible G m' ∧ ∃ v, ∑ u, m' u = 3 * wdeg G m' v := by
  obtain ⟨m, hpos, hab⟩ := h
  obtain ⟨v0⟩ := ‹Nonempty V›
  exact exists_tight G (3 * wdeg G m v0) m v0 hpos (fun v => (hab v).le) (by omega)

end ZoomN3
