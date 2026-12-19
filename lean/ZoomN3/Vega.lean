/-
Vega graphs `Υ_i^{μν}` for ALL `i ≥ 2` (paper Definition 2.9):
MTF, twin-free, `χ = 4`.
-/
import ZoomN3.NameGraph
import ZoomN3.CertsAV

set_option linter.deprecated false

namespace ZoomN3

theorem vega_eq (i : ℕ) (μ ν : Bool) : vega i μ ν = LG (vega00B i) (vegaKeep i μ ν) := rfl

/-- The names of `Υ_i^{μν}`. -/
def VVal (i : ℕ) (μ ν : Bool) (x : ℕ) : Prop :=
  x < 3 * i - 1 + 8 ∧ ¬ (μ = true ∧ x = 3 * i - 1 + 7) ∧ ¬ (ν = true ∧ x = 2 * i - 1)

theorem mem_vegaKeep (i : ℕ) (μ ν : Bool) (x : ℕ) : x ∈ vegaKeep i μ ν ↔ VVal i μ ν x := by
  simp [vegaKeep, VVal]
  intro _
  cases μ <;> cases ν <;> simp

theorem vegaKeep_nodup (i : ℕ) (μ ν : Bool) : (vegaKeep i μ ν).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem pairIn_top (a b : ℕ) : pairIn vegaTop a b = true ↔
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨
    (a = 5 ∧ b = 0) ∨ (a = 6 ∧ b = 0) ∨ (a = 6 ∧ b = 4) ∨ (a = 6 ∧ b = 2) ∨ (a = 7 ∧ b = 3) ∨
    (a = 7 ∧ b = 1) ∨ (a = 7 ∧ b = 5) ∨ (a = 6 ∧ b = 7) := by
  have e : ∀ x y : ℕ, (x = a ∧ y = b) ↔ (a = x ∧ b = y) := fun x y =>
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  simp [pairIn, vegaTop]
  simp only [e]

/-- One direction of the adjacency of `Υ_i^{00}`, in linear arithmetic. -/
def V1 (i p q : ℕ) : Prop :=
  (q < 3 * i - 1 ∧ p < 3 * i - 1 ∧
    ((p < q ∧ i ≤ q - p ∧ q - p ≤ 2 * i - 1) ∨
     (q < p ∧ i ≤ q + (3 * i - 1) - p ∧ q + (3 * i - 1) - p ≤ 2 * i - 1))) ∨
  (3 * i - 1 ≤ q ∧ p < 3 * i - 1 ∧
    (((q = 3 * i - 1 ∨ q = 3 * i - 1 + 3) ∧ p < i) ∨
     ((q = 3 * i - 1 + 4 ∨ q = 3 * i - 1 + 1) ∧ i ≤ p ∧ p < 2 * i) ∨
     ((q = 3 * i - 1 + 2 ∨ q = 3 * i - 1 + 5) ∧ 2 * i ≤ p))) ∨
  (3 * i - 1 ≤ q ∧ 3 * i - 1 ≤ p ∧
    ((p = 3 * i - 1 + 0 ∧ q = 3 * i - 1 + 1) ∨ (p = 3 * i - 1 + 1 ∧ q = 3 * i - 1 + 2) ∨
     (p = 3 * i - 1 + 2 ∧ q = 3 * i - 1 + 3) ∨ (p = 3 * i - 1 + 3 ∧ q = 3 * i - 1 + 4) ∨
     (p = 3 * i - 1 + 4 ∧ q = 3 * i - 1 + 5) ∨ (p = 3 * i - 1 + 5 ∧ q = 3 * i - 1 + 0) ∨
     (p = 3 * i - 1 + 6 ∧ q = 3 * i - 1 + 0) ∨ (p = 3 * i - 1 + 6 ∧ q = 3 * i - 1 + 4) ∨
     (p = 3 * i - 1 + 6 ∧ q = 3 * i - 1 + 2) ∨ (p = 3 * i - 1 + 7 ∧ q = 3 * i - 1 + 3) ∨
     (p = 3 * i - 1 + 7 ∧ q = 3 * i - 1 + 1) ∨ (p = 3 * i - 1 + 7 ∧ q = 3 * i - 1 + 5) ∨
     (p = 3 * i - 1 + 6 ∧ q = 3 * i - 1 + 7)))

theorem vega00B_iff {i : ℕ} (hi : 1 ≤ i) (p q : ℕ) : vega00B i p q = true ↔ V1 i p q := by
  have hd : ∀ a b : ℕ, a < 3 * i - 1 → b < 3 * i - 1 →
      (b + (3 * i - 1) - a) % (3 * i - 1) =
        if a < b then b - a else if b < a then b + (3 * i - 1) - a else 0 := by
    intro a b ha hb
    split_ifs with h1 h2
    · have : b + (3 * i - 1) - a = (b - a) + (3 * i - 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
    · have : b + (3 * i - 1) - a = 3 * i - 1 := by omega
      rw [this, Nat.mod_self]
  unfold vega00B
  simp only
  by_cases hq : q < 3 * i - 1
  · rw [if_pos hq]
    by_cases hp : p < 3 * i - 1
    · have e : V1 i p q ↔ ((p < q ∧ i ≤ q - p ∧ q - p ≤ 2 * i - 1) ∨
          (q < p ∧ i ≤ q + (3 * i - 1) - p ∧ q + (3 * i - 1) - p ≤ 2 * i - 1)) := by
        unfold V1
        simp only [hq, hp, true_and, Nat.not_le.mpr hq, Nat.not_le.mpr hp, false_and, or_false]
      rw [e]
      simp only [andrasfaiB, hd p q hp hq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
      split_ifs <;> omega
    · have e : ¬ V1 i p q := by
        unfold V1
        simp only [hq, hp, true_and, Nat.not_le.mpr hq, false_and, and_false, or_false, not_false_eq_true]
      simp only [Bool.and_eq_true, Nat.blt_eq, hp, and_false, false_iff]
      exact e
  · rw [if_neg hq]
    by_cases hp : p < 3 * i - 1
    · rw [if_pos hp]
      have e : V1 i p q ↔ (((q = 3 * i - 1 ∨ q = 3 * i - 1 + 3) ∧ p < i) ∨
          ((q = 3 * i - 1 + 4 ∨ q = 3 * i - 1 + 1) ∧ i ≤ p ∧ p < 2 * i) ∨
          ((q = 3 * i - 1 + 2 ∨ q = 3 * i - 1 + 5) ∧ 2 * i ≤ p)) := by
        unfold V1
        simp only [hq, hp, true_and, Nat.not_lt.mp hq, Nat.not_le.mpr hp, false_and, and_false,
          or_false, false_or]
      rw [e]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq]
      omega
    · rw [if_neg hp, pairIn_top]
      have e : ∀ a c : ℕ, (p - (3 * i - 1) = a ∧ q - (3 * i - 1) = c) ↔
          (p = 3 * i - 1 + a ∧ q = 3 * i - 1 + c) := by intro a c; omega
      unfold V1
      simp only [hq, hp, true_and, Nat.not_lt.mp hq, Nat.not_lt.mp hp, false_and, and_false,
        false_or, e]

/-- Symmetric adjacency of `Υ_i` on names. -/
def VA (i p q : ℕ) : Prop := p ≠ q ∧ (V1 i p q ∨ V1 i q p)

theorem BA_vega {i : ℕ} (hi : 1 ≤ i) (p q : ℕ) : BA (vega00B i) p q ↔ VA i p q := by
  unfold BA VA
  rw [vega00B_iff hi, vega00B_iff hi]

set_option maxHeartbeats 4000000 in
theorem V_triFree (i : ℕ) (hi : 2 ≤ i) (x y z : ℕ) (hx : x < 3 * i - 1 + 8)
    (hy : y < 3 * i - 1 + 8) (hz : z < 3 * i - 1 + 8)
    (h1 : VA i x y) (h2 : VA i y z) (h3 : VA i x z) : False := by
  unfold VA V1 at *
  rcases lt_or_ge x (3 * i - 1) with hx' | hx' <;> rcases lt_or_ge y (3 * i - 1) with hy' | hy' <;>
  rcases lt_or_ge z (3 * i - 1) with hz' | hz' <;> omega

end ZoomN3
