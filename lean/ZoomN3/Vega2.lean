import ZoomN3.Vega

set_option linter.deprecated false

namespace ZoomN3

/-- Adjacency inside the Andrásfai part. -/
theorem VA_GG {i x z : ℕ} (hx : x < 3 * i - 1) (hz : z < 3 * i - 1) :
    VA i x z ↔ (x + i ≤ z ∧ z + 1 ≤ x + 2 * i) ∨ (z + i ≤ x ∧ x + 1 ≤ z + 2 * i) := by
  unfold VA V1
  simp only [hx, hz, true_and, Nat.not_le.mpr hx, Nat.not_le.mpr hz, false_and, or_false]
  omega

/-- Adjacency between the Andrásfai part and the top vertex number `h`. -/
theorem VA_GT {i x : ℕ} (hx : x < 3 * i - 1) (h : ℕ) :
    VA i x (3 * i - 1 + h) ↔ ((h = 0 ∨ h = 3) ∧ x < i) ∨ ((h = 4 ∨ h = 1) ∧ i ≤ x ∧ x < 2 * i) ∨
      ((h = 2 ∨ h = 5) ∧ 2 * i ≤ x) := by
  unfold VA V1
  simp only [hx, true_and, Nat.not_le.mpr hx, false_and, and_false, or_false, false_or,
    Nat.le_add_right, Nat.not_lt.mpr (Nat.le_add_right (3 * i - 1) h)]
  omega

theorem VA_TG {i x : ℕ} (hx : x < 3 * i - 1) (h : ℕ) :
    VA i (3 * i - 1 + h) x ↔ ((h = 0 ∨ h = 3) ∧ x < i) ∨ ((h = 4 ∨ h = 1) ∧ i ≤ x ∧ x < 2 * i) ∨
      ((h = 2 ∨ h = 5) ∧ 2 * i ≤ x) := by
  rw [← VA_GT hx h]
  unfold VA
  constructor <;> exact fun h => ⟨h.1.symm, h.2.symm⟩

/-- The top graph on `{0..7}` = `a v c u b w x y`. -/
def topAdj (a b : ℕ) : Bool := pairIn vegaTop a b || pairIn vegaTop b a

set_option maxHeartbeats 4000000 in
theorem VA_TT {i : ℕ} (a b : ℕ) (ha : a < 8) (hb : b < 8) :
    VA i (3 * i - 1 + a) (3 * i - 1 + b) ↔ topAdj a b = true := by
  interval_cases a <;> interval_cases b <;>
  simp [VA, V1, topAdj, pairIn, vegaTop]

/-- Adjacency of an Andrásfai vertex to an arbitrary name. -/
theorem VA_G {i x : ℕ} (hx : x < 3 * i - 1) (z : ℕ) :
    VA i x z ↔ (z < 3 * i - 1 ∧ ((x + i ≤ z ∧ z + 1 ≤ x + 2 * i) ∨ (z + i ≤ x ∧ x + 1 ≤ z + 2 * i))) ∨
      (((z = 3 * i - 1 ∨ z = 3 * i - 1 + 3) ∧ x < i) ∨
       ((z = 3 * i - 1 + 4 ∨ z = 3 * i - 1 + 1) ∧ i ≤ x ∧ x < 2 * i) ∨
       ((z = 3 * i - 1 + 2 ∨ z = 3 * i - 1 + 5) ∧ 2 * i ≤ x)) := by
  by_cases hz : z < 3 * i - 1
  · rw [VA_GG hx hz]; omega
  · obtain ⟨h, rfl⟩ : ∃ h, z = 3 * i - 1 + h := ⟨z - (3 * i - 1), by omega⟩
    rw [VA_GT hx h]; omega

theorem VA_symm {i x y : ℕ} (h : VA i x y) : VA i y x := ⟨h.1.symm, h.2.symm⟩
theorem VA_comm {i : ℕ} (x y : ℕ) : VA i x y ↔ VA i y x := ⟨VA_symm, VA_symm⟩

theorem VVal_cases {i : ℕ} {μ ν : Bool} {x : ℕ} (hx : VVal i μ ν x) :
    x < 3 * i - 1 ∨ ∃ h, h < 8 ∧ x = 3 * i - 1 + h := by
  have := hx.1
  by_cases h : x < 3 * i - 1
  · exact Or.inl h
  · exact Or.inr ⟨x - (3 * i - 1), by omega, by omega⟩

/-! ### Common neighbours -/

theorem V_common_GG_lt (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (x y : ℕ) (hx : VVal i μ ν x)
    (hy : VVal i μ ν y) (hx' : x < 3 * i - 1) (hy' : y < 3 * i - 1)
    (hlt : x < y) (hna : ¬ VA i x y) : ∃ z, VVal i μ ν z ∧ VA i x z ∧ VA i y z := by
  rw [VA_GG hx' hy'] at hna
  have hxν := hx.2.2
  have hyν := hy.2.2
  by_cases h1 : y < i
  · exact ⟨3 * i - 1 + 0, ⟨by omega, by omega, by omega⟩, by rw [VA_GT hx']; omega,
      by rw [VA_GT hy']; omega⟩
  by_cases h2 : i ≤ x ∧ y < 2 * i
  · exact ⟨3 * i - 1 + 4, ⟨by omega, by omega, by omega⟩, by rw [VA_GT hx']; omega,
      by rw [VA_GT hy']; omega⟩
  by_cases h3 : 2 * i ≤ x
  · exact ⟨3 * i - 1 + 2, ⟨by omega, by omega, by omega⟩, by rw [VA_GT hx']; omega,
      by rw [VA_GT hy']; omega⟩
  by_cases h4 : x + 2 * i ≤ y
  · exact ⟨x + i, ⟨by omega, by omega, by omega⟩, by rw [VA_GG hx' (by omega)]; omega,
      by rw [VA_GG hy' (by omega)]; omega⟩
  by_cases h5 : y < 2 * i
  · exact ⟨y + i, ⟨by omega, by omega, by omega⟩, by rw [VA_GG hx' (by omega)]; omega,
      by rw [VA_GG hy' (by omega)]; omega⟩
  · exact ⟨x - i, ⟨by omega, by omega, by omega⟩, by rw [VA_GG hx' (by omega)]; omega,
      by rw [VA_GG hy' (by omega)]; omega⟩

set_option maxHeartbeats 4000000 in
theorem V_common_GT (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (x h : ℕ) (hx' : x < 3 * i - 1)
    (hh : h < 8) (hna : ¬ VA i x (3 * i - 1 + h)) :
    ∃ z, VVal i μ ν z ∧ VA i x z ∧ VA i (3 * i - 1 + h) z := by
  rw [VA_GT hx'] at hna
  have T : ∀ k, k < 6 → VA i x (3 * i - 1 + k) → topAdj h k = true →
      ∃ z, VVal i μ ν z ∧ VA i x z ∧ VA i (3 * i - 1 + h) z := fun k hk h1 h2 =>
    ⟨3 * i - 1 + k, ⟨by omega, by omega, by omega⟩, h1, (VA_TT h k hh (by omega)).mpr h2⟩
  by_cases h1 : x < i
  · have a0 : VA i x (3 * i - 1 + 0) := by rw [VA_GT hx']; omega
    have a3 : VA i x (3 * i - 1 + 3) := by rw [VA_GT hx']; omega
    interval_cases h <;> first | omega | exact T 0 (by omega) a0 (by decide) |
      exact T 3 (by omega) a3 (by decide)
  by_cases h2 : x < 2 * i
  · have a1 : VA i x (3 * i - 1 + 1) := by rw [VA_GT hx']; omega
    have a4 : VA i x (3 * i - 1 + 4) := by rw [VA_GT hx']; omega
    interval_cases h <;> first | omega | exact T 1 (by omega) a1 (by decide) |
      exact T 4 (by omega) a4 (by decide)
  · have a2 : VA i x (3 * i - 1 + 2) := by rw [VA_GT hx']; omega
    have a5 : VA i x (3 * i - 1 + 5) := by rw [VA_GT hx']; omega
    interval_cases h <;> first | omega | exact T 2 (by omega) a2 (by decide) |
      exact T 5 (by omega) a5 (by decide)

set_option maxHeartbeats 4000000 in
theorem V_common_TT (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (a b : ℕ) (ha : a < 8) (hb : b < 8)
    (hne : a ≠ b) (hna : topAdj a b = false) :
    ∃ z, VVal i μ ν z ∧ VA i (3 * i - 1 + a) z ∧ VA i (3 * i - 1 + b) z := by
  have T : ∀ k, k < 6 → topAdj a k = true → topAdj b k = true →
      ∃ z, VVal i μ ν z ∧ VA i (3 * i - 1 + a) z ∧ VA i (3 * i - 1 + b) z := fun k hk h1 h2 =>
    ⟨3 * i - 1 + k, ⟨by omega, by omega, by omega⟩, (VA_TT a k ha (by omega)).mpr h1,
      (VA_TT b k hb (by omega)).mpr h2⟩
  have G : ∀ z, z < 3 * i - 1 → z ≠ 2 * i - 1 → VA i (3 * i - 1 + a) z → VA i (3 * i - 1 + b) z →
      ∃ z, VVal i μ ν z ∧ VA i (3 * i - 1 + a) z ∧ VA i (3 * i - 1 + b) z := fun z hz hz' h1 h2 =>
    ⟨z, ⟨by omega, by omega, by omega⟩, h1, h2⟩
  have g0 : (0 : ℕ) < 3 * i - 1 := by omega
  have g1 : i < 3 * i - 1 := by omega
  have g2 : 2 * i < 3 * i - 1 := by omega
  interval_cases a <;> interval_cases b <;>
  first
  | exact absurd rfl hne
  | exact absurd hna (by decide)
  | exact T 0 (by omega) (by decide) (by decide)
  | exact T 1 (by omega) (by decide) (by decide)
  | exact T 2 (by omega) (by decide) (by decide)
  | exact T 3 (by omega) (by decide) (by decide)
  | exact T 4 (by omega) (by decide) (by decide)
  | exact T 5 (by omega) (by decide) (by decide)
  | exact G 0 g0 (by omega) (by rw [VA_TG g0]; omega) (by rw [VA_TG g0]; omega)
  | exact G i g1 (by omega) (by rw [VA_TG g1]; omega) (by rw [VA_TG g1]; omega)
  | exact G (2 * i) g2 (by omega) (by rw [VA_TG g2]; omega) (by rw [VA_TG g2]; omega)

theorem V_common (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (x y : ℕ) (hx : VVal i μ ν x)
    (hy : VVal i μ ν y) (hne : x ≠ y) (hna : ¬ VA i x y) :
    ∃ z, VVal i μ ν z ∧ VA i x z ∧ VA i y z := by
  rcases VVal_cases hx with hx' | ⟨a, ha, rfl⟩ <;> rcases VVal_cases hy with hy' | ⟨b, hb, rfl⟩
  · rcases lt_trichotomy x y with h | h | h
    · exact V_common_GG_lt i μ ν hi x y hx hy hx' hy' h hna
    · exact absurd h hne
    · obtain ⟨z, hz, h1, h2⟩ := V_common_GG_lt i μ ν hi y x hy hx hy' hx' h (fun h' => hna (VA_symm h'))
      exact ⟨z, hz, h2, h1⟩
  · exact V_common_GT i μ ν hi x b hx' hb hna
  · obtain ⟨z, hz, h1, h2⟩ := V_common_GT i μ ν hi y a hy' ha (fun h' => hna (VA_symm h'))
    exact ⟨z, hz, h2, h1⟩
  · refine V_common_TT i μ ν hi a b ha hb (fun e => hne (by rw [e])) ?_
    rw [VA_TT a b ha hb] at hna
    simpa using hna

end ZoomN3
