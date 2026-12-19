import ZoomN3.Vega2

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ZoomN3

/-! ### Twin-free -/

set_option maxHeartbeats 4000000 in
theorem V_twin_GG_lt (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (x y : ℕ)
    (hx' : x < 3 * i - 1) (hy' : y < 3 * i - 1) (hlt : x < y)
    (ht : ∀ z, VVal i μ ν z → (VA i x z ↔ VA i y z)) : False := by
  have T : ∀ k, k < 6 → (VA i x (3 * i - 1 + k) ↔ VA i y (3 * i - 1 + k)) := fun k hk =>
    ht _ ⟨by omega, by omega, by omega⟩
  have t0 := T 0 (by omega)
  have t4 := T 4 (by omega)
  have t2 := T 2 (by omega)
  rw [VA_GT hx', VA_GT hy'] at t0 t4 t2
  have G : ∀ z, z < 3 * i - 1 → z ≠ 2 * i - 1 →
      (((x + i ≤ z ∧ z + 1 ≤ x + 2 * i) ∨ (z + i ≤ x ∧ x + 1 ≤ z + 2 * i)) ↔
       ((y + i ≤ z ∧ z + 1 ≤ y + 2 * i) ∨ (z + i ≤ y ∧ y + 1 ≤ z + 2 * i))) := fun z hz hz' => by
    rw [← VA_GG hx' hz, ← VA_GG hy' hz]
    exact ht z ⟨by omega, by omega, by omega⟩
  have g1 := G (y - i)
  have g2 := G (y + (2 * i - 1))
  have g3 := G (x + (2 * i - 1))
  have g4 := G (x + i)
  have g5 := G (y + i)
  have g6 := G (x - i)
  have g7 := G (y - (2 * i - 1))
  have g8 := G (x - (2 * i - 1))
  clear G T ht
  omega

theorem V_twin_GT (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (x h : ℕ) (hx' : x < 3 * i - 1) (hh : h < 8)
    (ht : ∀ z, VVal i μ ν z → (VA i x z ↔ VA i (3 * i - 1 + h) z)) : False := by
  have T : ∀ k, k < 6 → (((k = 0 ∨ k = 3) ∧ x < i) ∨ ((k = 4 ∨ k = 1) ∧ i ≤ x ∧ x < 2 * i) ∨
      ((k = 2 ∨ k = 5) ∧ 2 * i ≤ x) ↔ topAdj h k = true) := fun k hk => by
    rw [← VA_GT hx' k, ← VA_TT h k hh (by omega)]
    exact ht _ ⟨by omega, by omega, by omega⟩
  have t0 := T 0 (by omega)
  have t1 := T 1 (by omega)
  have t2 := T 2 (by omega)
  have t3 := T 3 (by omega)
  have t4 := T 4 (by omega)
  have t5 := T 5 (by omega)
  clear T ht
  interval_cases h <;> simp [topAdj, pairIn, vegaTop] at t0 t1 t2 t3 t4 t5 <;> omega

set_option maxHeartbeats 4000000 in
theorem V_twin_TT (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (a b : ℕ) (ha : a < 8) (hb : b < 8)
    (hne : a ≠ b)
    (ht : ∀ z, VVal i μ ν z → (VA i (3 * i - 1 + a) z ↔ VA i (3 * i - 1 + b) z)) : False := by
  have T : ∀ k, k < 7 → (topAdj a k = true ↔ topAdj b k = true) := fun k hk => by
    rw [← VA_TT a k ha (by omega), ← VA_TT b k hb (by omega)]
    exact ht _ ⟨by omega, by omega, by omega⟩
  have G : ∀ z, z < 3 * i - 1 → z ≠ 2 * i - 1 →
      (VA i (3 * i - 1 + a) z ↔ VA i (3 * i - 1 + b) z) := fun z hz hz' =>
    ht z ⟨by omega, by omega, by omega⟩
  have g0 := G 0 (by omega) (by omega)
  have g1 := G i (by omega) (by omega)
  have g2 := G (2 * i) (by omega) (by omega)
  rw [VA_TG (by omega), VA_TG (by omega)] at g0 g1 g2
  clear G ht
  interval_cases a <;> interval_cases b <;>
  first
  | exact absurd rfl hne
  | exact absurd (T 0 (by omega)) (by decide)
  | exact absurd (T 1 (by omega)) (by decide)
  | exact absurd (T 2 (by omega)) (by decide)
  | exact absurd (T 3 (by omega)) (by decide)
  | exact absurd (T 4 (by omega)) (by decide)
  | exact absurd (T 5 (by omega)) (by decide)
  | exact absurd (T 6 (by omega)) (by decide)
  | omega

theorem V_twin (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (x y : ℕ) (hx : VVal i μ ν x)
    (hy : VVal i μ ν y) (ht : ∀ z, VVal i μ ν z → (VA i x z ↔ VA i y z)) : x = y := by
  by_contra hne
  rcases VVal_cases hx with hx' | ⟨a, ha, rfl⟩ <;> rcases VVal_cases hy with hy' | ⟨b, hb, rfl⟩
  · rcases lt_trichotomy x y with h | h | h
    · exact V_twin_GG_lt i μ ν hi x y hx' hy' h ht
    · exact hne h
    · exact V_twin_GG_lt i μ ν hi y x hy' hx' h fun z hz => (ht z hz).symm
  · exact V_twin_GT i μ ν hi x b hx' hb ht
  · exact V_twin_GT i μ ν hi y a hy' ha fun z hz => (ht z hz).symm
  · exact V_twin_TT i μ ν hi a b ha hb (fun e => hne (by rw [e])) ht

/-! ### Colourings -/

def topCol : ℕ → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => 3 | 6 => 2 | _ => 1

def Vcol (i x : ℕ) : Fin 4 :=
  if x < i then 0 else if x < 2 * i then 1 else if x < 3 * i - 1 then 2 else topCol (x - (3 * i - 1))

theorem Vcol_top (i h : ℕ) (hi : 2 ≤ i) : Vcol i (3 * i - 1 + h) = topCol h := by
  unfold Vcol
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1; omega

theorem V_col_GT (i : ℕ) (hi : 2 ≤ i) (x h : ℕ) (hx' : x < 3 * i - 1) (hh : h < 8)
    (hadj : VA i x (3 * i - 1 + h)) : Vcol i x ≠ Vcol i (3 * i - 1 + h) := by
  rw [VA_GT hx'] at hadj
  rw [Vcol_top i h hi]
  unfold Vcol
  interval_cases h <;> simp only [topCol] <;> split_ifs <;> first | omega | decide

theorem V_col (i : ℕ) (hi : 2 ≤ i) (x y : ℕ) (hx : x < 3 * i - 1 + 8) (hy : y < 3 * i - 1 + 8)
    (hadj : VA i x y) : Vcol i x ≠ Vcol i y := by
  by_cases hx' : x < 3 * i - 1 <;> by_cases hy' : y < 3 * i - 1
  · rw [VA_GG hx' hy'] at hadj
    unfold Vcol
    split_ifs <;> first | omega | decide
  · obtain ⟨h, rfl⟩ : ∃ h, y = 3 * i - 1 + h := ⟨y - (3 * i - 1), by omega⟩
    exact V_col_GT i hi x h hx' (by omega) hadj
  · obtain ⟨h, rfl⟩ : ∃ h, x = 3 * i - 1 + h := ⟨x - (3 * i - 1), by omega⟩
    exact (V_col_GT i hi y h hy' (by omega) (VA_symm hadj)).symm
  · obtain ⟨a, rfl⟩ : ∃ h, x = 3 * i - 1 + h := ⟨x - (3 * i - 1), by omega⟩
    obtain ⟨b, rfl⟩ : ∃ h, y = 3 * i - 1 + h := ⟨y - (3 * i - 1), by omega⟩
    have ha : a < 8 := by omega
    have hb : b < 8 := by omega
    rw [VA_TT a b ha hb] at hadj
    rw [Vcol_top i a hi, Vcol_top i b hi]
    interval_cases a <;> interval_cases b <;> first | exact absurd hadj (by decide) | decide

/-! ### The homomorphism `Υ_2 → Υ_i` -/

def Vphi (i v : ℕ) : ℕ :=
  if v = 0 then 0 else if v = 1 then i - 1 else if v = 2 then i else if v = 3 then 2 * i - 1
  else if v = 4 then 2 * i else 3 * i - 1 + (v - 5)

theorem Vphi_val (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (v : ℕ) (hv : VVal 2 μ ν v) :
    VVal i μ ν (Vphi i v) := by
  obtain ⟨h1, h2, h3⟩ := hv
  unfold Vphi
  refine ⟨by split_ifs <;> omega, fun h => h2 ⟨h.1, ?_⟩, fun h => h3 ⟨h.1, ?_⟩⟩
  · have := h.2; split_ifs at this <;> omega
  · have := h.2; split_ifs at this <;> omega

theorem Vphi_G (i x : ℕ) (hi : 2 ≤ i) (hx : x < 5) :
    Vphi i x < 3 * i - 1 ∧ (x < 2 ↔ Vphi i x < i) ∧ (x < 4 ↔ Vphi i x < 2 * i) := by
  unfold Vphi; interval_cases x <;> simp <;> omega

theorem Vphi_T (i h : ℕ) : Vphi i (3 * 2 - 1 + h) = 3 * i - 1 + h := by
  unfold Vphi
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  omega

theorem Vphi_adj_GT (i : ℕ) (hi : 2 ≤ i) (x h : ℕ) (hx : x < 5)
    (hadj : VA 2 x (3 * 2 - 1 + h)) : VA i (Vphi i x) (Vphi i (3 * 2 - 1 + h)) := by
  rw [VA_GT (by omega)] at hadj
  obtain ⟨h1, h2, h3⟩ := Vphi_G i x hi hx
  rw [Vphi_T, VA_GT h1]
  omega

theorem Vphi_adj (i : ℕ) (hi : 2 ≤ i) (x y : ℕ) (hx : x < 13) (hy : y < 13) (h : VA 2 x y) :
    VA i (Vphi i x) (Vphi i y) := by
  by_cases hx' : x < 5 <;> by_cases hy' : y < 5
  · rw [VA_GG (by omega) (by omega)] at h
    obtain ⟨h1, -, -⟩ := Vphi_G i x hi hx'
    obtain ⟨h2, -, -⟩ := Vphi_G i y hi hy'
    rw [VA_GG h1 h2]
    unfold Vphi
    interval_cases x <;> interval_cases y <;> simp at h ⊢ <;> omega
  · obtain ⟨b, rfl⟩ : ∃ b, y = 3 * 2 - 1 + b := ⟨y - 5, by omega⟩
    exact Vphi_adj_GT i hi x b hx' h
  · obtain ⟨a, rfl⟩ : ∃ a, x = 3 * 2 - 1 + a := ⟨x - 5, by omega⟩
    exact VA_symm (Vphi_adj_GT i hi y a hy' (VA_symm h))
  · obtain ⟨a, rfl⟩ : ∃ a, x = 3 * 2 - 1 + a := ⟨x - 5, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = 3 * 2 - 1 + b := ⟨y - 5, by omega⟩
    rw [VA_TT a b (by omega) (by omega)] at h
    rw [Vphi_T, Vphi_T, VA_TT a b (by omega) (by omega)]
    exact h

end ZoomN3
