/-
Vega graphs for all `i ≥ 2`: the regular integer weighting (degree `d = 9i − 6 − μ − ν`, total
`D = 27i − 19 − 3μ − 3ν`, `3d = D + 1`), hence `t* > 1/3` (`IsAbove`).
-/
import ZoomN3.Vega4

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ZoomN3

/-- Telescoping: if `F (t+1) = F t + W t` then `Σ_{a ≤ y < b} W y + F a = F b`. -/
theorem lsum_interval (W F : ℕ → ℕ) : ∀ (n : ℕ) (_ : ∀ t, t < n → F (t + 1) = F t + W t)
    (a b : ℕ) (_ : a ≤ b) (_ : b ≤ n),
    ((List.range n).map fun y => if a ≤ y ∧ y < b then W y else 0).sum + F a = F b := by
  intro n
  induction n with
  | zero =>
    intro hF a b hab hb
    have h1 : b = 0 := by omega
    have h2 : a = 0 := by omega
    subst h1 h2
    simp
  | succ n ih =>
    intro hF a b hab hb
    have ih' := ih (fun t ht => hF t (by omega))
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hbn : b ≤ n
    · rw [if_neg (by omega)]
      have := ih' a b hab hbn
      omega
    · have hb' : b = n + 1 := by omega
      subst hb'
      by_cases han : a ≤ n
      · have e : ((List.range n).map fun y => if a ≤ y ∧ y < n + 1 then W y else 0) =
            (List.range n).map fun y => if a ≤ y ∧ y < n then W y else 0 :=
          List.map_congr_left fun y hy => by
            have := List.mem_range.mp hy
            exact if_congr (by omega) rfl rfl
        rw [e, if_pos ⟨han, by omega⟩]
        have := ih' a n han le_rfl
        have := hF n (by omega)
        omega
      · have ha : a = n + 1 := by omega
        subst ha
        have e : ((List.range n).map fun y => if n + 1 ≤ y ∧ y < n + 1 then W y else 0) =
            (List.range n).map fun _ => 0 :=
          List.map_congr_left fun y hy => by rw [if_neg (by omega)]
        rw [e, if_neg (by omega)]
        simp

/-- Weights on the Andrásfai part. -/
def VW (i : ℕ) (ν : Bool) (y : ℕ) : ℕ :=
  if ν then (if y = 0 ∨ y = i - 1 then 2 else if y = 2 * i - 1 then 0 else 3)
  else (if y = 0 ∨ y = 2 * i - 1 then 1 else 3)

/-- Prefix sums of `VW`. -/
def VF (i : ℕ) (ν : Bool) (t : ℕ) : ℕ :=
  if ν then 3 * t - min t 1 - min (t - (i - 1)) 1 - 3 * min (t - (2 * i - 1)) 1
  else 3 * t - 2 * min t 1 - 2 * min (t - (2 * i - 1)) 1

theorem VF_succ (i : ℕ) (ν : Bool) (hi : 2 ≤ i) (t : ℕ) : VF i ν (t + 1) = VF i ν t + VW i ν t := by
  cases ν <;> simp only [VF, VW, if_true, Bool.false_eq_true, if_false] <;> split_ifs <;> omega

theorem VF_false (i : ℕ) (hi : 2 ≤ i) (t : ℕ) :
    (t = 0 → VF i false t = 0) ∧ (1 ≤ t → t ≤ 2 * i - 1 → VF i false t = 3 * t - 2) ∧
      (2 * i ≤ t → VF i false t = 3 * t - 4) := by
  simp only [VF, Bool.false_eq_true, if_false]; omega

theorem VF_true (i : ℕ) (hi : 2 ≤ i) (t : ℕ) :
    (t = 0 → VF i true t = 0) ∧ (1 ≤ t → t ≤ i - 1 → VF i true t = 3 * t - 1) ∧
      (i ≤ t → t ≤ 2 * i - 1 → VF i true t = 3 * t - 2) ∧ (2 * i ≤ t → VF i true t = 3 * t - 5) := by
  simp only [VF, if_true]; omega

/-- Weights on the top part `a v c u b w x y`. -/
def topW (i : ℕ) (μ ν : Bool) : ℕ → ℕ
  | 0 => 3 * i - 2
  | 1 => 3 * i - 2 - ν.toNat - μ.toNat
  | 2 => 3 * i - 3
  | 3 => 3 * i - 2 - μ.toNat
  | 4 => 3 * i - 2 - ν.toNat
  | 5 => 3 * i - 3 - μ.toNat
  | 6 => 1 + μ.toNat
  | 7 => 1 - μ.toNat
  | _ => 0

/-- The regular weighting of `Υ_i^{μν}` (0 on the deleted names). -/
def Vmu (i : ℕ) (μ ν : Bool) (x : ℕ) : ℕ :=
  if x < 3 * i - 1 then VW i ν x else topW i μ ν (x - (3 * i - 1))

theorem VG_sum (i : ℕ) (ν : Bool) (hi : 2 ≤ i) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 3 * i - 1) :
    ((List.range (3 * i - 1)).map fun y => if a ≤ y ∧ y < b then VW i ν y else 0).sum +
      VF i ν a = VF i ν b :=
  lsum_interval _ _ _ (fun t _ => VF_succ i ν hi t) a b hab hb

open Classical in
/-- The weighted degree of a name, split into the Andrásfai part and the eight top terms. -/
noncomputable def Vdeg (i : ℕ) (μ ν : Bool) (x : ℕ) : ℕ :=
  ((List.range (3 * i - 1)).map fun y => if VA i x y then VW i ν y else 0).sum +
  ((if VA i x (3 * i - 1 + 0) then topW i μ ν 0 else 0) +
   (if VA i x (3 * i - 1 + 1) then topW i μ ν 1 else 0) +
   (if VA i x (3 * i - 1 + 2) then topW i μ ν 2 else 0) +
   (if VA i x (3 * i - 1 + 3) then topW i μ ν 3 else 0) +
   (if VA i x (3 * i - 1 + 4) then topW i μ ν 4 else 0) +
   (if VA i x (3 * i - 1 + 5) then topW i μ ν 5 else 0) +
   (if VA i x (3 * i - 1 + 6) then topW i μ ν 6 else 0) +
   (if VA i x (3 * i - 1 + 7) then topW i μ ν 7 else 0))

set_option maxHeartbeats 20000000 in
open Classical in
theorem Vdeg_G (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (x : ℕ) (hx : x < 3 * i - 1)
    (hν : ¬ (ν = true ∧ x = 2 * i - 1)) :
    Vdeg i μ ν x = 9 * i - 6 - μ.toNat - ν.toNat := by
  unfold Vdeg
  have e : ((List.range (3 * i - 1)).map fun y => if VA i x y then VW i ν y else 0) =
      (List.range (3 * i - 1)).map fun y =>
        (if min (x + i) (3 * i - 1) ≤ y ∧ y < min (x + 2 * i) (3 * i - 1) then VW i ν y else 0) +
        (if x + 1 - 2 * i ≤ y ∧ y < x + 1 - i then VW i ν y else 0) :=
    List.map_congr_left fun y hy => by
      have hy' := List.mem_range.mp hy
      rw [if_congr (VA_GG hx hy') rfl rfl]
      split_ifs <;> omega
  rw [e, List.sum_map_add]
  have s1 := VG_sum i ν hi (min (x + i) (3 * i - 1)) (min (x + 2 * i) (3 * i - 1)) (by omega)
    (by omega)
  have s2 := VG_sum i ν hi (x + 1 - 2 * i) (x + 1 - i) (by omega) (by omega)
  simp only [VA_GT hx]
  revert s1 s2
  generalize ((List.range (3 * i - 1)).map fun y =>
    if min (x + i) (3 * i - 1) ≤ y ∧ y < min (x + 2 * i) (3 * i - 1) then VW i ν y else 0).sum = S1
  generalize ((List.range (3 * i - 1)).map fun y =>
    if x + 1 - 2 * i ≤ y ∧ y < x + 1 - i then VW i ν y else 0).sum = S2
  intro s1 s2
  cases ν
  · skip
    by_cases h1 : x < i
    · have h2 : ¬ i ≤ x := by omega
      have h3 : ¬ 2 * i ≤ x := by omega
      have m1 : min (x + i) (3 * i - 1) = x + i := by omega
      have m2 : min (x + 2 * i) (3 * i - 1) = x + 2 * i := by omega
      have m3 : x + 1 - 2 * i = 0 := by omega
      have m4 : x + 1 - i = 0 := by omega
      simp only [m1, m2, m3, m4] at s1 s2
      have v1 := (VF_false i hi (x + i)).2.1 (by omega) (by omega)
      have v2 := (VF_false i hi (x + 2 * i)).2.2 (by omega)
      have v3 := (VF_false i hi (0)).1 rfl
      clear e
      cases μ <;> simp [topW, h1, h2, h3] <;> omega
    by_cases h2 : x < 2 * i
    · have h1' : i ≤ x := by omega
      have h3 : ¬ 2 * i ≤ x := by omega
      have m1 : min (x + i) (3 * i - 1) = x + i := by omega
      have m2 : min (x + 2 * i) (3 * i - 1) = 3 * i - 1 := by omega
      have m3 : x + 1 - 2 * i = 0 := by omega
      simp only [m1, m2, m3] at s1 s2
      have v1 := (VF_false i hi (x + i)).2.2 (by omega)
      have v2 := (VF_false i hi (3 * i - 1)).2.2 (by omega)
      have v3 := (VF_false i hi (0)).1 rfl
      have v4 := (VF_false i hi (x + 1 - i)).2.1 (by omega) (by omega)
      clear e
      cases μ <;> simp [topW, h1, h1', h2, h3] <;> omega
    · have h1' : i ≤ x := by omega
      have h3 : 2 * i ≤ x := by omega
      have m1 : min (x + i) (3 * i - 1) = 3 * i - 1 := by omega
      have m2 : min (x + 2 * i) (3 * i - 1) = 3 * i - 1 := by omega
      simp only [m1, m2] at s1 s2
      have v1 := (VF_false i hi (3 * i - 1)).2.2 (by omega)
      have v2 := (VF_false i hi (x + 1 - 2 * i)).2.1 (by omega) (by omega)
      have v3 := (VF_false i hi (x + 1 - i)).2.1 (by omega) (by omega)
      clear e
      cases μ <;> simp [topW, h1, h1', h2, h3] <;> omega
  · simp only [true_and] at hν
    by_cases h1 : x < i
    · have h2 : ¬ i ≤ x := by omega
      have h3 : ¬ 2 * i ≤ x := by omega
      have m1 : min (x + i) (3 * i - 1) = x + i := by omega
      have m2 : min (x + 2 * i) (3 * i - 1) = x + 2 * i := by omega
      have m3 : x + 1 - 2 * i = 0 := by omega
      have m4 : x + 1 - i = 0 := by omega
      simp only [m1, m2, m3, m4] at s1 s2
      have v1 := (VF_true i hi (x + i)).2.2.1 (by omega) (by omega)
      have v2 := (VF_true i hi (x + 2 * i)).2.2.2 (by omega)
      have v3 := (VF_true i hi (0)).1 rfl
      clear e
      cases μ <;> simp [topW, h1, h2, h3] <;> omega
    by_cases h2 : x < 2 * i
    · have h1' : i ≤ x := by omega
      have h3 : ¬ 2 * i ≤ x := by omega
      have m1 : min (x + i) (3 * i - 1) = x + i := by omega
      have m2 : min (x + 2 * i) (3 * i - 1) = 3 * i - 1 := by omega
      have m3 : x + 1 - 2 * i = 0 := by omega
      simp only [m1, m2, m3] at s1 s2
      have v1 := (VF_true i hi (x + i)).2.2.2 (by omega)
      have v2 := (VF_true i hi (3 * i - 1)).2.2.2 (by omega)
      have v3 := (VF_true i hi (0)).1 rfl
      have v4 := (VF_true i hi (x + 1 - i)).2.1 (by omega) (by omega)
      clear e
      cases μ <;> simp [topW, h1, h1', h2, h3] <;> omega
    · have h1' : i ≤ x := by omega
      have h3 : 2 * i ≤ x := by omega
      have m1 : min (x + i) (3 * i - 1) = 3 * i - 1 := by omega
      have m2 : min (x + 2 * i) (3 * i - 1) = 3 * i - 1 := by omega
      simp only [m1, m2] at s1 s2
      have v1 := (VF_true i hi (3 * i - 1)).2.2.2 (by omega)
      have v2 := (VF_true i hi (x + 1 - 2 * i)).2.1 (by omega) (by omega)
      have v3 := (VF_true i hi (x + 1 - i)).2.2.1 (by omega) (by omega)
      clear e
      cases μ <;> simp [topW, h1, h1', h2, h3] <;> omega

open Classical in
theorem Vdeg_T_aux (i : ℕ) (ν : Bool) (hi : 2 ≤ i) (h a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ 3 * i - 1) (hc : ∀ y, y < 3 * i - 1 → (VA i (3 * i - 1 + h) y ↔ a ≤ y ∧ y < b)) :
    ((List.range (3 * i - 1)).map fun y => if VA i (3 * i - 1 + h) y then VW i ν y else 0).sum +
      VF i ν a = VF i ν b := by
  have e : ((List.range (3 * i - 1)).map fun y => if VA i (3 * i - 1 + h) y then VW i ν y else 0) =
      (List.range (3 * i - 1)).map fun y => if a ≤ y ∧ y < b then VW i ν y else 0 :=
    List.map_congr_left fun y hy => if_congr (hc y (List.mem_range.mp hy)) rfl rfl
  rw [e]
  exact VG_sum i ν hi a b hab hb

theorem VF_vals (i : ℕ) (ν : Bool) (hi : 2 ≤ i) :
    VF i ν 0 = 0 ∧ VF i ν i = 3 * i - 2 ∧ VF i ν (2 * i) = 6 * i - 4 - ν.toNat ∧
      VF i ν (3 * i - 1) = 9 * i - 7 - ν.toNat := by
  cases ν
  · exact ⟨(VF_false i hi 0).1 rfl, by rw [(VF_false i hi i).2.1 (by omega) (by omega)],
      by rw [(VF_false i hi (2 * i)).2.2 (by omega)]; simp; omega,
      by rw [(VF_false i hi (3 * i - 1)).2.2 (by omega)]; simp; omega⟩
  · exact ⟨(VF_true i hi 0).1 rfl, by rw [(VF_true i hi i).2.2.1 (by omega) (by omega)],
      by rw [(VF_true i hi (2 * i)).2.2.2 (by omega)]; simp; omega,
      by rw [(VF_true i hi (3 * i - 1)).2.2.2 (by omega)]; simp; omega⟩

set_option maxHeartbeats 4000000 in
open Classical in
theorem Vdeg_T (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (h : ℕ) (hh : h < 8)
    (hμ : ¬ (μ = true ∧ h = 7)) :
    Vdeg i μ ν (3 * i - 1 + h) = 9 * i - 6 - μ.toNat - ν.toNat := by
  obtain ⟨v0, v1, v2, v3⟩ := VF_vals i ν hi
  unfold Vdeg
  generalize hS : ((List.range (3 * i - 1)).map fun y =>
    if VA i (3 * i - 1 + h) y then VW i ν y else 0).sum = S
  have s' := hS
  clear hS
  interval_cases h
  · have s := Vdeg_T_aux i ν hi 0 (0) (i) (by omega) (by omega)
      (fun y hy => by rw [VA_TG hy]; omega)
    rw [s'] at s
    simp (disch := omega) only [VA_TT]
    cases μ <;> cases ν <;> simp [topAdj, pairIn, vegaTop, topW] at hμ v0 v1 v2 v3 s ⊢ <;> omega
  · have s := Vdeg_T_aux i ν hi 1 (i) (2 * i) (by omega) (by omega)
      (fun y hy => by rw [VA_TG hy]; omega)
    rw [s'] at s
    simp (disch := omega) only [VA_TT]
    cases μ <;> cases ν <;> simp [topAdj, pairIn, vegaTop, topW] at hμ v0 v1 v2 v3 s ⊢ <;> omega
  · have s := Vdeg_T_aux i ν hi 2 (2 * i) (3 * i - 1) (by omega) (by omega)
      (fun y hy => by rw [VA_TG hy]; omega)
    rw [s'] at s
    simp (disch := omega) only [VA_TT]
    cases μ <;> cases ν <;> simp [topAdj, pairIn, vegaTop, topW] at hμ v0 v1 v2 v3 s ⊢ <;> omega
  · have s := Vdeg_T_aux i ν hi 3 (0) (i) (by omega) (by omega)
      (fun y hy => by rw [VA_TG hy]; omega)
    rw [s'] at s
    simp (disch := omega) only [VA_TT]
    cases μ <;> cases ν <;> simp [topAdj, pairIn, vegaTop, topW] at hμ v0 v1 v2 v3 s ⊢ <;> omega
  · have s := Vdeg_T_aux i ν hi 4 (i) (2 * i) (by omega) (by omega)
      (fun y hy => by rw [VA_TG hy]; omega)
    rw [s'] at s
    simp (disch := omega) only [VA_TT]
    cases μ <;> cases ν <;> simp [topAdj, pairIn, vegaTop, topW] at hμ v0 v1 v2 v3 s ⊢ <;> omega
  · have s := Vdeg_T_aux i ν hi 5 (2 * i) (3 * i - 1) (by omega) (by omega)
      (fun y hy => by rw [VA_TG hy]; omega)
    rw [s'] at s
    simp (disch := omega) only [VA_TT]
    cases μ <;> cases ν <;> simp [topAdj, pairIn, vegaTop, topW] at hμ v0 v1 v2 v3 s ⊢ <;> omega
  · have s := Vdeg_T_aux i ν hi 6 (0) (0) (by omega) (by omega)
      (fun y hy => by rw [VA_TG hy]; omega)
    rw [s'] at s
    simp (disch := omega) only [VA_TT]
    cases μ <;> cases ν <;> simp [topAdj, pairIn, vegaTop, topW] at hμ v0 v1 v2 v3 s ⊢ <;> omega
  · have s := Vdeg_T_aux i ν hi 7 (0) (0) (by omega) (by omega)
      (fun y hy => by rw [VA_TG hy]; omega)
    rw [s'] at s
    simp (disch := omega) only [VA_TT]
    cases μ <;> cases ν <;> simp [topAdj, pairIn, vegaTop, topW] at hμ v0 v1 v2 v3 s ⊢ <;> omega

/-! ### From names to the graph -/

theorem sum_filter_zero (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ)
    (h : ∀ x, p x = false → f x = 0) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ih]
    · simp [List.filter_cons, hp, ih, h a (by simpa using hp)]

theorem range8_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range (n + 8)).map f).sum =
    ((List.range n).map f).sum + (f (n + 0) + f (n + 1) + f (n + 2) + f (n + 3) + f (n + 4) +
      f (n + 5) + f (n + 6) + f (n + 7)) := by
  simp [List.range_succ]
  omega

theorem keep_sum (i : ℕ) (μ ν : Bool) (f : ℕ → ℕ) (h7 : μ = true → f (3 * i - 1 + 7) = 0)
    (hν : ν = true → f (2 * i - 1) = 0) :
    ((vegaKeep i μ ν).map f).sum = ((List.range (3 * i - 1)).map f).sum +
      (f (3 * i - 1 + 0) + f (3 * i - 1 + 1) + f (3 * i - 1 + 2) + f (3 * i - 1 + 3) +
       f (3 * i - 1 + 4) + f (3 * i - 1 + 5) + f (3 * i - 1 + 6) + f (3 * i - 1 + 7)) := by
  unfold vegaKeep
  rw [sum_filter_zero _ _ f, range8_sum]
  intro x hx
  cases μ <;> cases ν <;> simp at hx h7 hν
  · rw [hx]; exact hν
  · rw [hx]; exact h7
  · by_cases hx' : x = 3 * i - 1 + 7
    · rw [hx']; exact h7
    · rw [hx hx']; exact hν

theorem Vmu_G (i : ℕ) (μ ν : Bool) {y : ℕ} (hy : y < 3 * i - 1) : Vmu i μ ν y = VW i ν y :=
  if_pos hy

theorem Vmu_T (i : ℕ) (μ ν : Bool) (k : ℕ) : Vmu i μ ν (3 * i - 1 + k) = topW i μ ν k := by
  unfold Vmu
  rw [if_neg (by omega)]
  congr 1; omega

theorem Vmu_total (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) :
    ((vegaKeep i μ ν).map (Vmu i μ ν)).sum = 27 * i - 19 - 3 * μ.toNat - 3 * ν.toNat := by
  rw [keep_sum]
  · have e : (List.range (3 * i - 1)).map (Vmu i μ ν) =
        (List.range (3 * i - 1)).map fun y => if 0 ≤ y ∧ y < 3 * i - 1 then VW i ν y else 0 :=
      List.map_congr_left fun y hy => by
        have := List.mem_range.mp hy
        rw [Vmu_G i μ ν this, if_pos ⟨by omega, this⟩]
    have s := VG_sum i ν hi 0 (3 * i - 1) (by omega) le_rfl
    obtain ⟨v0, -, -, v3⟩ := VF_vals i ν hi
    rw [e]
    simp only [Vmu_T]
    cases μ <;> cases ν <;> simp [topW] at s v0 v3 ⊢ <;> omega
  · intro h; subst h; rw [Vmu_T]; simp [topW]
  · intro h; subst h; rw [Vmu_G i μ true (by omega)]; simp [VW]; omega

open Classical in
theorem Vdeg_eq (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (x : ℕ) :
    ((vegaKeep i μ ν).map fun y => if BA (vega00B i) x y then Vmu i μ ν y else 0).sum =
      Vdeg i μ ν x := by
  have h1 : 1 ≤ i := by omega
  have fT : ∀ k, (if BA (vega00B i) x (3 * i - 1 + k) then Vmu i μ ν (3 * i - 1 + k) else 0) =
      if VA i x (3 * i - 1 + k) then topW i μ ν k else 0 := fun k => by
    rw [Vmu_T]; exact if_congr (BA_vega h1 _ _) rfl rfl
  rw [keep_sum]
  · unfold Vdeg
    simp only [fT]
    congr 2
    exact List.map_congr_left fun y hy => by
      rw [Vmu_G i μ ν (List.mem_range.mp hy)]; exact if_congr (BA_vega h1 _ _) rfl rfl
  · intro h; subst h; rw [Vmu_T]; simp [topW]
  · intro h; subst h; rw [Vmu_G i μ true (by omega)]; simp [VW]; omega

theorem Vmu_pos (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) (x : ℕ) (hx : VVal i μ ν x) :
    0 < Vmu i μ ν x := by
  obtain ⟨h1, h2, h3⟩ := hx
  by_cases hx' : x < 3 * i - 1
  · rw [Vmu_G i μ ν hx']
    cases ν <;> simp [VW] at h3 ⊢ <;> split_ifs <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, x = 3 * i - 1 + k := ⟨x - (3 * i - 1), by omega⟩
    rw [Vmu_T]
    have hk : k < 8 := by omega
    cases μ <;> cases ν <;> interval_cases k <;> simp [topW] at h2 ⊢ <;> omega

/-- **`t*(Υ_i^{μν}) > 1/3` for every `i ≥ 2`**: the regular weighting has `3 d = D + 1`. -/
theorem vega_isAbove (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) : IsAbove (vega i μ ν) := by
  refine ⟨fun j => Vmu i μ ν (lst (vegaKeep i μ ν) j),
    fun v => Vmu_pos i μ ν hi _ ((mem_vegaKeep i μ ν _).mp (lnm_mem _ v)), fun v => ?_⟩
  have hv := (mem_vegaKeep i μ ν _).mp (lnm_mem _ v)
  rw [LG_sum (vegaKeep i μ ν) (Vmu i μ ν), Vmu_total i μ ν hi]
  have hd : wdeg (vega i μ ν) (fun j => Vmu i μ ν (lst (vegaKeep i μ ν) j)) v =
      9 * i - 6 - μ.toNat - ν.toNat := by
    rw [vega_eq, LG_wdeg _ (vegaKeep_nodup i μ ν) (Vmu i μ ν) v, Vdeg_eq i μ ν hi]
    rcases VVal_cases hv with hx | ⟨k, hk, hx⟩
    · exact Vdeg_G i μ ν hi _ hx hv.2.2
    · rw [hx]
      exact Vdeg_T i μ ν hi k hk (fun h => hv.2.1 ⟨h.1, by rw [hx, h.2]⟩)
  rw [hd]
  cases μ <;> cases ν <;> simp <;> omega

end ZoomN3
