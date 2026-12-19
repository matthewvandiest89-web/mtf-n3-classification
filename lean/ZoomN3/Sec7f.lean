/-
Paper §5.3: the full setting `S7s` (port order, groups, a staircase at every position), the
canonical word, weight inequalities from Lemma 7.3, and the cases "three groups" and
"four groups, two fat classes" of Propositions 7.6 / 7.8.
-/
import ZoomN3.Sec7e

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ZoomN3

open Classical Finset

variable {V : Type} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

/-- a frame all of whose non-frame vertices are ports is strict -/
theorem HexFr.strict_of (hQ : HexFr H a u)
    (h : ∀ y, (∃ i, y = a i) ∨ (∃ i, y = u i) ∨ ∃ i, PCl H a u i y) : StrictFr H a u := by
  intro i y
  rcases h y with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, hj⟩
  · exact ⟨fun hA => by rw [hA.idx (hQ.a_mem j)], fun hU => ((hQ.a_mem j).not_UCl hU).elim⟩
  · exact ⟨fun hA => (hA.not_UCl (hQ.u_mem j)).elim, fun hU => by rw [UCl.idx hU (hQ.u_mem j)]⟩
  · exact ⟨fun hA => (hA.not_PCl hj).elim, fun hU => (hU.not_PCl hj).elim⟩

/-- The full setting of §7: `S7` and a staircase at every position (`r k = 0`: not fat). -/
structure S7s (H : SimpleGraph V) (a u : Fin 3 → V) (f grp : V → ℕ) (N : ℕ) (c0 : Fin 3)
    (r : Fin 3 → ℕ) (iv ix lab : Fin 3 → V → ℕ) : Prop where
  S : S7 H a u f grp N c0
  st : ∀ k, Staircase H a u k (r k) (iv k) (ix k) (lab k)

/-! ### Weights -/

section Weights
variable {w : V → ℚ}

/-- `p_k = w(P_k)` -/
noncomputable def wP (H : SimpleGraph V) (a u : Fin 3 → V) (w : V → ℚ) (k : Fin 3) : ℚ :=
  ∑ y, if PCl H a u k y then w y else 0

theorem sum_le_wP (hw : ∀ v, 0 ≤ w v) {k : Fin 3} (s : Finset V) (h : ∀ y ∈ s, PCl H a u k y) :
    ∑ y ∈ s, w y ≤ wP H a u w k := by
  unfold wP
  calc ∑ y ∈ s, w y = ∑ y ∈ s, (if PCl H a u k y then w y else 0) :=
        Finset.sum_congr rfl fun y hy => by rw [if_pos (h y hy)]
    _ ≤ ∑ y, (if PCl H a u k y then w y else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun y _ _ => by split_ifs <;> first | exact hw y | exact le_rfl)

theorem wP_le_sum (hw : ∀ v, 0 ≤ w v) {k : Fin 3} (s : Finset V) (h : ∀ y, PCl H a u k y → y ∈ s) :
    wP H a u w k ≤ ∑ y ∈ s, w y := by
  unfold wP
  calc ∑ y, (if PCl H a u k y then w y else 0)
      = ∑ y ∈ s, (if PCl H a u k y then w y else 0) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro y _ hy
        rw [if_neg (fun hp => hy (h y hp))]
    _ ≤ ∑ y ∈ s, w y := Finset.sum_le_sum fun y _ => by
        split_ifs <;> first | exact le_rfl | exact hw y

end Weights

namespace S7s

variable {f grp : V → ℕ} {N : ℕ} {c0 : Fin 3} {r : Fin 3 → ℕ} {iv ix lab : Fin 3 → V → ℕ}
  (T : S7s H a u f grp N c0 r iv ix lab)
include T

theorem inP {w : V → ℚ} (hw : PosPoint H w) : InP H w :=
  ⟨⟨fun v => (hw.1 v).le, hw.2.1⟩, hw.2.2⟩

/-- (I0)-type inequality: if the port `z ∈ P_k` has no neighbour in `P_j`, then `p_j ≤ p_k`. -/
theorem W0 {w : V → ℚ} (hw : PosPoint H w) {k j : Fin 3} {z : V} (hz : PCl H a u k z)
    (hjk : j ≠ k) (hna : ∀ y, PCl H a u j y → ¬ H.Adj z y) : wP H a u w j ≤ wP H a u w k := by
  have h := T.S.hQ.lemma_7_3 T.S.hn.2.1.2 (T.st k) (T.inP hw) hz
  have h1 : wP H a u w j ≤ ∑ y, (if MSet H a u k z y then w y else 0) := by
    unfold wP
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : PCl H a u j y
    · rw [if_pos hy, if_pos ⟨j, hjk, hy, hna y hy⟩]
    · rw [if_neg hy]; split_ifs <;> first | exact (hw.1 y).le | exact le_rfl
  have h2 : ∑ y, (if BSet H a u k (lab k) (lab k z) y then w y else 0) ≤ wP H a u w k := by
    unfold wP
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : BSet H a u k (lab k) (lab k z) y
    · rw [if_pos hy, if_pos hy.1]
    · rw [if_neg hy]; split_ifs <;> first | exact (hw.1 y).le | exact le_rfl
  linarith

/-- the block of `z` is `{z}` -/
theorem block_single {w : V → ℚ} {k : Fin 3} {z : V} (hz : PCl H a u k z)
    (huniq : ∀ z', PCl H a u k z' → lab k z' = lab k z → z' = z) :
    ∑ y, (if BSet H a u k (lab k) (lab k z) y then w y else 0) = w z := by
  rw [Finset.sum_eq_single z]
  · rw [if_pos ⟨hz, rfl⟩]
  · intro y _ hy
    rw [if_neg (fun hb => hy (huniq y hb.1 hb.2))]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- (I1) for a port that is alone in its block: `p_j ≤ w(z)` if `z` has no neighbour in `P_j`. -/
theorem W1 {w : V → ℚ} (hw : PosPoint H w) {k j : Fin 3} {z : V} (hz : PCl H a u k z)
    (huniq : ∀ z', PCl H a u k z' → lab k z' = lab k z → z' = z)
    (hjk : j ≠ k) (hna : ∀ y, PCl H a u j y → ¬ H.Adj z y) : wP H a u w j ≤ w z := by
  have h := T.S.hQ.lemma_7_3 T.S.hn.2.1.2 (T.st k) (T.inP hw) hz
  rw [T.block_single hz huniq] at h
  have h1 : wP H a u w j ≤ ∑ y, (if MSet H a u k z y then w y else 0) := by
    unfold wP
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : PCl H a u j y
    · rw [if_pos hy, if_pos ⟨j, hjk, hy, hna y hy⟩]
    · rw [if_neg hy]; split_ifs <;> first | exact (hw.1 y).le | exact le_rfl
  linarith

/-- (I1) for a port alone in its block and one non-neighbour `c` in another class. -/
theorem W1c {w : V → ℚ} (hw : PosPoint H w) {k j : Fin 3} {z c : V} (hz : PCl H a u k z)
    (huniq : ∀ z', PCl H a u k z' → lab k z' = lab k z → z' = z)
    (hjk : j ≠ k) (hc : PCl H a u j c) (hna : ¬ H.Adj z c) : w c ≤ w z := by
  have h := T.S.hQ.lemma_7_3 T.S.hn.2.1.2 (T.st k) (T.inP hw) hz
  rw [T.block_single hz huniq] at h
  have h1 : w c ≤ ∑ y, (if MSet H a u k z y then w y else 0) := by
    have := Finset.single_le_sum (f := fun y => if MSet H a u k z y then w y else 0)
      (fun y _ => by split_ifs <;> first | exact (hw.1 y).le | exact le_rfl) (Finset.mem_univ c)
    simpa [if_pos (show MSet H a u k z c from ⟨j, hjk, hc, hna⟩)] using this
  linarith

/-! ### Groups and classes -/

theorem grp_mod {g : ℕ} {z : V} (hz : PCl H a u (c0 + c3 g) z) : grp z % 3 = g % 3 := by
  have e := T.S.g_cls _ z hz
  have e3 : c3 g = c3 (grp z) := add_left_cancel e
  have := congrArg Fin.val e3
  simp only [c3] at this
  omega

theorem lab_zero {k : Fin 3} {z : V} (hz : PCl H a u k z) (hr : r k = 0) : lab k z = 0 := by
  have := (T.st k).lab_le z hz
  omega

/-- label `l` occurs in group `g` -/
def pres (T : S7s H a u f grp N c0 r iv ix lab) (g l : ℕ) : Prop :=
  ∃ z, PCl H a u (c0 + c3 g) z ∧ grp z = g ∧ lab (c0 + c3 g) z = l

/-- the label list of group `g` -/
noncomputable def LL (T : S7s H a u f grp N c0 r iv ix lab) (g : ℕ) : List ℕ :=
  (List.range (r (c0 + c3 g) + 1)).filter fun l => T.pres g l

end S7s

/-- the word with `N` groups, group `g` of class number `g % 3 + 1` and label list `L g` -/
def canonW (N : ℕ) (L : ℕ → List ℕ) : List (ℕ × List ℕ) :=
  (List.range N).map fun g => (g % 3 + 1, L g)

namespace S7s

variable {f grp : V → ℕ} {N : ℕ} {c0 : Fin 3} {r : Fin 3 → ℕ} {iv ix lab : Fin 3 → V → ℕ}
  (T : S7s H a u f grp N c0 r iv ix lab)
include T

/-- `H` is the fat word graph of its canonical word. -/
theorem iso_canon : Nonempty (H ≃g fatWord (r c0, r (c0 + 1), r (c0 + 1 + 1)) (canonW N T.LL)) := by
  apply T.S.iso_fatWord T.st
  · simp [canonW]
  · intro g hg
    have hgN : g < N := by simpa [canonW] using hg
    have e : (canonW N T.LL)[g] = (g % 3 + 1, T.LL g) := by simp [canonW]
    rw [e]
    refine ⟨rfl, List.Nodup.filter _ List.nodup_range, fun l => ?_⟩
    simp only [LL, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨-, z, hz, e1, e2⟩
      exact ⟨_, z, hz, e1, e2⟩
    · rintro ⟨k, z, hz, e1, e2⟩
      have hk := T.S.g_cls k z hz
      rw [e1] at hk
      subst hk
      have := (T.st _).lab_le z hz
      exact ⟨by omega, z, hz, e1, e2⟩

theorem LL_zero {g : ℕ} (hg : g < N) (hr : r (c0 + c3 g) = 0) : T.LL g = [0] := by
  obtain ⟨k, z, hz, e⟩ := (T.S.g_N g).mp hg
  have hk := T.S.g_cls k z hz
  rw [e] at hk
  subst hk
  have hp : T.pres g 0 := ⟨z, hz, e, T.lab_zero hz hr⟩
  simp [LL, hr, hp]

theorem LL_full {g : ℕ} (h1 : ∀ z, PCl H a u (c0 + c3 g) z → grp z = g) :
    T.LL g = List.range (r (c0 + c3 g) + 1) := by
  unfold LL
  rw [List.filter_eq_self]
  intro l hl
  rw [List.mem_range] at hl
  obtain ⟨z, hz, e⟩ := (T.st (c0 + c3 g)).lab_surj l (by omega)
  have hp : T.pres g l := ⟨z, hz, h1 z hz, e⟩
  simp [hp]

theorem LL_one {g : ℕ} (hr : r (c0 + c3 g) = 1) :
    T.LL g = (if T.pres g 0 then [0] else []) ++ (if T.pres g 1 then [1] else []) := by
  by_cases h0 : T.pres g 0 <;> by_cases h1 : T.pres g 1 <;>
    simp [LL, hr, h0, h1, List.range_succ, List.filter]

/-- in a class with a single group, ports are determined by their labels -/
theorem uniq_of_single {k : Fin 3} (h1 : ∀ z z', PCl H a u k z → PCl H a u k z' → grp z = grp z')
    {z : V} (hz : PCl H a u k z) :
    ∀ z', PCl H a u k z' → lab k z' = lab k z → z' = z :=
  fun z' hz' e => T.S.port_unique (T.st k) hz' hz (h1 z' z hz' hz) e

/-- Weight argument for "c ≺ F ≺ F'", "F ≺ F' ≺ c", "F' ≺ c ≺ F", "123", "312": a fat class with a
single group none of whose ports has a neighbour in the class `ko`, while the ports of `ko` have
no neighbour in it either. -/
theorem no_far_fat {kf ko : Fin 3} (hne : kf ≠ ko) (hr : 1 ≤ r kf)
    (h1 : ∀ z z', PCl H a u kf z → PCl H a u kf z' → grp z = grp z')
    (hna : ∀ z y, PCl H a u kf z → PCl H a u ko y → ¬ H.Adj z y) : False := by
  obtain ⟨htw, ⟨htf, hc⟩, w, hw⟩ := T.S.hn
  obtain ⟨z0, hz0, e0⟩ := (T.st kf).lab_surj 0 (by omega)
  obtain ⟨z1, hz1, e1⟩ := (T.st kf).lab_surj 1 hr
  obtain ⟨y, hy⟩ := T.S.hQ.P_nonempty hc ko
  have hne01 : z0 ≠ z1 := by rintro rfl; omega
  have a0 := T.W1 hw hz0 (T.uniq_of_single h1 hz0) hne.symm (fun y hy => hna z0 y hz0 hy)
  have a1 := T.W1 hw hz1 (T.uniq_of_single h1 hz1) hne.symm (fun y hy => hna z1 y hz1 hy)
  have b := T.W0 hw hy hne (fun z hz e => hna z y hz hy e.symm)
  have c := sum_le_wP (w := w) (fun v => (hw.1 v).le) {z0, z1} (k := kf) (by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz0
    · exact hz1)
  rw [Finset.sum_pair hne01] at c
  have d := sum_le_wP (w := w) (fun v => (hw.1 v).le) {y} (k := ko) (by
    intro t ht; rw [mem_singleton] at ht; rw [ht]; exact hy)
  rw [Finset.sum_singleton] at d
  have := hw.1 y
  linarith

/-- ports of the first group -/
theorem grp_of_small {g : ℕ} {z : V} (hz : PCl H a u (c0 + c3 g) z) (hg : g < 3)
    (hN : N ≤ g + 3) : grp z = g := by
  have h1 := T.grp_mod hz
  have h2 := T.S.grp_lt_N hz
  omega

/-- **Three groups**: neither the first nor the last class is fat. -/
theorem three_groups (hN : N = 3) : r c0 = 0 ∧ r (c0 + 1 + 1) = 0 := by
  have e0 : c0 + c3 0 = c0 := c3_zero c0
  have e2 : c0 + c3 2 = c0 + 1 + 1 := by rw [c3_succ, c3_succ, c3_zero]
  have g0 : ∀ z, PCl H a u c0 z → grp z = 0 := fun z hz =>
    T.grp_of_small (g := 0) (by rw [e0]; exact hz) (by omega) (by omega)
  have g2 : ∀ z, PCl H a u (c0 + 1 + 1) z → grp z = 2 := fun z hz =>
    T.grp_of_small (g := 2) (by rw [e2]; exact hz) (by omega) (by omega)
  have hna : ∀ z y, PCl H a u c0 z → PCl H a u (c0 + 1 + 1) y → ¬ H.Adj z y := by
    intro z y hz hy e
    have := (T.S.adjP' hy hz).mp e.symm
    rw [g0 z hz, g2 y hy] at this
    omega
  constructor
  · by_contra h
    exact T.no_far_fat (fin3_ss c0).symm (by omega)
      (fun z z' hz hz' => by rw [g0 z hz, g0 z' hz']) hna
  · by_contra h
    exact T.no_far_fat (fin3_ss c0) (by omega)
      (fun z z' hz hz' => by rw [g2 z hz, g2 z' hz']) (fun z y hz hy e => hna y z hy hz e.symm)

end S7s

end ZoomN3
