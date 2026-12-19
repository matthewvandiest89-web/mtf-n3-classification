/-
Paper §5.3: Propositions 7.6 and 7.8 and Theorem 7.9 (= Theorem C (1)); in the paper these are
Propositions 5.12, 5.14 and Theorem 5.15.

Organisation (canonical numbering of `S7s.iso_canon`: group `g` has class `c0 + c3 g`):
* `N = 3`: only the middle class can be fat (`three_groups`) and `H` has the strict frame of
  `F_r(120)` (`three_strict`);
* some staircase of size `≥ 2`: Lemma 7.5 and the weight inequalities of Lemma 7.3 leave the words
  `1231`, `12312` (fat class 3) and `1231` (fat class 2) with one fat class: `F_r(0120)`,
  `F_r(01201)`, `F_r(1201) ≅ F_r(0120)`; two fat classes are impossible (`two_fat`);
* all staircases of size `≤ 1`: computation C2/C3 (`c2_main`).
-/
import ZoomN3.Sec7h
import ZoomN3.CertsC2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ZoomN3

open Classical Finset

variable {V : Type} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

/-! ### The classes (S), (F) are invariant under isomorphism -/

theorem ClsS.of_iso {W W' : Type} {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G')
    (h : ClsS G') : ClsS G := by
  unfold ClsS at *
  rcases h with h | h | h | h | h | h <;> obtain ⟨e'⟩ := h
  · exact Or.inl ⟨e.trans e'⟩
  · exact Or.inr (Or.inl ⟨e.trans e'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.trans e'⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans e'⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans e'⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans e'⟩))))

theorem ClsF.of_iso {W W' : Type} {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G')
    (h : ClsF G') : ClsF G := by
  obtain ⟨r, hr, h | h⟩ := h <;> obtain ⟨e'⟩ := h
  · exact ⟨r, hr, Or.inl ⟨e.trans e'⟩⟩
  · exact ⟨r, hr, Or.inr ⟨e.trans e'⟩⟩

theorem sel3_res (x y z : ℕ) (c0 : Fin 3) (r : Fin 3 → ℕ) (hx : x = r c0) (hy : y = r (c0 + 1))
    (hz : z = r (c0 + 1 + 1)) (g : ℕ) : sel3 (x, y, z) (g % 3 + 1) = r (c0 + c3 g) := by
  rw [← c3_mod g]
  have : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> simp [sel3, c3_zero, c3_one, c3_two, hx, hy, hz]

theorem canonW4 (L : ℕ → List ℕ) : canonW 4 L = [(1, L 0), (2, L 1), (3, L 2), (1, L 3)] := by
  simp [canonW, List.range_succ]

theorem canonW5 (L : ℕ → List ℕ) :
    canonW 5 L = [(1, L 0), (2, L 1), (3, L 2), (1, L 3), (2, L 4)] := by
  simp [canonW, List.range_succ]

namespace S7s

variable {f grp : V → ℕ} {N : ℕ} {c0 : Fin 3} {r : Fin 3 → ℕ} {iv ix lab : Fin 3 → V → ℕ}
  (T : S7s H a u f grp N c0 r iv ix lab)
include T

/-- `(m + 1) b ≤ p_k` if every port of class `k` weighs at least `b` and `m ≤ r_k` -/
theorem wP_ge {w : V → ℚ} (hw : PosPoint H w) {k : Fin 3} {m : ℕ} (hm : m ≤ r k) {b : ℚ}
    (hb : ∀ z, PCl H a u k z → b ≤ w z) : (m + 1 : ℚ) * b ≤ wP H a u w k := by
  choose zf hzf using fun l : Fin (m + 1) => (T.st k).lab_surj l.val (by omega)
  have hinj : Function.Injective zf := fun l l' e => Fin.ext (by
    rw [← (hzf l).2, ← (hzf l').2, e])
  have h1 := sum_le_wP (H := H) (a := a) (u := u) (w := w) (fun v => (hw.1 v).le) (k := k)
    (univ.image zf) (by intro y hy; obtain ⟨l, -, rfl⟩ := mem_image.mp hy; exact (hzf l).1)
  have h2 := Finset.card_nsmul_le_sum (univ.image zf) w b (by
    intro y hy; obtain ⟨l, -, rfl⟩ := mem_image.mp hy; exact hb _ (hzf l).1)
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

/-- **Proposition 7.6, case `c₁ ≺ F ≺ F' ≺ c₂`** with a staircase of size `≥ 2`: impossible. -/
theorem two_fat (hN : N = 4) (hr0 : r c0 = 0) (h1 : 1 ≤ r (c0 + 1)) (h2 : 1 ≤ r (c0 + 1 + 1))
    (h22 : 2 ≤ r (c0 + 1) ∨ 2 ≤ r (c0 + 1 + 1)) : False := by
  obtain ⟨htw, ⟨htf, hc⟩, w, hw⟩ := T.S.hn
  set k := c0 + 1 with hk
  set k2 := c0 + 1 + 1 with hk2
  have n01 : c0 ≠ k := (fin3_s1 c0).symm
  have n02 : c0 ≠ k2 := (fin3_ss c0).symm
  obtain ⟨c1, hc1, g1⟩ := T.port_at (g := 0) (by omega)
  obtain ⟨c2, hc2, g2⟩ := T.port_at (g := 3) (by omega)
  have e3 : c0 + c3 3 = c0 := by rw [show c3 3 = c3 0 from c3_add3 0, c3_zero]
  rw [c3_zero] at hc1
  rw [e3] at hc2
  have gk : ∀ z, PCl H a u k z → grp z = 1 := by
    intro z hz
    have m := T.grp_mod (g := 1) (by rw [c3_one]; exact hz)
    have l := T.S.grp_lt_N hz
    omega
  have gk2 : ∀ z, PCl H a u k2 z → grp z = 2 := by
    intro z hz
    have m := T.grp_mod (g := 2) (by rw [c3_two]; exact hz)
    have l := T.S.grp_lt_N hz
    omega
  have g0 : ∀ z, PCl H a u c0 z → z = c1 ∨ z = c2 := by
    intro z hz
    have m := T.grp_mod (g := 0) (by rw [c3_zero]; exact hz)
    have l := T.S.grp_lt_N hz
    by_cases h : grp z = 0
    · exact Or.inl (T.port_unique0 hr0 hz hc1 (by omega))
    · exact Or.inr (T.port_unique0 hr0 hz hc2 (by omega))
  have pos := fun v => (hw.1 v).le
  -- (I0): `p_{k2} ≤ p_{c0}` (through `c1`) and `p_k ≤ p_{c0}` (through `c2`)
  have i1 := T.W0 hw hc1 n02.symm (fun y hy e => by
    have := (T.S.adjP' hy hc1).mp e.symm; rw [gk2 y hy] at this; omega)
  have i2 := T.W0 hw hc2 n01.symm (fun y hy e => by
    have := (T.S.adjP hc2 hy).mp e; rw [gk y hy] at this; omega)
  -- (I1): `w(c2) ≤ w(z)` for `z ∈ P_k`, `w(c1) ≤ w(z)` for `z ∈ P_{k2}`
  have j1 : ∀ z, PCl H a u k z → w c2 ≤ w z := fun z hz =>
    T.W1c hw hz (T.uniq_of_single (fun z z' hz hz' => by rw [gk z hz, gk z' hz']) hz) n01 hc2
      (fun e => by have := (T.S.adjP hc2 hz).mp e.symm; rw [gk z hz] at this; omega)
  have j2 : ∀ z, PCl H a u k2 z → w c1 ≤ w z := fun z hz =>
    T.W1c hw hz (T.uniq_of_single (fun z z' hz hz' => by rw [gk2 z hz, gk2 z' hz']) hz) n02 hc1
      (fun e => by have := (T.S.adjP' hz hc1).mp e; rw [gk2 z hz] at this; omega)
  have hne : c1 ≠ c2 := fun e => by rw [e] at g1; omega
  have s0 := wP_le_sum (H := H) (a := a) (u := u) (w := w) pos (k := c0) {c1, c2} (by
    intro y hy; rcases g0 y hy with rfl | rfl <;> simp)
  rw [sum_pair hne] at s0
  have p1 := hw.1 c1
  have p2 := hw.1 c2
  rcases h22 with h | h
  · have a1 := T.wP_ge hw (k := k) (m := 2) h j1
    have a2 := T.wP_ge hw (k := k2) (m := 1) h2 j2
    push_cast at a1 a2
    linarith
  · have a1 := T.wP_ge hw (k := k) (m := 1) h1 j1
    have a2 := T.wP_ge hw (k := k2) (m := 2) h j2
    push_cast at a1 a2
    linarith

theorem LL_full' {g : ℕ} (hg : g < N)
    (h1 : ∀ z z', PCl H a u (c0 + c3 g) z → PCl H a u (c0 + c3 g) z' → grp z = grp z') :
    T.LL g = List.range (r (c0 + c3 g) + 1) := by
  obtain ⟨z0, hz0, e0⟩ := T.port_at hg
  exact T.LL_full fun z hz => (h1 z z0 hz hz0).trans e0

theorem LL_opts {g : ℕ} (hg : g < N) (hr : r (c0 + c3 g) ≤ 1) :
    T.LL g ∈ (if r (c0 + c3 g) = 0 then [[0]] else [[0], [1], [0, 1]] : List (List ℕ)) := by
  by_cases h0 : r (c0 + c3 g) = 0
  · rw [if_pos h0, T.LL_zero hg h0]; simp
  · rw [if_neg h0, T.LL_one (by omega)]
    obtain ⟨z, hz, e⟩ := T.port_at hg
    have hl := (T.st _).lab_le z hz
    have hp : T.pres g (lab (c0 + c3 g) z) := ⟨z, hz, e, rfl⟩
    have : T.pres g 0 ∨ T.pres g 1 := by
      rcases Nat.lt_or_ge (lab (c0 + c3 g) z) 1 with h | h
      · left; rwa [show lab (c0 + c3 g) z = 0 by omega] at hp
      · right; rwa [show lab (c0 + c3 g) z = 1 by omega] at hp
    by_cases a0 : T.pres g 0 <;> by_cases a1 : T.pres g 1 <;> simp [a0, a1] at this ⊢

/-- **Propositions 7.6 and 7.8**: with a staircase at every position and at least one fat
position, `H` is a strict tower or one of `L1`–`L6`, `F_r(0120)`, `F_r(01201)` (`r ≥ 1`). -/
theorem classify (hfat : ∃ k, 1 ≤ r k) : ClsT H ∨ ClsS H ∨ ClsF H := by
  have N3 := T.three_le
  by_cases hN3 : N = 3
  · exact Or.inl (T.three_strict hN3)
  obtain ⟨e⟩ := T.iso_canon
  have hnG := NormalForm.of_iso e T.S.hn
  set R : ℕ → ℕ := fun ρ => r (c0 + c3 ρ) with hR
  have R0 : R 0 = r c0 := by simp [hR, c3_zero]
  have R1 : R 1 = r (c0 + 1) := by simp [hR, c3_one]
  have R2 : R 2 = r (c0 + 1 + 1) := by simp [hR, c3_two]
  obtain ⟨kf, hkf⟩ := hfat
  have hres : ∀ k : Fin 3, ∃ ρ, ρ < 3 ∧ R ρ = r k := fun k =>
    ⟨(k - c0).val, (k - c0).isLt, by simp only [hR]; rw [← fin3_res c0 k]⟩
  by_cases hbig : ∃ ρ, ρ < 3 ∧ 2 ≤ R ρ
  · -- a staircase of size ≥ 2
    obtain ⟨ρ, hρ, hR2⟩ := hbig
    have s1 := T.single hρ (show 1 ≤ R ρ by omega) (Or.inl hR2)
    have b1 := T.le_three hρ s1
    by_cases hoth : ∃ ρ', ρ' < 3 ∧ ρ' ≠ ρ ∧ 1 ≤ R ρ'
    · obtain ⟨ρ', hρ', hne, hR'⟩ := hoth
      have s2 := T.single hρ' hR' (Or.inr ⟨ρ, hρ, hne.symm, show 1 ≤ R ρ by omega⟩)
      have b2 := T.le_three hρ' s2
      have hN4 : N = 4 := by omega
      have h0 : R 0 = 0 := by
        by_contra h0
        have := T.le_three (ρ := 0) (by omega) (T.single (by omega) (show 1 ≤ R 0 by omega)
          (Or.inr ⟨ρ, hρ, by omega, show 1 ≤ R ρ by omega⟩))
        omega
      exfalso
      have : (ρ = 1 ∧ ρ' = 2) ∨ (ρ = 2 ∧ ρ' = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact T.two_fat hN4 (R0 ▸ h0) (R1 ▸ (by omega)) (R2 ▸ hR') (Or.inl (R1 ▸ hR2))
      · exact T.two_fat hN4 (R0 ▸ h0) (R1 ▸ hR') (R2 ▸ (by omega)) (Or.inr (R2 ▸ hR2))
    · push Not at hoth
      have z0 : ∀ ρ', ρ' < 3 → ρ' ≠ ρ → R ρ' = 0 := fun ρ' h h' => by
        have := hoth ρ' h h'; omega
      right
      have hLz : ∀ g, g < N → g % 3 ≠ ρ → T.LL g = [0] := fun g hg hgr =>
        T.LL_zero hg (by rw [← c3_mod g]; exact z0 _ (Nat.mod_lt _ (by omega)) hgr)
      have hLf : T.LL ρ = List.range (R ρ + 1) := T.LL_full' (by omega) s1
      have hpos : 1 ≤ R ρ := by omega
      have : (ρ = 1 ∧ N = 4) ∨ (ρ = 2 ∧ N = 4) ∨ (ρ = 2 ∧ N = 5) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- word 1201 (fat class 2): `F_r(1201) ≅ F_r(0120)`
        rw [canonW4, hLz 0 (by omega) (by omega), hLz 2 (by omega) (by omega),
          hLz 3 (by omega) (by omega), hLf, ← R0, ← R1, ← R2, z0 0 (by omega) (by omega),
          z0 2 (by omega) (by omega)] at e
        obtain ⟨e'⟩ := F1201_iso (R 1)
        exact Or.inr ⟨R 1, hpos, Or.inl ⟨e.trans e'⟩⟩
      · -- word 1231 (fat class 3): `F_r(0120)`
        rw [canonW4, hLz 0 (by omega) (by omega), hLz 1 (by omega) (by omega),
          hLz 3 (by omega) (by omega), hLf, ← R0, ← R1, ← R2, z0 0 (by omega) (by omega),
          z0 1 (by omega) (by omega)] at e
        exact Or.inr ⟨R 2, hpos, Or.inl ⟨e⟩⟩
      · -- word 12312: `F_r(01201)`
        rw [canonW5, hLz 0 (by omega) (by omega), hLz 1 (by omega) (by omega),
          hLz 3 (by omega) (by omega), hLz 4 (by omega) (by omega), hLf, ← R0, ← R1, ← R2,
          z0 0 (by omega) (by omega), z0 1 (by omega) (by omega)] at e
        exact Or.inr ⟨R 2, hpos, Or.inr ⟨e⟩⟩
  · -- all staircases of size ≤ 1: computation C2/C3
    push Not at hbig
    right
    have hle : ∀ ρ, ρ < 3 → R ρ ≤ 1 := fun ρ h => by have := hbig ρ h; omega
    have h6 : ∀ ρ, ρ < 3 → 1 ≤ R ρ → N ≤ ρ + 6 := fun ρ h h' => T.le_six h h'
    have h3' : ∀ ρ ρ', ρ < 3 → ρ' < 3 → ρ' ≠ ρ → 1 ≤ R ρ → 1 ≤ R ρ' → N ≤ ρ + 3 :=
      fun ρ ρ' h h' hne hr hr' => T.le_three h (T.single h hr (Or.inr ⟨ρ', h', hne, hr'⟩))
    obtain ⟨ρf, hρf, eρf⟩ := hres kf
    have hN8 : N ≤ 8 := by have := h6 ρf hρf (by omega); omega
    have hw : canonW N T.LL ∈ allW (r c0, r (c0 + 1), r (c0 + 1 + 1)) N := by
      apply canonW_mem_allW
      intro g hg
      have := T.LL_opts hg (by rw [← c3_mod g]; exact hle _ (Nat.mod_lt _ (by omega)))
      unfold optsFor
      rwa [sel3_res _ _ _ c0 r rfl rfl rfl g]
    have b0 := hle 0 (by omega)
    have b1 := hle 1 (by omega)
    have b2 := hle 2 (by omega)
    have hrr : (r c0, r (c0 + 1), r (c0 + 1 + 1)) ∈ c2sizes := by
      rw [← R0, ← R1, ← R2]
      have : R 0 ≠ 0 ∨ R 1 ≠ 0 ∨ R 2 ≠ 0 := by
        by_contra hc
        push Not at hc
        have : ρf = 0 ∨ ρf = 1 ∨ ρf = 2 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      have e0 : R 0 = 0 ∨ R 0 = 1 := by omega
      have e1 : R 1 = 0 ∨ R 1 = 1 := by omega
      have e2 : R 2 = 0 ∨ R 2 = 1 := by omega
      rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
        simp [e0, e1, e2, c2sizes] at this ⊢
    have hp : pairOK (r c0, r (c0 + 1), r (c0 + 1 + 1)) N = true := by
      rw [← R0, ← R1, ← R2]
      have q0 := h6 0 (by omega)
      have q1 := h6 1 (by omega)
      have q2 := h6 2 (by omega)
      have t01 := h3' 0 1 (by omega) (by omega) (by omega)
      have t02 := h3' 0 2 (by omega) (by omega) (by omega)
      have t10 := h3' 1 0 (by omega) (by omega) (by omega)
      have t12 := h3' 1 2 (by omega) (by omega) (by omega)
      have t20 := h3' 2 0 (by omega) (by omega) (by omega)
      have t21 := h3' 2 1 (by omega) (by omega) (by omega)
      have e0 : R 0 = 0 ∨ R 0 = 1 := by omega
      have e1 : R 1 = 0 ∨ R 1 = 1 := by omega
      have e2 : R 2 = 0 ∨ R 2 = 1 := by omega
      simp only [pairOK, nFat, sel3, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        beq_iff_eq, Nat.ble_eq]
      intro ρ hρ
      have : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 := by omega
      rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
        rcases this with rfl | rfl | rfl <;> simp only [e0, e1, e2] <;> norm_num <;> omega
    rcases c2_main hrr (by omega) hN8 hp hw hnG with h | h
    · exact Or.inl (h.of_iso e)
    · exact Or.inr (h.of_iso e)

end S7s

end ZoomN3
