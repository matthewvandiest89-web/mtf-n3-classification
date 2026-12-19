/-
Paper §5.3, last part: strict frames give strict towers; the word `231` (`F_r(120)`) has a strict
frame; basic facts on the canonical numbering of groups.
-/
import ZoomN3.Sec7f
import ZoomN3.StrictFrame
import ZoomN3.TheoremA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ZoomN3

open Classical Finset

variable {V : Type} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

theorem hex_det : ∀ i j : Fin 6, (∀ t, hexAdj i t ↔ hexAdj j t) → i = j := by decide

theorem hex_inj_of_adj {h : Fin 6 → V} (hadj : ∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j) :
    Function.Injective h := by
  intro i j e
  exact hex_det i j fun t => by rw [← hadj, ← hadj, e]

/-- A strict hexagon frame in the sense of §5 (`HexFr` + `StrictFr`) is a strict hexagon frame
in the sense of §1 (`IsStrictHexFrame`), for the walk `a_1 u_3 a_2 u_1 a_3 u_2`. -/
theorem HexFr.isStrictHexFrame (hQ : HexFr H a u) (hs : StrictFr H a u) :
    IsStrictHexFrame H ![a 0, u 2, a 1, u 0, a 2, u 1] := by
  have ua : ∀ k l, H.Adj (u k) (a l) ↔ l ≠ k := fun k l => by rw [H.adj_comm, hQ.au]
  have hadj : ∀ i j, H.Adj (![a 0, u 2, a 1, u 0, a 2, u 1] i) (![a 0, u 2, a 1, u 0, a 2, u 1] j) ↔
      hexAdj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hQ.au, ua, hQ.aa, hQ.uu] <;> decide
  refine ⟨hex_inj_of_adj hadj, hadj, ?_⟩
  intro v hv
  rcases hQ.cls v with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · have e := (hs k v).1 hk
    fin_cases k
    · exact absurd e (hv 0)
    · exact absurd e (hv 2)
    · exact absurd e (hv 4)
  · have e := (hs k v).2 hk
    fin_cases k
    · exact absurd e (hv 3)
    · exact absurd e (hv 5)
    · exact absurd e (hv 1)
  · have ha := fun l => (hk l).1
    have hu := fun l => (hk l).2
    refine ⟨![0, 2, 1] k, fun i => ?_⟩
    fin_cases k <;> fin_cases i <;> simp [ha, hu]

/-- strict frame (in the sense of §5) ⇒ strict tower -/
theorem HexFr.clsT (hQ : HexFr H a u) (hn : NormalForm H) (hs : StrictFr H a u) : ClsT H := by
  obtain ⟨htw, hm, w, hw⟩ := hn
  exact strictFrame_isStrictTower H htw hm hw (hQ.isStrictHexFrame hs)

/-! ### Canonical numbering -/

theorem c3_add3 (g : ℕ) : c3 (g + 3) = c3 g := by
  apply Fin.ext; simp [c3]

theorem c3_mod (g : ℕ) : c3 (g % 3) = c3 g := by
  apply Fin.ext; simp [c3]

theorem c3_one (c0 : Fin 3) : c0 + c3 1 = c0 + 1 := by rw [c3_succ, c3_zero]
theorem c3_two (c0 : Fin 3) : c0 + c3 2 = c0 + 1 + 1 := by rw [c3_succ, c3_one]

/-- every class is `c0 + c3 ρ` for a residue `ρ < 3` -/
theorem fin3_res (c0 k : Fin 3) : k = c0 + c3 (k - c0).val := by
  have : c3 (k - c0).val = k - c0 := Fin.ext (by simp [c3, Nat.mod_eq_of_lt (k - c0).isLt])
  rw [this]; abel

theorem c3_inj {ρ ρ' : ℕ} (h : ρ < 3) (h' : ρ' < 3) (c0 : Fin 3) (e : c0 + c3 ρ = c0 + c3 ρ') :
    ρ = ρ' := by
  have := congrArg Fin.val (add_left_cancel e)
  simp [c3] at this
  omega

/-! ### Staircases of size zero -/

theorem Staircase.A_eq {k : Fin 3} {iv ix lab : V → ℕ} (hQ : HexFr H a u)
    (hst : Staircase H a u k 0 iv ix lab) {v : V} (hv : ACl H a u k v) : v = a k :=
  hst.iv_inj v (a k) hv (hQ.a_mem k) (by have := hst.iv_le v hv; rw [hst.iv_a]; omega)

theorem Staircase.U_eq {k : Fin 3} {iv ix lab : V → ℕ} (hQ : HexFr H a u)
    (hst : Staircase H a u k 0 iv ix lab) {x : V} (hx : UCl H a u k x) : x = u k :=
  hst.ix_inj x (u k) hx (hQ.u_mem k) (by have := hst.ix_bd x hx; rw [hst.ix_u]; omega)

theorem Staircase.extra {k : Fin 3} {r : ℕ} {iv ix lab : V → ℕ} (hst : Staircase H a u k r iv ix lab)
    (hr : 1 ≤ r) : ∃ v, ACl H a u k v ∧ v ≠ a k := by
  obtain ⟨v, hv, e⟩ := hst.iv_surj 1 hr
  exact ⟨v, hv, fun h => by rw [h, hst.iv_a] at e; cases e⟩

namespace S7s

variable {f grp : V → ℕ} {N : ℕ} {c0 : Fin 3} {r : Fin 3 → ℕ} {iv ix lab : Fin 3 → V → ℕ}
  (T : S7s H a u f grp N c0 r iv ix lab)
include T

/-- group `g < N` contains a port, of class `c0 + c3 g` -/
theorem port_at {g : ℕ} (hg : g < N) : ∃ z, PCl H a u (c0 + c3 g) z ∧ grp z = g := by
  obtain ⟨k, z, hz, e⟩ := (T.S.g_N g).mp hg
  have hk := T.S.g_cls k z hz
  rw [e] at hk
  exact ⟨z, hk ▸ hz, e⟩

theorem three_le : 3 ≤ N := by
  obtain ⟨z, hz⟩ := T.S.hQ.P_nonempty T.S.hn.2.1.2 (c0 + c3 2)
  have h1 := T.grp_mod hz
  have h2 := T.S.grp_lt_N hz
  omega

/-- a fat class has at most two groups (Lemma 7.7): `N ≤ ρ + 6` -/
theorem le_six {ρ : ℕ} (hρ : ρ < 3) (hr : 1 ≤ r (c0 + c3 ρ)) : N ≤ ρ + 6 := by
  by_contra h
  obtain ⟨z1, h1, e1⟩ := T.port_at (g := ρ) (by omega)
  obtain ⟨z2, h2, e2⟩ := T.port_at (g := ρ + 3) (by omega)
  obtain ⟨z3, h3, e3⟩ := T.port_at (g := ρ + 3 + 3) (by omega)
  rw [c3_add3] at h2
  rw [c3_add3, c3_add3] at h3
  exact T.S.lemma_7_7 (T.st _) hr h1 h2 h3 (by omega) (by omega) (by omega)

/-- a fat class with a single group: `N ≤ ρ + 3` -/
theorem le_three {ρ : ℕ} (hρ : ρ < 3)
    (h1 : ∀ z z', PCl H a u (c0 + c3 ρ) z → PCl H a u (c0 + c3 ρ) z' → grp z = grp z') :
    N ≤ ρ + 3 := by
  by_contra h
  obtain ⟨z1, h1', e1⟩ := T.port_at (g := ρ) (by omega)
  obtain ⟨z2, h2, e2⟩ := T.port_at (g := ρ + 3) (by omega)
  rw [c3_add3] at h2
  have := h1 z1 z2 h1' h2
  omega

/-- Lemma 7.5 in canonical numbering -/
theorem single {ρ : ℕ} (hρ : ρ < 3) (hr : 1 ≤ r (c0 + c3 ρ))
    (h2 : 2 ≤ r (c0 + c3 ρ) ∨ ∃ ρ', ρ' < 3 ∧ ρ' ≠ ρ ∧ 1 ≤ r (c0 + c3 ρ')) :
    ∀ z z', PCl H a u (c0 + c3 ρ) z → PCl H a u (c0 + c3 ρ) z' → grp z = grp z' := by
  apply T.S.lemma_7_5 (T.st _) hr
  rcases h2 with h2 | ⟨ρ', hρ', hne, hr'⟩
  · exact Or.inl h2
  · obtain ⟨v, hv, hva⟩ := (T.st _).extra hr'
    exact Or.inr ⟨_, v, fun e => hne (c3_inj hρ' hρ c0 e), hv, hva⟩

/-- a non-fat class: the port of a group is unique -/
theorem port_unique0 {k : Fin 3} (hr : r k = 0) {z z' : V} (hz : PCl H a u k z)
    (hz' : PCl H a u k z') (e : grp z = grp z') : z = z' :=
  T.S.port_unique (T.st k) hz hz' e (by rw [T.lab_zero hz hr, T.lab_zero hz' hr])

/-! ### Three groups: the word `231`, i.e. `F_r(120)`, has a strict hexagon frame -/

theorem three_strict (hN : N = 3) : ClsT H := by
  obtain ⟨hr0, hr2⟩ := T.three_groups hN
  have hQ := T.S.hQ
  have hn := T.S.hn
  set k := c0 + 1 with hk
  set k2 := c0 + 1 + 1 with hk2
  have e1 : c0 + c3 1 = k := c3_one c0
  have e2 : c0 + c3 2 = k2 := c3_two c0
  obtain ⟨c, hc, gc⟩ := T.port_at (g := 0) (by omega)
  obtain ⟨d, hd, gd⟩ := T.port_at (g := 2) (by omega)
  rw [c3_zero] at hc
  rw [e2] at hd
  have n01 : c0 ≠ k := (fin3_s1 c0).symm
  have n02 : c0 ≠ k2 := (fin3_ss c0).symm
  have n12 : k ≠ k2 := fin3_s_ss c0
  -- all ports of classes c0, c0+2 are c, d
  have pc : ∀ z, PCl H a u c0 z → z = c := by
    intro z hz
    have m := T.grp_mod (g := 0) (by rw [c3_zero]; exact hz)
    have l := T.S.grp_lt_N hz
    exact T.port_unique0 hr0 hz hc (by omega)
  have pd : ∀ z, PCl H a u k2 z → z = d := by
    intro z hz
    have m := T.grp_mod (g := 2) (by rw [e2]; exact hz)
    have l := T.S.grp_lt_N hz
    exact T.port_unique0 hr2 hz hd (by omega)
  have pk : ∀ z, PCl H a u k z → grp z = 1 := by
    intro z hz
    have m := T.grp_mod (g := 1) (by rw [e1]; exact hz)
    have l := T.S.grp_lt_N hz
    omega
  let h : Fin 6 → V := ![a c0, c, u c0, a k2, d, u k2]
  have ua : ∀ i l, H.Adj (u i) (a l) ↔ l ≠ i := fun i l => by rw [H.adj_comm, hQ.au]
  have cd : ¬ H.Adj c d := fun e => by
    have := (T.S.adjP' hd hc).mp e.symm; omega
  have ca : ∀ l, H.Adj c (a l) ↔ l = c0 := fun l => (hc l).1
  have cu : ∀ l, H.Adj c (u l) ↔ l = c0 := fun l => (hc l).2
  have da : ∀ l, H.Adj d (a l) ↔ l = k2 := fun l => (hd l).1
  have du : ∀ l, H.Adj d (u l) ↔ l = k2 := fun l => (hd l).2
  have ac : ∀ l, H.Adj (a l) c ↔ l = c0 := fun l => by rw [H.adj_comm]; exact ca l
  have uc : ∀ l, H.Adj (u l) c ↔ l = c0 := fun l => by rw [H.adj_comm]; exact cu l
  have ad : ∀ l, H.Adj (a l) d ↔ l = k2 := fun l => by rw [H.adj_comm]; exact da l
  have ud : ∀ l, H.Adj (u l) d ↔ l = k2 := fun l => by rw [H.adj_comm]; exact du l
  have dc : ¬ H.Adj d c := fun e => cd e.symm
  have hadj : ∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h, hQ.au, ua, hQ.aa, hQ.uu, ca, cu, da, du, ac, uc, ad, ud, cd, dc, n01, n02, n12,
        n01.symm, n02.symm, n12.symm] <;> decide
  have st0 : Staircase H a u c0 0 (iv c0) (ix c0) (lab c0) := hr0 ▸ T.st c0
  have st2 : Staircase H a u k2 0 (iv k2) (ix k2) (lab k2) := hr2 ▸ T.st k2
  have hf : IsStrictHexFrame H h := by
    refine ⟨hex_inj_of_adj hadj, hadj, ?_⟩
    intro v hv
    rcases hQ.cls v with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · rcases fin3_cover j c0 k k2 n01 n02 n12 with rfl | rfl | rfl
      · exact absurd (st0.A_eq hQ hj) (hv 0)
      · have va := fun l => (hj l).1
        have vu := fun l => (hj l).2
        have vc : ¬ H.Adj v c := fun e => hQ.PA hc hj n01.symm e.symm
        have vd : ¬ H.Adj v d := fun e => hQ.PA hd hj n12 e.symm
        refine ⟨2, fun i => ?_⟩
        fin_cases i <;> simp [h, va, vu, vc, vd, n01, n12.symm]
      · exact absurd (st2.A_eq hQ hj) (hv 3)
    · rcases fin3_cover j c0 k k2 n01 n02 n12 with rfl | rfl | rfl
      · exact absurd (st0.U_eq hQ hj) (hv 2)
      · have va := fun l => (hj l).2
        have vu := fun l => (hj l).1
        have vc : ¬ H.Adj v c := fun e => hQ.PU hc hj n01.symm e.symm
        have vd : ¬ H.Adj v d := fun e => hQ.PU hd hj n12 e.symm
        refine ⟨0, fun i => ?_⟩
        fin_cases i <;> simp [h, va, vu, vc, vd, n01, n12.symm]
      · exact absurd (st2.U_eq hQ hj) (hv 5)
    · rcases fin3_cover j c0 k k2 n01 n02 n12 with rfl | rfl | rfl
      · exact absurd (pc v hj) (hv 1)
      · have va := fun l => (hj l).1
        have vu := fun l => (hj l).2
        have vc : H.Adj v c := ((T.S.adjP hc hj).mpr (by rw [gc, pk v hj]; omega)).symm
        have vd : H.Adj v d := (T.S.adjP hj hd).mpr (by rw [gd, pk v hj]; omega)
        refine ⟨1, fun i => ?_⟩
        fin_cases i <;> simp [h, va, vu, vc, vd, n01, n12, n01.symm, n12.symm]
      · exact absurd (pd v hj) (hv 4)
  obtain ⟨htw, hm, w, hw⟩ := hn
  exact strictFrame_isStrictTower H htw hm hw hf

end S7s

end ZoomN3
