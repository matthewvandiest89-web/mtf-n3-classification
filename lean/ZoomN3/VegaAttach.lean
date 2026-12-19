/-
The attachment lemma R2, part 1 (paper Appendix A.9; Claims A30–A33 = [LPR 4.30–4.33] =
paper Claims A.31–A.34): tools (T2, T3* for
Vega copies, neighbourhoods, D_2 on a hexagon), Claims A30, A31, A32, A33.
-/
import ZoomN3.VegaTwin

set_option linter.deprecated false

namespace ZoomN3

variable {V : Type} {H : SimpleGraph V}

/-! ### Neighbourhoods of the outer vertices -/

section Nbr
variable {i : ℕ} {μ ν : Bool} {p : ℕ}

theorem VVal.y_mu (hp : VVal i μ ν (3 * i - 1 + 7)) : μ = false := by
  cases μ
  · rfl
  · exact absurd ⟨rfl, rfl⟩ hp.2.1

theorem VVal.g_nu (hp : VVal i μ ν (2 * i - 1)) : ν = false := by
  cases ν
  · rfl
  · exact absurd ⟨rfl, rfl⟩ hp.2.2

set_option hygiene false in
macro "nbr_tac" : tactic => `(tactic| (
  rcases VVal_cases hp with hl | ⟨k, hk, rfl⟩
  · rw [VA_TG hl] at h; omega
  · rw [VA_TT _ _ (by omega) hk] at h
    interval_cases k <;> first | omega | exact absurd h (by decide)))

theorem nbrA (hp : VVal i μ ν p) (h : VA i (3 * i - 1 + 0) p) :
    p < i ∨ p = 3 * i - 1 + 1 ∨ p = 3 * i - 1 + 5 ∨ p = 3 * i - 1 + 6 := by nbr_tac
theorem nbrV (hp : VVal i μ ν p) (h : VA i (3 * i - 1 + 1) p) :
    (i ≤ p ∧ p < 2 * i) ∨ p = 3 * i - 1 + 0 ∨ p = 3 * i - 1 + 2 ∨ p = 3 * i - 1 + 7 := by nbr_tac
theorem nbrC (hp : VVal i μ ν p) (h : VA i (3 * i - 1 + 2) p) :
    (2 * i ≤ p ∧ p < 3 * i - 1) ∨ p = 3 * i - 1 + 1 ∨ p = 3 * i - 1 + 3 ∨ p = 3 * i - 1 + 6 := by
  nbr_tac
theorem nbrU (hp : VVal i μ ν p) (h : VA i (3 * i - 1 + 3) p) :
    p < i ∨ p = 3 * i - 1 + 2 ∨ p = 3 * i - 1 + 4 ∨ p = 3 * i - 1 + 7 := by nbr_tac
theorem nbrB (hp : VVal i μ ν p) (h : VA i (3 * i - 1 + 4) p) :
    (i ≤ p ∧ p < 2 * i) ∨ p = 3 * i - 1 + 3 ∨ p = 3 * i - 1 + 5 ∨ p = 3 * i - 1 + 6 := by nbr_tac
theorem nbrW (hp : VVal i μ ν p) (h : VA i (3 * i - 1 + 5) p) :
    (2 * i ≤ p ∧ p < 3 * i - 1) ∨ p = 3 * i - 1 + 4 ∨ p = 3 * i - 1 + 0 ∨ p = 3 * i - 1 + 7 := by
  nbr_tac
theorem nbrX (hp : VVal i μ ν p) (h : VA i (3 * i - 1 + 6) p) :
    p = 3 * i - 1 + 0 ∨ p = 3 * i - 1 + 4 ∨ p = 3 * i - 1 + 2 ∨ p = 3 * i - 1 + 7 := by nbr_tac
theorem nbrY (hp : VVal i μ ν p) (h : VA i (3 * i - 1 + 7) p) :
    p = 3 * i - 1 + 3 ∨ p = 3 * i - 1 + 1 ∨ p = 3 * i - 1 + 5 ∨ p = 3 * i - 1 + 6 := by nbr_tac

set_option hygiene false in
/-- a name with given adjacencies is determined (Γ-part by `omega`, outer part by `decide`) -/
macro "only_tac" : tactic => `(tactic| (
  rcases VVal_cases hz with hl | ⟨k, hk, rfl⟩
  · rw [VA_GT hl] at h1 h2 h3; omega
  · rw [VA_TT _ _ hk (by omega)] at h1 h2 h3
    interval_cases k <;> first | rfl | (exfalso; revert h1 h2 h3; decide)))

/-- only `y` is adjacent to `u, v, w` -/
theorem onlyY {z : ℕ} (hz : VVal i μ ν z) (h1 : VA i z (3 * i - 1 + 3)) (h2 : VA i z (3 * i - 1 + 1))
    (h3 : VA i z (3 * i - 1 + 5)) : z = 3 * i - 1 + 7 := by only_tac

/-- only `x` is adjacent to `a, b, c` -/
theorem onlyX {z : ℕ} (hz : VVal i μ ν z) (h1 : VA i z (3 * i - 1 + 0)) (h2 : VA i z (3 * i - 1 + 4))
    (h3 : VA i z (3 * i - 1 + 2)) : z = 3 * i - 1 + 6 := by only_tac

end Nbr

/-- `¬ VA` for explicit names -/
macro "vnadj" : tactic => `(tactic| first
  | (rw [VA_TT _ _ (by omega) (by omega)]; decide)
  | (rw [VA_GT (by omega)]; omega)
  | (rw [VA_TG (by omega)]; omega)
  | (rw [VA_GG (by omega) (by omega)]; omega))

/-- different colours -/
macro "vcolne" : tactic => `(tactic| (simp only [vcol]; split_ifs <;> omega))

theorem VTw.va {i : ℕ} {μ ν : Bool} {f : ℕ → V} {q : V} {z p : ℕ} (ht : VTw H i μ ν f q z)
    (hp : VVal i μ ν p) (h : H.Adj q (f p)) : VA i z p := (ht p hp).mp h

/-- exclude a twin: `ht : VTw f q z`, `h : q ∼ f p`, `¬ z ∼ p` -/
macro "vex" ht:term:max h:term:max : tactic =>
  `(tactic| exact absurd (VTw.va $ht (by vval') $h) (by vnadj))

theorem VCopy.rp {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f) {x : V}
    {z : ℕ} (ht : VTw H i μ ν f x z) : VCopy H i μ ν (NG.repl f z x) :=
  NG.Hom.repl (G := vNG i μ ν hi) hf ht

theorem rpA {f : ℕ → V} {q x : V} {p z : ℕ} (h : H.Adj q (f p)) (hne : p ≠ z) :
    H.Adj q (NG.repl f z x p) := by rw [NG.repl_ne _ hne]; exact h

theorem rpE {f : ℕ → V} {q x : V} {z : ℕ} (h : H.Adj q x) : H.Adj q (NG.repl f z x z) := by
  rw [NG.repl_eq]; exact h

theorem rpA' {f : ℕ → V} {q x : V} {p z : ℕ} (h : H.Adj q (NG.repl f z x p)) (hne : p ≠ z) :
    H.Adj q (f p) := by rw [NG.repl_ne _ hne] at h; exact h

theorem tau0_T {i : ℕ} (k : ℕ) : tau0 i (3 * i - 1 + k) = 3 * i - 1 + tab0 k := vmap_T _ _ _ _
theorem tau1_T {i : ℕ} (k : ℕ) : tau1 i (3 * i - 1 + k) = 3 * i - 1 + tab1 k := vmap_T _ _ _ _

/-- `D_2` on a closed walk of length 6 -/
theorem hexD2 (hD : PropD H 4) (htf : TriFree H) {x0 x1 x2 x3 x4 x5 : V} (h01 : H.Adj x0 x1)
    (h12 : H.Adj x1 x2) (h23 : H.Adj x2 x3) (h34 : H.Adj x3 x4) (h45 : H.Adj x4 x5)
    (h50 : H.Adj x5 x0) :
    ∃ t, (H.Adj t x0 ∧ H.Adj t x2 ∧ H.Adj t x4) ∨ (H.Adj t x1 ∧ H.Adj t x3 ∧ H.Adj t x5) := by
  obtain ⟨t, T, hT, hc⟩ := dm_list 2 hD (by norm_num) (by norm_num) htf [x0, x1, x2, x3, x4, x5] x0
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)] (by lbl_simp; lbl_close)
    [[0, 2, 4], [1, 3, 5]] (by decide +kernel)
  lbl_simp at hT
  rcases hT with rfl | rfl <;> lbl_simp at hc
  · exact ⟨t, Or.inl hc⟩
  · exact ⟨t, Or.inr hc⟩

/-- discrete intermediate value theorem -/
theorem ivt {P : ℕ → Prop} {lo hi : ℕ} (hs : ∀ j, lo ≤ j → j + 1 ≤ hi → (P j ↔ P (j + 1)))
    {p : ℕ} (hp1 : lo ≤ p) (hp2 : p ≤ hi) (hp : P p) : ∀ t, lo ≤ t → t ≤ hi → P t := by
  have key : ∀ d, lo + d ≤ hi → (P (lo + d) ↔ P lo) := by
    intro d
    induction d with
    | zero => intro; exact Iff.rfl
    | succ d ih =>
      intro h
      rw [← ih (by omega), ← add_assoc]
      exact (hs (lo + d) (by omega) (by omega)).symm
  intro t ht1 ht2
  have e1 := key (t - lo) (by omega)
  have e2 := key (p - lo) (by omega)
  rw [show lo + (t - lo) = t by omega] at e1
  rw [show lo + (p - lo) = p by omega] at e2
  exact e1.mpr (e2.mp hp)

/-! ### The context of §5 -/

/-- the standing hypotheses of §5: `H ∈ 𝔇_4`, a copy of `Υ_i^{μν}` with (Max) -/
structure ACtx (H : SimpleGraph V) (i : ℕ) (μ ν : Bool) : Prop where
  tf : TriFree H
  cn : CommonNbr H
  D : PropD H 4
  hi : 2 ≤ i
  max : VMax H i μ ν

section Attach
variable {i : ℕ} {μ ν : Bool} (C : ACtx H i μ ν)
include C

/-- (T2) -/
theorem ACtx.t2 {f : ℕ → V} (hf : VCopy H i μ ν f) {q : V} {z : ℕ} (hz : VVal i μ ν z)
    (h : ∀ p, VVal i μ ν p → VA i z p → H.Adj q (f p)) : VTw H i μ ν f q z :=
  NG.tw_of_sup (hf.ng C.hi) C.tf hz h

/-- (T3*) -/
theorem ACtx.t3 {f : ℕ → V} (hf : VCopy H i μ ν f) {z s : ℕ} {z' q : V} (hz : VVal i μ ν z)
    (hs : VVal i μ ν s) (hz' : VTw H i μ ν f z' z) (hq : VTw H i μ ν (NG.repl f z z') q s) :
    VTw H i μ ν f q s :=
  NG.Tw.trans (R1 C.tf C.cn C.D C.hi C.max) hf C.tf hz hs hz' hq

theorem ACtx.self {f : ℕ → V} (hf : VCopy H i μ ν f) {z : ℕ} (hz : VVal i μ ν z) :
    VTw H i μ ν f (f z) z := (hf.ng C.hi).tw_self C.tf hz

section Tw
variable {f : ℕ → V} (hf : VCopy H i μ ν f) {q : V}
include hf

theorem twA (hR : ∀ p, p < i → H.Adj q (f p)) (hv : H.Adj q (f (3 * i - 1 + 1)))
    (hw : H.Adj q (f (3 * i - 1 + 5))) (hx : H.Adj q (f (3 * i - 1 + 6))) :
    VTw H i μ ν f q (3 * i - 1 + 0) := by
  have hi := C.hi
  refine C.t2 hf (by vval) fun p hp h => ?_
  rcases nbrA hp h with h | rfl | rfl | rfl
  exacts [hR p h, hv, hw, hx]

theorem twV (hG : ∀ p, i ≤ p → p < 2 * i → VVal i μ ν p → H.Adj q (f p))
    (ha : H.Adj q (f (3 * i - 1 + 0))) (hc : H.Adj q (f (3 * i - 1 + 2)))
    (hy : μ = false → H.Adj q (f (3 * i - 1 + 7))) : VTw H i μ ν f q (3 * i - 1 + 1) := by
  have hi := C.hi
  refine C.t2 hf (by vval) fun p hp h => ?_
  rcases nbrV hp h with h | rfl | rfl | rfl
  exacts [hG p h.1 h.2 hp, ha, hc, hy hp.y_mu]

theorem twC (hB : ∀ p, 2 * i ≤ p → p < 3 * i - 1 → H.Adj q (f p))
    (hv : H.Adj q (f (3 * i - 1 + 1))) (hu : H.Adj q (f (3 * i - 1 + 3)))
    (hx : H.Adj q (f (3 * i - 1 + 6))) : VTw H i μ ν f q (3 * i - 1 + 2) := by
  have hi := C.hi
  refine C.t2 hf (by vval) fun p hp h => ?_
  rcases nbrC hp h with h | rfl | rfl | rfl
  exacts [hB p h.1 h.2, hv, hu, hx]

theorem twU (hR : ∀ p, p < i → H.Adj q (f p)) (hc : H.Adj q (f (3 * i - 1 + 2)))
    (hb : H.Adj q (f (3 * i - 1 + 4))) (hy : μ = false → H.Adj q (f (3 * i - 1 + 7))) :
    VTw H i μ ν f q (3 * i - 1 + 3) := by
  have hi := C.hi
  refine C.t2 hf (by vval) fun p hp h => ?_
  rcases nbrU hp h with h | rfl | rfl | rfl
  exacts [hR p h, hc, hb, hy hp.y_mu]

theorem twB (hG : ∀ p, i ≤ p → p < 2 * i → VVal i μ ν p → H.Adj q (f p))
    (hu : H.Adj q (f (3 * i - 1 + 3))) (hw : H.Adj q (f (3 * i - 1 + 5)))
    (hx : H.Adj q (f (3 * i - 1 + 6))) : VTw H i μ ν f q (3 * i - 1 + 4) := by
  have hi := C.hi
  refine C.t2 hf (by vval) fun p hp h => ?_
  rcases nbrB hp h with h | rfl | rfl | rfl
  exacts [hG p h.1 h.2 hp, hu, hw, hx]

theorem twW (hB : ∀ p, 2 * i ≤ p → p < 3 * i - 1 → H.Adj q (f p))
    (hb : H.Adj q (f (3 * i - 1 + 4))) (ha : H.Adj q (f (3 * i - 1 + 0)))
    (hy : μ = false → H.Adj q (f (3 * i - 1 + 7))) : VTw H i μ ν f q (3 * i - 1 + 5) := by
  have hi := C.hi
  refine C.t2 hf (by vval) fun p hp h => ?_
  rcases nbrW hp h with h | rfl | rfl | rfl
  exacts [hB p h.1 h.2, hb, ha, hy hp.y_mu]

theorem twX (ha : H.Adj q (f (3 * i - 1 + 0))) (hb : H.Adj q (f (3 * i - 1 + 4)))
    (hc : H.Adj q (f (3 * i - 1 + 2))) (hy : μ = false → H.Adj q (f (3 * i - 1 + 7))) :
    VTw H i μ ν f q (3 * i - 1 + 6) := by
  have hi := C.hi
  refine C.t2 hf (by vval) fun p hp h => ?_
  rcases nbrX hp h with rfl | rfl | rfl | rfl
  exacts [ha, hb, hc, hy hp.y_mu]

theorem twY (hμ : μ = false) (hu : H.Adj q (f (3 * i - 1 + 3))) (hv : H.Adj q (f (3 * i - 1 + 1)))
    (hw : H.Adj q (f (3 * i - 1 + 5))) (hx : H.Adj q (f (3 * i - 1 + 6))) :
    VTw H i μ ν f q (3 * i - 1 + 7) := by
  have hi := C.hi
  refine C.t2 hf (VVal.mkμ hμ (by omega) (by omega)) fun p hp h => ?_
  rcases nbrY hp h with rfl | rfl | rfl | rfl
  exacts [hu, hv, hw, hx]

/-- (T2) for a vertex of `Γ` -/
theorem twG {z : ℕ} (hz : z < 3 * i - 1) (hzv : VVal i μ ν z)
    (hΓ : ∀ p, p < 3 * i - 1 → VVal i μ ν p → VA i z p → H.Adj q (f p))
    (h1 : z < i → H.Adj q (f (3 * i - 1 + 0)) ∧ H.Adj q (f (3 * i - 1 + 3)))
    (h2 : i ≤ z → z < 2 * i → H.Adj q (f (3 * i - 1 + 4)) ∧ H.Adj q (f (3 * i - 1 + 1)))
    (h3 : 2 * i ≤ z → H.Adj q (f (3 * i - 1 + 2)) ∧ H.Adj q (f (3 * i - 1 + 5))) :
    VTw H i μ ν f q z := by
  refine C.t2 hf hzv fun p hp h => ?_
  rcases VVal_cases hp with hl | ⟨k, hk, rfl⟩
  · exact hΓ p hl hp h
  · rw [VA_GT hz] at h
    rcases h with ⟨hk', hz'⟩ | ⟨hk', hz'⟩ | ⟨hk', hz'⟩
    · rcases hk' with rfl | rfl
      exacts [(h1 hz').1, (h1 hz').2]
    · rcases hk' with rfl | rfl
      exacts [(h2 hz'.1 hz'.2).1, (h2 hz'.1 hz'.2).2]
    · rcases hk' with rfl | rfl
      exacts [(h3 hz').1, (h3 hz').2]

end Tw

/-! ### Small facts -/

section Small
variable {f : ℕ → V} (hf : VCopy H i μ ν f)
include hf

/-- V25 with a set of names that no vertex of `Υ` governs -/
theorem ACtx.noGov {t : V} {p1 p2 p3 : ℕ} (hp1 : VVal i μ ν p1) (hp2 : VVal i μ ν p2)
    (hp3 : VVal i μ ν p3) (h1 : H.Adj t (f p1)) (h2 : H.Adj t (f p2)) (h3 : H.Adj t (f p3))
    (hno : ∀ z, VVal i μ ν z → VA i z p1 → VA i z p2 → VA i z p3 → False) : False := by
  obtain ⟨z, hz, hg⟩ := V25 C.tf C.cn C.D C.hi hf C.max t
  exact hno z hz (hg _ hp1 h1) (hg _ hp2 h2) (hg _ hp3 h3)

/-- A30 (2): `q ∼ u, v, w` ⇒ `μ = 0` and `q` is a twin of `y` -/
theorem Ytw {t : V} (hu : H.Adj t (f (3 * i - 1 + 3))) (hv : H.Adj t (f (3 * i - 1 + 1)))
    (hw : H.Adj t (f (3 * i - 1 + 5))) : μ = false ∧ VTw H i μ ν f t (3 * i - 1 + 7) := by
  have hi := C.hi
  have hx := V16a C.tf C.cn C.D hi hf hu hv hw
  obtain ⟨z, hz, hg⟩ := V25 C.tf C.cn C.D hi hf C.max t
  have e : z = 3 * i - 1 + 7 :=
    onlyY hz (hg _ (by vval) hu) (hg _ (by vval) hv) (hg _ (by vval) hw)
  subst e
  have hμ := hz.y_mu
  exact ⟨hμ, twY C hf hμ hu hv hw hx⟩

/-- V23 for a twin `t` of `y`: no `q ∼ t` sees two colours of `Γ` -/
theorem ACtx.noY {t q : V} (hμ : μ = false) (ht : VTw H i μ ν f t (3 * i - 1 + 7))
    (hqt : H.Adj q t) {p p' : ℕ} (hp : VVal i μ ν p) (hp' : VVal i μ ν p') (hl : p < 3 * i - 1)
    (hl' : p' < 3 * i - 1) (hc : vcol i p ≠ vcol i p') (h1 : H.Adj q (f p))
    (h2 : H.Adj q (f p')) : False := by
  have hi := C.hi
  exact V23 C.tf C.cn C.D hi (hf.rp hi ht) C.max (q := q) (Or.inr ⟨hμ, rpE hqt⟩) hp hp' hl hl' hc
    (rpA h1 (by omega)) (rpA h2 (by omega))

theorem ACtx.noX {q : V} (hx : H.Adj q (f (3 * i - 1 + 6))) {p p' : ℕ} (hp : VVal i μ ν p)
    (hp' : VVal i μ ν p') (hl : p < 3 * i - 1) (hl' : p' < 3 * i - 1) (hc : vcol i p ≠ vcol i p')
    (h1 : H.Adj q (f p)) (h2 : H.Adj q (f p')) : False :=
  V23 C.tf C.cn C.D C.hi hf C.max (q := q) (Or.inl hx) hp hp' hl hl' hc h1 h2

end Small

/-! ### A30 -/

section A30
variable {f : ℕ → V} (hf : VCopy H i μ ν f) {q : V}
include hf

/-- A30 (1), (3) along one auxiliary path `g` (`a_2, a_4 ∈ N(q)`, `b_3 ∉ N(q)`): `q ∼ x, a_0, a_1` -/
theorem A30_core {g : ℕ → ℕ} (hg : MV i μ ν g) (h3 : H.Adj q (f (g 3))) (h5 : H.Adj q (f (g 5)))
    (hn : ¬ H.Adj q (f (g 9))) :
    H.Adj q (f (g 4)) ∧ H.Adj q (f (g 1)) ∧ H.Adj q (f (g 2)) := by
  have hM := hg.toM hf
  have hx : H.Adj q (f (g 4)) := lemmaB C.tf C.cn C.D hM 3 h3 h5
  rcases G10 C.tf C.cn C.D hM.rot.rot.rot (q := q) h3 h5 with ⟨-, -, h1, h2, -⟩ | h6
  · exact ⟨hx, h1, h2⟩
  · exact absurd h6 hn

theorem A30R (hv : H.Adj q (f (3 * i - 1 + 1))) (hw : H.Adj q (f (3 * i - 1 + 5)))
    (hu : ¬ H.Adj q (f (3 * i - 1 + 3))) : VTw H i μ ν f q (3 * i - 1 + 0) := by
  have hi := C.hi
  have hx := (A30_core C hf (MV_R hi (μ := μ) (ν := ν) (j := 0) (by omega)) hw hv hu).1
  refine twA C hf (fun p hp => ?_) hv hw hx
  by_cases h2 : p + 2 ≤ i
  · exact (A30_core C hf (MV_R hi h2) hw hv hu).2.1
  · have := (A30_core C hf (MV_R hi (μ := μ) (ν := ν) (j := p - 1) (by omega)) hw hv hu).2.2
    change H.Adj q (f (p - 1 + 1)) at this
    rwa [show p - 1 + 1 = p by omega] at this

theorem A30G (hpG : ν = false ∨ 3 ≤ i) (hu : H.Adj q (f (3 * i - 1 + 3)))
    (hw : H.Adj q (f (3 * i - 1 + 5))) (hv : ¬ H.Adj q (f (3 * i - 1 + 1))) :
    VTw H i μ ν f q (3 * i - 1 + 4) := by
  have hi := C.hi
  have hv1 : VVal i μ ν (i + 1) := by
    rcases hpG with h | h
    · exact VVal.mkν h (by omega) (by omega)
    · exact VVal.mk (by omega) (by omega) (by omega)
  have hx := (A30_core C hf (MV_G hi (j := i) le_rfl (by omega) hv1) hu hw hv).1
  refine twB C hf (fun p hp hp' hpv => ?_) hu hw hx
  by_cases h2 : p + 2 ≤ 2 * i ∧ VVal i μ ν (p + 1)
  · exact (A30_core C hf (MV_G hi hp h2.1 h2.2) hu hw hv).2.1
  · have hpi : i ≤ p - 1 := by
      by_contra hc
      apply h2
      refine ⟨by omega, ?_⟩
      rcases hpG with hν | h3
      · exact VVal.mkν hν (by omega) (by omega)
      · exact VVal.mk (by omega) (by omega) (by omega)
    have := (A30_core C hf (MV_G hi (j := p - 1) hpi (by omega)
      (by rwa [show p - 1 + 1 = p by omega])) hu hw hv).2.2
    change H.Adj q (f (p - 1 + 1)) at this
    rwa [show p - 1 + 1 = p by omega] at this

theorem A30B (h3 : 3 ≤ i) (hu : H.Adj q (f (3 * i - 1 + 3))) (hv : H.Adj q (f (3 * i - 1 + 1)))
    (hw : ¬ H.Adj q (f (3 * i - 1 + 5))) : VTw H i μ ν f q (3 * i - 1 + 2) := by
  have hi := C.hi
  have hx := (A30_core C hf (MV_B hi (μ := μ) (ν := ν) (j := 2 * i) le_rfl (by omega)) hv hu hw).1
  refine twC C hf (fun p hp hp' => ?_) hv hu hx
  by_cases h2 : p + 2 < 3 * i
  · exact (A30_core C hf (MV_B hi hp h2) hv hu hw).2.1
  · have := (A30_core C hf (MV_B hi (μ := μ) (ν := ν) (j := p - 1) (by omega) (by omega))
      hv hu hw).2.2
    change H.Adj q (f (p - 1 + 1)) at this
    rwa [show p - 1 + 1 = p by omega] at this

/-- A30 (4): `i = 2`, `q ∼ u, v`, `q ≁ w` -/
theorem A30B2 (h2 : i = 2) (hu : H.Adj q (f (3 * i - 1 + 3))) (hv : H.Adj q (f (3 * i - 1 + 1)))
    (hw : ¬ H.Adj q (f (3 * i - 1 + 5))) : VTw H i μ ν f q (3 * i - 1 + 2) := by
  have hi := C.hi
  have hg := (MV_R hi (μ := μ) (ν := ν) (j := 0) (by omega)).rot.rot.rot.rot.refl
  have hM := hg.toM hf
  have hx : H.Adj q (f (3 * i - 1 + 6)) := by
    by_contra hx
    obtain ⟨-, t, -, t2, t4, t8⟩ := G11 C.tf C.cn C.D hM (q := q) hv hu hx
    exact C.noX hf (p := 1) (p' := 0 + i) t2 (by vval) (by vval) (by omega) (by omega) (by vcolne)
      t4 t8
  -- a twin `4′` of `4 = b_4` adjacent to `q`
  obtain ⟨d, hd, hqd⟩ : ∃ d, VTw H i μ ν f d (0 + 2 * i) ∧ H.Adj q d := by
    rcases G12 C.tf C.cn C.D hM (q := q) hv hu with h | h | ⟨-, b0', -, hb, -, hqb⟩
    · exact absurd h hw
    · exact ⟨_, C.self hf (by vval), h⟩
    · refine ⟨b0', twG C hf (z := 0 + 2 * i) (by omega) (by vval) (fun p hp hpv h => ?_) (fun h => absurd h (by omega))
        (fun _ h => absurd h (by omega)) (fun _ => ⟨hb.adj (p := 9) (by decide) (by decide),
          hb.adj (p := 3) (by decide) (by decide)⟩), hqb⟩
      rw [VA_GG (by omega) hp] at h
      rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
      · exact hb.adj (p := 4) (by decide) (by decide)
      · have := hb.adj (p := 8) (by decide) (by decide)
        change H.Adj b0' (f (0 + i)) at this
        rwa [show 0 + i = 2 by omega] at this
  have hf2 := hf.rp hi hd
  refine C.t3 hf (by vval) (by vval) hd (twC C hf2 (fun p hp hp' => ?_) (rpA hv (by omega))
    (rpA hu (by omega)) (rpA hx (by omega)))
  obtain rfl : p = 0 + 2 * i := by omega
  exact rpE hqd

/-- A30 (5): `i = 2`, `ν = 1`, `q ∼ u, w`, `q ≁ v` (via `τ_1`) -/
theorem A30G2 (h2 : i = 2) (hν : ν = true) (hu : H.Adj q (f (3 * i - 1 + 3)))
    (hw : H.Adj q (f (3 * i - 1 + 5))) (hv : ¬ H.Adj q (f (3 * i - 1 + 1))) :
    VTw H i μ ν f q (3 * i - 1 + 4) := by
  subst hν
  have hi := C.hi
  have hg := tau1_iso hi μ
  have := A30B2 C (hf.comp hi hg) (q := q) h2 (by rw [Function.comp_apply, tau1_T]; exact hu)
    (by rw [Function.comp_apply, tau1_T]; exact hw)
    (by rw [Function.comp_apply, tau1_T]; exact hv)
  have := VTw.uncomp hi hg (by vval) this
  rw [tau1_T] at this
  exact this

/-- **A30** ([LPR 4.30]): `q` adjacent to two of `u, v, w` is a twin of `a`, `b`, `c` or (`μ = 0`) `y` -/
theorem A30 (h : (H.Adj q (f (3 * i - 1 + 3)) ∧ H.Adj q (f (3 * i - 1 + 1))) ∨
      (H.Adj q (f (3 * i - 1 + 1)) ∧ H.Adj q (f (3 * i - 1 + 5))) ∨
      (H.Adj q (f (3 * i - 1 + 3)) ∧ H.Adj q (f (3 * i - 1 + 5)))) :
    VTw H i μ ν f q (3 * i - 1 + 0) ∨ VTw H i μ ν f q (3 * i - 1 + 4) ∨
      VTw H i μ ν f q (3 * i - 1 + 2) ∨ (μ = false ∧ VTw H i μ ν f q (3 * i - 1 + 7)) := by
  have hi := C.hi
  by_cases hu : H.Adj q (f (3 * i - 1 + 3)) <;> by_cases hv : H.Adj q (f (3 * i - 1 + 1)) <;>
    by_cases hw : H.Adj q (f (3 * i - 1 + 5))
  · exact Or.inr (Or.inr (Or.inr (Ytw C hf hu hv hw)))
  · right; right; left
    by_cases h3 : 3 ≤ i
    · exact A30B C hf h3 hu hv hw
    · exact A30B2 C hf (by omega) hu hv hw
  · right; left
    by_cases hpG : ν = false ∨ 3 ≤ i
    · exact A30G C hf hpG hu hw hv
    · refine A30G2 C hf (by omega) ?_ hu hw hv
      cases ν
      · exact absurd (Or.inl rfl) hpG
      · rfl
  · exfalso; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> contradiction
  · left; exact A30R C hf hv hw hu
  all_goals exfalso; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> contradiction

/-- **A31** ([LPR 4.31]): `μ = 0`, `q` adjacent to two of `a, b, c` is a twin of `u, v, w` or `x` -/
theorem A31 (hμ : μ = false) (h : (H.Adj q (f (3 * i - 1 + 0)) ∧ H.Adj q (f (3 * i - 1 + 4))) ∨
      (H.Adj q (f (3 * i - 1 + 4)) ∧ H.Adj q (f (3 * i - 1 + 2))) ∨
      (H.Adj q (f (3 * i - 1 + 0)) ∧ H.Adj q (f (3 * i - 1 + 2)))) :
    VTw H i μ ν f q (3 * i - 1 + 3) ∨ VTw H i μ ν f q (3 * i - 1 + 1) ∨
      VTw H i μ ν f q (3 * i - 1 + 5) ∨ VTw H i μ ν f q (3 * i - 1 + 6) := by
  subst hμ
  have hi := C.hi
  have hg := sig_iso hi ν
  have e : ∀ k, (f ∘ sig i) (3 * i - 1 + k) = f (3 * i - 1 + tabS k) := fun k => by
    rw [Function.comp_apply, sig_T]
  have ut : ∀ {z : ℕ}, VVal i false ν z → VTw H i false ν (f ∘ sig i) q z →
      VTw H i false ν f q (sig i z) := fun hz h => VTw.uncomp hi hg hz h
  rcases A30 C (hf.comp hi hg) (q := q) (by simp only [e]; exact h) with h | h | h | ⟨-, h⟩
  · have := ut (by vval) h; rw [sig_T] at this; exact Or.inl this
  · have := ut (by vval) h; rw [sig_T] at this; exact Or.inr (Or.inl this)
  · have := ut (by vval) h; rw [sig_T] at this; exact Or.inr (Or.inr (Or.inl this))
  · have := ut (VVal.mkμ rfl (by omega) (by omega)) h; rw [sig_T] at this
    exact Or.inr (Or.inr (Or.inr this))

/-! ### A32 -/

/-- A32, one step of the discrete IVT: in `Γ(g)` with `a_3 = x` and `q ∼ b_0, b_1`, `q ∼ a_0 ⇔ q ∼ a_1`
(G11 for `k = 0, ε = 1` and `k = 1, ε = −1`, V23) -/
theorem A32_step {g : ℕ → ℕ} (hg : MV i μ ν g) {P1 P2 P8 P10 : ℕ} (e1 : g 1 = P1) (e2 : g 2 = P2)
    (e8 : g 8 = P8) (e10 : g 10 = P10) (e4 : g 4 = 3 * i - 1 + 6) (h6 : H.Adj q (f (g 6)))
    (h7 : H.Adj q (f (g 7))) (l1 : P1 < 3 * i - 1) (l2 : P2 < 3 * i - 1) (l8 : P8 < 3 * i - 1)
    (l10 : P10 < 3 * i - 1) (c1 : vcol i P2 ≠ vcol i P8) (c2 : vcol i P1 ≠ vcol i P10) :
    H.Adj q (f P1) ↔ H.Adj q (f P2) := by
  have hM := hg.toM hf
  have v1 : VVal i μ ν (g 1) := (hg 1 0 (by decide) (by decide) (by decide)).1
  have v2 : VVal i μ ν (g 2) := (hg 2 0 (by decide) (by decide) (by decide)).1
  have v8 : VVal i μ ν (g 8) := (hg 8 1 (by decide) (by decide) (by decide)).1
  have v10 : VVal i μ ν (g 10) := (hg 10 2 (by decide) (by decide) (by decide)).1
  subst e1 e2 e8 e10
  constructor
  · intro h1
    by_contra h2
    obtain ⟨-, t, -, t2, t4, t8⟩ := G11 C.tf C.cn C.D hM (q := q) h1 h7 h2
    exact C.noX hf (by rw [← e4]; exact t4) v2 v8 l2 l8 c1 t2 t8
  · intro h2
    by_contra h1
    obtain ⟨-, t, -, t2, t4, t8⟩ := G11 C.tf C.cn C.D (hg.rot.refl.toM hf) (q := q) h2 h6 h1
    exact C.noX hf (by rw [← e4]; exact t4) v1 v10 l1 l10 c2 t2 t8

/-- **A32** ([LPR 4.32]): `q` adjacent to two of `a, b, c` and to a vertex of `Γ` is a twin of
`u, v` or `w` -/
theorem A32 (h : (H.Adj q (f (3 * i - 1 + 0)) ∧ H.Adj q (f (3 * i - 1 + 4))) ∨
      (H.Adj q (f (3 * i - 1 + 4)) ∧ H.Adj q (f (3 * i - 1 + 2))) ∨
      (H.Adj q (f (3 * i - 1 + 0)) ∧ H.Adj q (f (3 * i - 1 + 2))))
    {p : ℕ} (hl : p < 3 * i - 1) (hv : VVal i μ ν p) (hq : H.Adj q (f p)) :
    VTw H i μ ν f q (3 * i - 1 + 3) ∨ VTw H i μ ν f q (3 * i - 1 + 1) ∨
      VTw H i μ ν f q (3 * i - 1 + 5) := by
  have hi := C.hi
  by_cases hμ : μ = false
  · rcases A31 C hf hμ h with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
    · vex h' hq
  have hy : μ = false → H.Adj q (f (3 * i - 1 + 7)) := fun h => absurd h hμ
  have ntr : ∀ {s : ℕ}, VVal i μ ν s → VA i s p → H.Adj q (f s) → False := fun hs hsp hqs =>
    C.tf _ _ _ hqs (hf _ _ hs hv hsp) hq
  rcases (show p < i ∨ (i ≤ p ∧ p < 2 * i) ∨ 2 * i ≤ p by omega) with hp | hp | hp
  · have hna : ¬ H.Adj q (f (3 * i - 1 + 0)) := ntr (by vval) (by vadj)
    have hbc : H.Adj q (f (3 * i - 1 + 4)) ∧ H.Adj q (f (3 * i - 1 + 2)) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [absurd h1 hna, ⟨h1, h2⟩, absurd h1 hna]
    have hall := ivt (P := fun t => H.Adj q (f t)) (lo := 0) (hi := i - 1)
      (fun j _ hj => A32_step C hf (MV_R hi (j := j) (by omega)) (P1 := j) (P2 := j + 1)
        (P8 := j + i) (P10 := j + 2 * i) rfl rfl rfl rfl rfl hbc.1 hbc.2 (by omega) (by omega)
        (by omega) (by omega) (by vcolne) (by vcolne)) (Nat.zero_le p) (by omega) hq
    exact Or.inl (twU C hf (fun t ht => hall t (Nat.zero_le _) (by omega)) hbc.2 hbc.1 hy)
  · have hnb : ¬ H.Adj q (f (3 * i - 1 + 4)) := ntr (by vval) (by vadj)
    have hac : H.Adj q (f (3 * i - 1 + 0)) ∧ H.Adj q (f (3 * i - 1 + 2)) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [absurd h2 hnb, absurd h1 hnb, ⟨h1, h2⟩]
    obtain ⟨T, hT1, hT2, hT3, hT4⟩ : ∃ T, i + 1 ≤ T + 1 ∧ T < 2 * i ∧
        (∀ t, i ≤ t → t ≤ T → VVal i μ ν t) ∧ (∀ t, t < 2 * i → VVal i μ ν t → t ≤ T) := by
      cases ν
      · exact ⟨2 * i - 1, by omega, by omega, fun t _ _ => VVal.mkν rfl (by omega) (by omega),
          fun t _ _ => by omega⟩
      · refine ⟨2 * i - 2, by omega, by omega, fun t _ _ => VVal.mk (by omega) (by omega)
          (by omega), fun t ht hv => ?_⟩
        by_contra hc
        exact hv.2.2 ⟨rfl, by omega⟩
    have hall := ivt (P := fun t => H.Adj q (f t)) (lo := i) (hi := T)
      (fun j hj1 hj2 => A32_step C hf (MV_G hi (j := j) hj1 (by omega) (hT3 _ (by omega) hj2))
        (P1 := j) (P2 := j + 1) (P8 := j + i) (P10 := j + 1 - i) rfl rfl rfl rfl rfl hac.2 hac.1
        (by omega) (by omega) (by omega) (by omega) (by vcolne) (by vcolne))
      hp.1 (hT4 p hp.2 hv) hq
    exact Or.inr (Or.inl (twV C hf (fun t ht ht' htv => hall t ht (hT4 t ht' htv)) hac.1
      hac.2 hy))
  · have hnc : ¬ H.Adj q (f (3 * i - 1 + 2)) := ntr (by vval) (by vadj)
    have hab : H.Adj q (f (3 * i - 1 + 0)) ∧ H.Adj q (f (3 * i - 1 + 4)) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨h1, h2⟩, absurd h2 hnc, absurd h2 hnc]
    have hall := ivt (P := fun t => H.Adj q (f t)) (lo := 2 * i) (hi := 3 * i - 2)
      (fun j hj1 hj2 => A32_step C hf (MV_B hi (j := j) hj1 (by omega))
        (P1 := j) (P2 := j + 1) (P8 := j + 1 - 2 * i) (P10 := j + 1 - i) rfl rfl rfl rfl rfl
        hab.1 hab.2 (by omega) (by omega) (by omega) (by omega) (by vcolne) (by vcolne))
      hp (by omega) hq
    exact Or.inr (Or.inr (twW C hf (fun t ht ht' => hall t ht (by omega)) hab.2 hab.1 hy))

/-! ### A33 -/

/-- A33 (α), (β) in `Γ(g)` (`g` the labelling rotated so that `k = 0, ε = 1`): `q ∼ a_0, b_1`
(of different colours), `a_2 = x`; then `q ∼ a_1` and `q` is adjacent to a twin of `b_0` -/
theorem A33_core {g : ℕ → ℕ} (hg : MV i μ ν g) {P1 P7 S : ℕ} (e1 : g 1 = P1) (e7 : g 7 = P7)
    (e3 : g 3 = 3 * i - 1 + 6) (e6 : g 6 = S) (l1 : P1 < 3 * i - 1) (l7 : P7 < 3 * i - 1)
    (c : vcol i P1 ≠ vcol i P7) (h1 : H.Adj q (f P1)) (h7 : H.Adj q (f P7))
    (hY : ∀ t, H.Adj t (f (g 2)) → H.Adj t (f (g 4)) → H.Adj t (f (g 8)) →
      μ = false ∧ VTw H i μ ν f t (3 * i - 1 + 7))
    (hT : ∀ s, MTw H (f ∘ g) s 6 → VTw H i μ ν f s S) :
    H.Adj q (f (g 2)) ∧ ∃ s, VTw H i μ ν f s S ∧ H.Adj q s := by
  have hM := hg.toM hf
  have v1 : VVal i μ ν (g 1) := (hg 1 0 (by decide) (by decide) (by decide)).1
  have v7 : VVal i μ ν (g 7) := (hg 7 4 (by decide) (by decide) (by decide)).1
  have v6 : VVal i μ ν (g 6) := (hg 6 3 (by decide) (by decide) (by decide)).1
  subst e1 e7 e6
  have hx : ¬ H.Adj q (f (g 3)) := fun hx =>
    C.noX hf (by rw [← e3]; exact hx) v1 v7 l1 l7 c h1 h7
  have h2 : H.Adj q (f (g 2)) := by
    by_contra hn
    obtain ⟨-, t, hqt, t2, t4, t8⟩ := G11 C.tf C.cn C.D hM (q := q) h1 h7 hn
    obtain ⟨hμ, ht⟩ := hY t t2 t4 t8
    exact C.noY hf hμ ht hqt v1 v7 l1 l7 c h1 h7
  refine ⟨h2, ?_⟩
  rcases G12 C.tf C.cn C.D hM (q := q) h1 h7 with h | h | ⟨-, b0', -, hb, -, hqb⟩
  · exact absurd h hx
  · exact ⟨_, C.self hf v6, h⟩
  · exact ⟨b0', hT b0' hb, hqb⟩

/-- **A33**, red `J = j + 1` ([LPR 4.33]): `q ∼ j + 1, j + i` ⇒ `q` is a twin of `j + 2i` -/
theorem A33R {j : ℕ} (hj : j + 2 ≤ i) (h1 : H.Adj q (f (j + 1))) (h2 : H.Adj q (f (j + i))) :
    VTw H i μ ν f q (j + 2 * i) := by
  have hi := C.hi
  have hg := (MV_R hi (μ := μ) (ν := ν) hj).rot
  have hT : ∀ s, MTw H (f ∘ (mtab (ptab 0 i j) ∘ mRot)) s 6 →
      VTw H i μ ν f s (3 * i - 1 + 2) := by
    intro s hs
    have sv : H.Adj s (f (3 * i - 1 + 1)) := hs.adj (p := 4) (by decide) (by decide)
    have su : H.Adj s (f (3 * i - 1 + 3)) := hs.adj (p := 8) (by decide) (by decide)
    have sb : H.Adj s (f (j + 2 * i)) := hs.adj (p := 9) (by decide) (by decide)
    rcases A30 C hf (Or.inl ⟨su, sv⟩) with h | h | h | ⟨-, h⟩
    · vex h su
    · vex h sv
    · exact h
    · vex h sb
  obtain ⟨hw, c', hc', hqc⟩ := A33_core C hf hg (P1 := j + 1) (P7 := j + i)
    (S := 3 * i - 1 + 2) rfl rfl rfl rfl (by omega) (by omega) (by vcolne) h1 h2
    (fun t t2 t4 t8 => Ytw C hf t8 t4 t2) hT
  have hf2 := hf.rp hi hc'
  have q2c : H.Adj q (NG.repl f (3 * i - 1 + 2) c' (3 * i - 1 + 2)) := rpE hqc
  have q2w : H.Adj q (NG.repl f (3 * i - 1 + 2) c' (3 * i - 1 + 5)) := rpA hw (by omega)
  have q2j : H.Adj q (NG.repl f (3 * i - 1 + 2) c' (j + 1)) := rpA h1 (by omega)
  have q2ji : H.Adj q (NG.repl f (3 * i - 1 + 2) c' (j + i)) := rpA h2 (by omega)
  refine C.t3 hf (by vval) (by vval) hc' (twG C hf2 (by omega) (by vval) (fun p hp hpv h => ?_)
    (fun h => absurd h (by omega)) (fun _ h => absurd h (by omega)) (fun _ => ⟨q2c, q2w⟩))
  rw [VA_GG (by omega) hp] at h
  by_cases hpi : p < i
  · exact V19a C.tf C.cn C.D hi hf2 q2c q2w q2j (by omega) hpi
  · exact V19b C.tf C.cn C.D hi hf2 q2c q2w (by omega) (by vval) q2ji (by omega) (by omega)

/-- **A33**, green `J = j + 1`: `q ∼ j + 1, j + i` ⇒ `q` is a twin of `j + 1 − i` -/
theorem A33G {j : ℕ} (hj : i ≤ j) (hj' : j + 2 ≤ 2 * i) (hv : VVal i μ ν (j + 1))
    (h1 : H.Adj q (f (j + 1))) (h2 : H.Adj q (f (j + i))) : VTw H i μ ν f q (j + 1 - i) := by
  have hi := C.hi
  have hg := (MV_G hi hj hj' hv).rot
  have hT : ∀ s, MTw H (f ∘ (mtab (ptab 1 i j) ∘ mRot)) s 6 →
      VTw H i μ ν f s (3 * i - 1 + 0) := by
    intro s hs
    have sw : H.Adj s (f (3 * i - 1 + 5)) := hs.adj (p := 4) (by decide) (by decide)
    have sv : H.Adj s (f (3 * i - 1 + 1)) := hs.adj (p := 8) (by decide) (by decide)
    have sr : H.Adj s (f (j + 1 - i)) := hs.adj (p := 9) (by decide) (by decide)
    rcases A30 C hf (Or.inr (Or.inl ⟨sv, sw⟩)) with h | h | h | ⟨-, h⟩
    · exact h
    · vex h sv
    · vex h sw
    · vex h sr
  obtain ⟨hu, a', ha', hqa⟩ := A33_core C hf hg (P1 := j + 1) (P7 := j + i)
    (S := 3 * i - 1 + 0) rfl rfl rfl rfl (by omega) (by omega) (by vcolne) h1 h2
    (fun t t2 t4 t8 => Ytw C hf t2 t8 t4) hT
  have hf2 := hf.rp hi ha'
  have q2a : H.Adj q (NG.repl f (3 * i - 1 + 0) a' (3 * i - 1 + 0)) := rpE hqa
  have q2u : H.Adj q (NG.repl f (3 * i - 1 + 0) a' (3 * i - 1 + 3)) := rpA hu (by omega)
  have q2j : H.Adj q (NG.repl f (3 * i - 1 + 0) a' (j + 1)) := rpA h1 (by omega)
  have q2ji : H.Adj q (NG.repl f (3 * i - 1 + 0) a' (j + i)) := rpA h2 (by omega)
  refine C.t3 hf (by vval) (by vval) ha' (twG C hf2 (by omega) (by vval) (fun p hp hpv h => ?_)
    (fun _ => ⟨q2a, q2u⟩) (fun h _ => absurd h (by omega)) (fun h => absurd h (by omega)))
  rw [VA_GG (by omega) hp] at h
  by_cases hp2 : p < 2 * i
  · exact V20a C.tf C.cn C.D hi hf2 q2a q2u (by omega) q2j (by omega) hp2 hpv
  · exact V20b C.tf C.cn C.D hi hf2 q2a q2u (by omega) q2ji (by omega) (by omega)

/-- **A33**, blue `J = r + 2i` (`J⁺ = r`): `q ∼ r, r + 2i` ⇒ `q` is a twin of `r + i` -/
theorem A33B {r : ℕ} (hr : r + 2 ≤ i) (h1 : H.Adj q (f r)) (h2 : H.Adj q (f (r + 2 * i))) :
    VTw H i μ ν f q (r + i) := by
  have hi := C.hi
  have hg := (MV_R hi (μ := μ) (ν := ν) hr).refl
  have hT : ∀ s, MTw H (f ∘ (mtab (ptab 0 i r) ∘ mRefl)) s 6 →
      VTw H i μ ν f s (3 * i - 1 + 4) := by
    intro s hs
    have sw : H.Adj s (f (3 * i - 1 + 5)) := hs.adj (p := 4) (by decide) (by decide)
    have su : H.Adj s (f (3 * i - 1 + 3)) := hs.adj (p := 8) (by decide) (by decide)
    have sg : H.Adj s (f (r + i)) := hs.adj (p := 9) (by decide) (by decide)
    rcases A30 C hf (Or.inr (Or.inr ⟨su, sw⟩)) with h | h | h | ⟨-, h⟩
    · vex h su
    · exact h
    · vex h sw
    · vex h sg
  obtain ⟨hv, b', hb', hqb⟩ := A33_core C hf hg (P1 := r) (P7 := r + 2 * i)
    (S := 3 * i - 1 + 4) rfl rfl rfl rfl (by omega) (by omega) (by vcolne) h1 h2
    (fun t t2 t4 t8 => Ytw C hf t8 t2 t4) hT
  have hf2 := hf.rp hi hb'
  have q2b : H.Adj q (NG.repl f (3 * i - 1 + 4) b' (3 * i - 1 + 4)) := rpE hqb
  have q2v : H.Adj q (NG.repl f (3 * i - 1 + 4) b' (3 * i - 1 + 1)) := rpA hv (by omega)
  have q2r : H.Adj q (NG.repl f (3 * i - 1 + 4) b' r) := rpA h1 (by omega)
  have q2r2 : H.Adj q (NG.repl f (3 * i - 1 + 4) b' (r + 2 * i)) := rpA h2 (by omega)
  refine C.t3 hf (by vval) (by vval) hb' (twG C hf2 (by omega) (by vval) (fun p hp hpv h => ?_)
    (fun h => absurd h (by omega)) (fun _ _ => ⟨q2b, q2v⟩) (fun h => absurd h (by omega)))
  rw [VA_GG (by omega) hp] at h
  by_cases hpr : p ≤ r
  · exact V17a C.tf C.cn C.D hi hf2 q2b q2v (by omega) q2r hpr
  · exact V17b C.tf C.cn C.D hi hf2 q2b q2v (by omega) q2r2 (by omega) hp

end A30

end Attach

end ZoomN3
