/-
The attachment lemma R2, part 2 (paper Appendix A.9; Claims A34–A37 = [LPR 4.34–4.37] =
paper Claims A.35–A.38): Claims A34, A35,
A36, A37.
-/
import ZoomN3.VegaAttach

set_option linter.deprecated false

namespace ZoomN3

variable {V : Type} {H : SimpleGraph V}

theorem tau0_G {i p : ℕ} (hi : 1 ≤ i) (hp : p ≤ 2 * i - 1) : tau0 i p = 2 * i - 1 - p := by
  rw [tau0, vmap_G _ _ (by omega)]; exact if_pos hp

theorem tau1_G {i p : ℕ} (hi : 1 ≤ i) (hp : p ≤ i - 1) : tau1 i p = i - 1 - p := by
  rw [tau1, vmap_G _ _ (by omega)]; exact if_pos hp

theorem tau1_G' {i p : ℕ} (hp : i ≤ p) (hp' : p < 3 * i - 1) : tau1 i p = 4 * i - 2 - p := by
  rw [tau1, vmap_G _ _ hp']; exact if_neg (by omega)

/-- a vertex adjacent to `c` and `w` is blue -/
theorem cw_blue {i : ℕ} {μ ν : Bool} {z : ℕ} (hz : VVal i μ ν z) (h2 : VA i z (3 * i - 1 + 2))
    (h5 : VA i z (3 * i - 1 + 5)) : 2 * i ≤ z ∧ z < 3 * i - 1 := by
  rcases nbrW hz (VA_symm h5) with h | rfl | rfl | rfl
  · exact h
  all_goals exact absurd h2 (by vnadj)

section Attach2
variable {i : ℕ} {μ ν : Bool} (C : ACtx H i μ ν)
include C
variable {f : ℕ → V} (hf : VCopy H i μ ν f) {q : V}
include hf

/-- G9 (`k = 3`) in `Γ(g)` with `c, b_3 ∈ N(q)`, when `M`-twins of `b_2`, `b_4` are `Ω`-twins:
`q ∼ b_2` or `q ∼ b_4` (else a triangle by W28) -/
theorem G9pair {g : ℕ → ℕ} (hg : MV i μ ν g) (hq0 : H.Adj q (f (g 0))) (hq9 : H.Adj q (f (g 9)))
    (h8 : ∀ β, MTw H (f ∘ g) β 8 → VTw H i μ ν f β (g 8))
    (h10 : ∀ β, MTw H (f ∘ g) β 10 → VTw H i μ ν f β (g 10)) :
    H.Adj q (f (g 8)) ∨ H.Adj q (f (g 10)) := by
  have hM := hg.toM hf
  rcases G9 C.tf C.cn C.D hM.rot.rot.rot (q := q) hq0 hq9 with h | h | ⟨b1', b4', t1, t4, q1, q4⟩
  · exact Or.inr h
  · exact Or.inl h
  · exfalso
    have u1 : MTw H (f ∘ g) b1' 10 :=
      MTw.uncomp (f := f ∘ g) (mRot ∘ mRot ∘ mRot) (z := 7) (by decide) (by decide) (by decide) t1
    have u4 : MTw H (f ∘ g) b4' 8 :=
      MTw.uncomp (f := f ∘ g) (mRot ∘ mRot ∘ mRot) (z := 10) (by decide) (by decide) (by decide) t4
    obtain ⟨v8, v10, a⟩ := hg 8 10 (by decide) (by decide) (by decide)
    exact C.tf _ _ _ q4
      (W28 C.tf C.cn C.D C.hi C.max (g 8) (g 10) v8 v10 a f hf b4' b1' (h8 b4' u4) (h10 b1' u1)) q1

/-- **A34** ([LPR 4.34]): `q ∼ a, u` ⇒ `q` is a twin of a red vertex -/
theorem A34 (ha : H.Adj q (f (3 * i - 1 + 0))) (hu : H.Adj q (f (3 * i - 1 + 3))) :
    ∃ r, r < i ∧ VTw H i μ ν f q r := by
  have hi := C.hi
  -- (1)
  have h1 : ∀ j, j + 2 ≤ i → H.Adj q (f (j + i)) ∨ H.Adj q (f (j + 2 * i)) := by
    intro j hj
    exact G9pair C hf (MV_R hi (μ := μ) (ν := ν) hj) ha hu
      (fun β hβ => A33B C hf hj (hβ.adj (p := 1) (by decide) (by decide))
        (hβ.adj (p := 10) (by decide) (by decide)))
      (fun β hβ => A33R C hf hj (hβ.adj (p := 2) (by decide) (by decide))
        (hβ.adj (p := 8) (by decide) (by decide)))
  -- (2)
  have h2 : ν = false → H.Adj q (f (2 * i - 1)) := by
    intro hν
    have hg : MV i μ ν (mtab [3 * i - 1 + 4, i, 2 * i - 1, 3 * i - 1 + 3, 3 * i - 1 + 6,
        3 * i - 1 + 5, 3 * i - 1 + 2, 3 * i - 1 + 0, 2 * i, 3 * i - 1 + 1, i - 1]) := by mvtab
    by_contra hn
    obtain ⟨-, t, -, t2, t4, t8⟩ := G11 C.tf C.cn C.D (hg.rot.rot.refl.toM hf) (q := q) hu ha hn
    refine C.noGov hf (t := t) (p1 := 2 * i - 1) (p2 := 3 * i - 1 + 5) (p3 := 3 * i - 1 + 2)
      (VVal.mkν hν (by omega) (by omega)) (by vval) (by vval) t2 t4 t8 fun z hz z1 z2 z3 => ?_
    have := cw_blue hz z3 z2
    rw [VA_GG (by omega) (by omega)] at z1
    omega
  -- (3)
  have hna : ∀ r, r < i → ¬ H.Adj q (f r) := fun r hr h =>
    C.tf _ _ _ ha (hf _ _ (by vval) (by vval) (by vadj)) h
  classical
  obtain ⟨r, hr, hmin, hG⟩ : ∃ r, r < i ∧
      (∀ j, j < r → ¬ (VVal i μ ν (j + i) ∧ H.Adj q (f (j + i)))) ∧
      (∀ t, r + i ≤ t → t < 2 * i → VVal i μ ν t → H.Adj q (f t)) := by
    by_cases hex : ∃ j, j < i ∧ VVal i μ ν (j + i) ∧ H.Adj q (f (j + i))
    · obtain ⟨hr, -, hrq⟩ := Nat.find_spec hex
      exact ⟨Nat.find hex, hr, fun j hj hP => Nat.find_min hex hj ⟨by omega, hP⟩,
        fun t ht ht' htv => V20a C.tf C.cn C.D hi hf ha hu (by omega) hrq ht ht' htv⟩
    · refine ⟨i - 1, by omega, fun j hj hP => hex ⟨j, by omega, hP⟩, fun t ht ht' htv => ?_⟩
      exfalso
      obtain rfl : t = 2 * i - 1 := by omega
      refine hex ⟨i - 1, by omega, ?_, ?_⟩
      · rwa [show i - 1 + i = 2 * i - 1 by omega]
      · rw [show i - 1 + i = 2 * i - 1 by omega]; exact h2 htv.g_nu
  refine ⟨r, hr, twG C hf (by omega) (by vval) (fun p hp hpv h => ?_) (fun _ => ⟨ha, hu⟩)
    (fun h _ => absurd h (by omega)) (fun h => absurd h (by omega))⟩
  rw [VA_GG (by omega) hp] at h
  by_cases hp2 : p < 2 * i
  · exact hG p (by omega) hp2 hpv
  · obtain ⟨j, rfl⟩ : ∃ j, p = j + 2 * i := ⟨p - 2 * i, by omega⟩
    rcases h1 j (by omega) with h' | h'
    · exact absurd ⟨VVal.mk (by omega) (by omega) (by omega), h'⟩ (hmin j (by omega))
    · exact h'

/-- **A35** ([LPR 4.35]): `q ∼ c, w` ⇒ `q` is a twin of a blue vertex -/
theorem A35 (hc : H.Adj q (f (3 * i - 1 + 2))) (hw : H.Adj q (f (3 * i - 1 + 5))) :
    ∃ β, 2 * i ≤ β ∧ β < 3 * i - 1 ∧ VTw H i μ ν f q β := by
  have hi := C.hi
  -- (1)
  have h1 : ∀ j, 1 ≤ j → j + 2 ≤ i → H.Adj q (f j) ∨ H.Adj q (f (i + j)) := by
    intro j hj1 hj2
    have hg := MV_B hi (μ := μ) (ν := ν) (j := 2 * i + j - 1) (by omega) (by omega)
    have k8 : ∀ β, MTw H (f ∘ mtab (ptab 2 i (2 * i + j - 1))) β 8 →
        VTw H i μ ν f β (2 * i + j - 1 + 1 - 2 * i) := by
      intro β hβ
      have b1 : H.Adj β (f (2 * i + j - 1)) := hβ.adj (p := 1) (by decide) (by decide)
      have b10 : H.Adj β (f (2 * i + j - 1 + 1 - i)) := hβ.adj (p := 10) (by decide) (by decide)
      have := A33G C hf (j := i + j - 1) (by omega) (by omega)
        (VVal.mk (by omega) (by omega) (by omega))
        (by rw [show i + j - 1 + 1 = 2 * i + j - 1 + 1 - i by omega]; exact b10)
        (by rw [show i + j - 1 + i = 2 * i + j - 1 by omega]; exact b1)
      rwa [show i + j - 1 + 1 - i = 2 * i + j - 1 + 1 - 2 * i by omega] at this
    have k10 : ∀ β, MTw H (f ∘ mtab (ptab 2 i (2 * i + j - 1))) β 10 →
        VTw H i μ ν f β (2 * i + j - 1 + 1 - i) := by
      intro β hβ
      have b2 : H.Adj β (f (2 * i + j - 1 + 1)) := hβ.adj (p := 2) (by decide) (by decide)
      have b8 : H.Adj β (f (2 * i + j - 1 + 1 - 2 * i)) := hβ.adj (p := 8) (by decide) (by decide)
      have := A33B C hf (r := j) (by omega)
        (by rwa [show 2 * i + j - 1 + 1 - 2 * i = j by omega] at b8)
        (by rwa [show 2 * i + j - 1 + 1 = j + 2 * i by omega] at b2)
      rwa [show j + i = 2 * i + j - 1 + 1 - i by omega] at this
    have := G9pair C hf hg hc hw k8 k10
    change H.Adj q (f (2 * i + j - 1 + 1 - 2 * i)) ∨ H.Adj q (f (2 * i + j - 1 + 1 - i)) at this
    rwa [show 2 * i + j - 1 + 1 - 2 * i = j by omega,
      show 2 * i + j - 1 + 1 - i = i + j by omega] at this
  -- the labelling `Γ(η)`, `η = 0 − i − 2i − (i − 1)`, with `k = 2, ε = −1`
  have hg : MV i μ ν (mtab [3 * i - 1 + 0, 0, i - 1, 3 * i - 1 + 5, 3 * i - 1 + 6, 3 * i - 1 + 1,
      3 * i - 1 + 4, 3 * i - 1 + 2, i, 3 * i - 1 + 3, 2 * i]) := by mvtab
  have hM := hg.rot.rot.refl.toM hf
  -- (2)
  have h2 : H.Adj q (f (i - 1)) := by
    by_contra hn
    obtain ⟨-, t, hqt, t2, t4, t8⟩ := G11 C.tf C.cn C.D hM (q := q) hw hc hn
    change H.Adj t (f (i - 1)) at t2
    change H.Adj t (f (3 * i - 1 + 1)) at t4
    change H.Adj t (f (3 * i - 1 + 4)) at t8
    have tR : ∀ s, s < i → H.Adj t (f s) := fun s hs =>
      V17a C.tf C.cn C.D hi hf t8 t4 (j := i - 1) (by omega) t2 (by omega)
    obtain ⟨z, hz, hgz⟩ := V25 C.tf C.cn C.D hi hf C.max t
    have z1 := hgz _ (by vval) t8
    have z2 := hgz _ (by vval) t4
    have z3 := hgz _ (by vval) t2
    have ez : z = 2 * i - 1 := by
      rcases nbrB hz (VA_symm z1) with h | rfl | rfl | rfl
      · rw [VA_GG (by omega) (by omega)] at z3; omega
      all_goals exact absurd z2 (by vnadj)
    subst ez
    have htw : VTw H i μ ν f t (2 * i - 1) := twG C hf (by omega) hz
      (fun p hp hpv h => tR p (by rw [VA_GG (by omega) hp] at h; omega))
      (fun h => absurd h (by omega)) (fun _ _ => ⟨t8, t4⟩) (fun h => absurd h (by omega))
    refine C.noGov (hf.rp hi htw) (t := q) (p1 := 3 * i - 1 + 2) (p2 := 3 * i - 1 + 5)
      (p3 := 2 * i - 1) (by vval) (by vval) hz (rpA hc (by omega)) (rpA hw (by omega)) (rpE hqt)
      fun z hz z1 z2 z3 => ?_
    have := cw_blue hz z1 z2
    rw [VA_GG (by omega) (by omega)] at z3
    omega
  -- (3)
  have hn0 : ¬ H.Adj q (f 0) := fun h0 => by
    refine C.noGov hf (t := q) (p1 := 0) (p2 := 3 * i - 1 + 5) (p3 := 3 * i - 1 + 2) (by vval)
      (by vval) (by vval) h0 hw hc fun z hz z1 z2 z3 => ?_
    have := cw_blue hz z3 z2
    rw [VA_GG (by omega) (by omega)] at z1
    omega
  have h3 : H.Adj q (f i) := by
    rcases G12 C.tf C.cn C.D hM (q := q) hw hc with h | h | ⟨a2', b0', ha2, hb0, hqa, hqb⟩
    · exact absurd h hn0
    · exact h
    · exfalso
      have o1 : H.Adj a2' (f (3 * i - 1 + 0)) := ha2.adj (p := 0) (by decide) (by decide)
      have o2 : H.Adj a2' (f i) := ha2.adj (p := 6) (by decide) (by decide)
      have o3 : H.Adj a2' (f (3 * i - 1 + 3)) := ha2.adj (p := 10) (by decide) (by decide)
      have t0 : VTw H i μ ν f a2' 0 := twG C hf (by omega) (by vval)
        (fun p hp hpv h => by
          rw [VA_GG (by omega) hp] at h
          exact V20a C.tf C.cn C.D hi hf o1 o3 (j := i) le_rfl o2 (by omega) (by omega) hpv)
        (fun _ => ⟨o1, o3⟩) (fun h _ => absurd h (by omega)) (fun h => absurd h (by omega))
      have p1 : H.Adj b0' (f 0) := hb0.adj (p := 3) (by decide) (by decide)
      have p2 : H.Adj b0' (f (2 * i)) := hb0.adj (p := 9) (by decide) (by decide)
      have ti := A33B C hf (r := 0) (by omega) p1 (by rw [Nat.zero_add]; exact p2)
      rw [Nat.zero_add] at ti
      exact C.tf _ _ _ hqa
        (W28 C.tf C.cn C.D hi C.max 0 i (by vval) (by vval) (by vadj) f hf a2' b0' t0 ti) hqb
  -- (4)
  classical
  have hex : ∃ s, s < i ∧ H.Adj q (f s) := ⟨i - 1, by omega, h2⟩
  obtain ⟨hs, hqs⟩ := Nat.find_spec hex
  have hs1 : 1 ≤ Nat.find hex := by
    by_contra h0
    have e : Nat.find hex = 0 := by omega
    rw [e] at hqs
    exact C.tf _ _ _ hqs (hf _ _ (by vval) (by vval) (by vadj)) h3
  refine ⟨Nat.find hex + 2 * i - 1, by omega, by omega,
    twG C hf (by omega) (by vval) (fun p hp hpv h => ?_) (fun h => absurd h (by omega))
      (fun _ h => absurd h (by omega)) (fun _ => ⟨hc, hw⟩)⟩
  rw [VA_GG (by omega) hp] at h
  by_cases hpi : p < i
  · exact V19a C.tf C.cn C.D hi hf hc hw hqs (by omega) hpi
  · by_cases hpi' : p = i
    · subst hpi'; exact h3
    · obtain ⟨j, rfl⟩ : ∃ j, p = i + j := ⟨p - i, by omega⟩
      rcases h1 j (by omega) (by omega) with h' | h'
      · exact absurd ⟨by omega, h'⟩ (Nat.find_min hex (show j < Nat.find hex by omega))
      · exact h'

/-- **A36** ([LPR 4.36]): `q ∼ b, v` ⇒ `q` is a twin of a green vertex (A34 for `Ω^{τ_0}` if
`ν = 0`, A35 for `Ω^{τ_1}` if `ν = 1`) -/
theorem A36 (hb : H.Adj q (f (3 * i - 1 + 4))) (hv : H.Adj q (f (3 * i - 1 + 1))) :
    ∃ g, i ≤ g ∧ g < 2 * i ∧ VVal i μ ν g ∧ VTw H i μ ν f q g := by
  have hi := C.hi
  cases ν with
  | false =>
    have hg := tau0_iso hi μ
    obtain ⟨r, hr, ht⟩ := A34 C (hf.comp hi hg) (q := q)
      (by rw [Function.comp_apply, tau0_T]; exact hb) (by rw [Function.comp_apply, tau0_T]; exact hv)
    have := VTw.uncomp hi hg (by vval) ht
    rw [tau0_G (by omega) (by omega)] at this
    exact ⟨_, by omega, by omega, VVal.mkν rfl (by omega) (by omega), this⟩
  | true =>
    have hg := tau1_iso hi μ
    obtain ⟨β, hβ1, hβ2, ht⟩ := A35 C (hf.comp hi hg) (q := q)
      (by rw [Function.comp_apply, tau1_T]; exact hb) (by rw [Function.comp_apply, tau1_T]; exact hv)
    have := VTw.uncomp hi hg (by vval) ht
    rw [tau1_G' (by omega) hβ2] at this
    exact ⟨_, by omega, by omega, VVal.mk (by omega) (by omega) (by omega), this⟩

/-! ### A37 -/

/-- A37 along one auxiliary path `g` with `a_0 ∈ N(q)`, `a_3 = x`: G10 (`k = 4`) and V23 give
`q ∼ a_2, a_4` -/
theorem A37_core {g : ℕ → ℕ} (hg : MV i μ ν g) {P1 P10 : ℕ} (e1 : g 1 = P1) (e10 : g 10 = P10)
    (e4 : g 4 = 3 * i - 1 + 6) (l1 : P1 < 3 * i - 1) (l10 : P10 < 3 * i - 1)
    (c : vcol i P1 ≠ vcol i P10) (hx : H.Adj q (f (3 * i - 1 + 6))) (h1 : H.Adj q (f P1)) :
    H.Adj q (f (g 3)) ∧ H.Adj q (f (g 5)) := by
  have v1 : VVal i μ ν (g 1) := (hg 1 0 (by decide) (by decide) (by decide)).1
  have v10 : VVal i μ ν (g 10) := (hg 10 2 (by decide) (by decide) (by decide)).1
  subst e1 e10
  have hx' : H.Adj q (f (g 4)) := by rw [e4]; exact hx
  rcases G10 C.tf C.cn C.D (hg.rot.rot.rot.rot.toM hf) (q := q) hx' h1 with ⟨h5, -, -, h3, -⟩ | h6
  · exact ⟨h3, h5⟩
  · exact (C.noX hf hx v1 v10 l1 l10 c h1 h6).elim

theorem A37R (hx : H.Adj q (f (3 * i - 1 + 6))) {p : ℕ} (hp : p < i) (hq : H.Adj q (f p)) :
    VTw H i μ ν f q (3 * i - 1 + 0) := by
  have hi := C.hi
  have hvw : H.Adj q (f (3 * i - 1 + 1)) ∧ H.Adj q (f (3 * i - 1 + 5)) := by
    by_cases h2 : p + 2 ≤ i
    · have := A37_core C hf (MV_R hi (μ := μ) (ν := ν) h2) (P1 := p) (P10 := p + 2 * i) rfl rfl
        rfl (by omega) (by omega) (by vcolne) hx hq
      exact ⟨this.2, this.1⟩
    · have := A37_core C hf (MV_R hi (μ := μ) (ν := ν) (j := p - 1) (by omega)).rot.refl
        (P1 := p - 1 + 1) (P10 := p - 1 + i) rfl rfl rfl (by omega) (by omega) (by vcolne) hx
        (by rwa [show p - 1 + 1 = p by omega])
      exact ⟨this.1, this.2⟩
  rcases A30 C hf (Or.inr (Or.inl hvw)) with h | h | h | ⟨-, h⟩
  · exact h
  · vex h hvw.1
  · vex h hvw.2
  · vex h hq

theorem A37G (hpG : ν = false ∨ 3 ≤ i) (hx : H.Adj q (f (3 * i - 1 + 6))) {p : ℕ} (hp1 : i ≤ p)
    (hp2 : p < 2 * i) (hpv : VVal i μ ν p) (hq : H.Adj q (f p)) :
    VTw H i μ ν f q (3 * i - 1 + 4) := by
  have hi := C.hi
  have huw : H.Adj q (f (3 * i - 1 + 3)) ∧ H.Adj q (f (3 * i - 1 + 5)) := by
    by_cases h2 : p + 2 ≤ 2 * i ∧ VVal i μ ν (p + 1)
    · have := A37_core C hf (MV_G hi hp1 h2.1 h2.2) (P1 := p) (P10 := p + 1 - i) rfl rfl
        rfl (by omega) (by omega) (by vcolne) hx hq
      exact ⟨this.1, this.2⟩
    · have hpi : i ≤ p - 1 := by
        by_contra hc
        apply h2
        refine ⟨by omega, ?_⟩
        rcases hpG with hν | h3
        · exact VVal.mkν hν (by omega) (by omega)
        · exact VVal.mk (by omega) (by omega) (by omega)
      have := A37_core C hf (MV_G hi (j := p - 1) hpi (by omega)
        (by rwa [show p - 1 + 1 = p by omega])).rot.refl
        (P1 := p - 1 + 1) (P10 := p - 1 + i) rfl rfl rfl (by omega) (by omega) (by vcolne) hx
        (by rwa [show p - 1 + 1 = p by omega])
      exact ⟨this.2, this.1⟩
  rcases A30 C hf (Or.inr (Or.inr huw)) with h | h | h | ⟨-, h⟩
  · vex h huw.1
  · exact h
  · vex h huw.2
  · vex h hq

theorem A37B (h3 : 3 ≤ i) (hx : H.Adj q (f (3 * i - 1 + 6))) {p : ℕ} (hp1 : 2 * i ≤ p)
    (hp2 : p < 3 * i - 1) (hq : H.Adj q (f p)) : VTw H i μ ν f q (3 * i - 1 + 2) := by
  have hi := C.hi
  have huv : H.Adj q (f (3 * i - 1 + 3)) ∧ H.Adj q (f (3 * i - 1 + 1)) := by
    by_cases h2 : p + 2 < 3 * i
    · have := A37_core C hf (MV_B hi (μ := μ) (ν := ν) hp1 h2) (P1 := p) (P10 := p + 1 - i) rfl
        rfl rfl (by omega) (by omega) (by vcolne) hx hq
      exact ⟨this.2, this.1⟩
    · have := A37_core C hf (MV_B hi (μ := μ) (ν := ν) (j := p - 1) (by omega)
        (by omega)).rot.refl (P1 := p - 1 + 1) (P10 := p - 1 + 1 - 2 * i) rfl rfl rfl (by omega)
        (by omega) (by vcolne) hx (by rwa [show p - 1 + 1 = p by omega])
      exact ⟨this.1, this.2⟩
  rcases A30 C hf (Or.inl huv) with h | h | h | ⟨-, h⟩
  · vex h huv.1
  · vex h huv.2
  · exact h
  · vex h hq

end Attach2

/-- A37, `i = 2`, blue (`p = 4`): via `ϱ` and A33 -/
theorem A37B2 {μ ν : Bool} (C : ACtx H 2 μ ν) {f : ℕ → V} (hf : VCopy H 2 μ ν f) {q : V}
    (hx : H.Adj q (f (3 * 2 - 1 + 6))) {p : ℕ} (hp1 : 2 * 2 ≤ p) (hp2 : p < 3 * 2 - 1)
    (hq : H.Adj q (f p)) : VTw H 2 μ ν f q (3 * 2 - 1 + 2) := by
  obtain rfl : p = 4 := by omega
  have hg := rho_iso ν μ
  have C' : ACtx H 2 ν μ := ⟨C.tf, C.cn, C.D, le_rfl,
    VMax.of_eq C.max (by cases μ <;> cases ν <;> rfl)⟩
  have := A33B C' (hf.comp le_rfl hg) (q := q) (r := 0) le_rfl hx hq
  have h' := VTw.uncomp (g := rho) (z := 0 + 2) le_rfl hg
    (VVal.mk (by norm_num) (by norm_num) (by norm_num)) this
  exact h'

section Attach3
variable {i : ℕ} {μ ν : Bool} (C : ACtx H i μ ν)
include C
variable {f : ℕ → V} (hf : VCopy H i μ ν f) {q : V}
include hf

theorem A37B' (hx : H.Adj q (f (3 * i - 1 + 6))) {p : ℕ} (hp1 : 2 * i ≤ p)
    (hp2 : p < 3 * i - 1) (hq : H.Adj q (f p)) : VTw H i μ ν f q (3 * i - 1 + 2) := by
  have hi := C.hi
  by_cases h3 : 3 ≤ i
  · exact A37B C hf h3 hx hp1 hp2 hq
  · obtain rfl : i = 2 := by omega
    exact A37B2 C hf hx hp1 hp2 hq

/-- A37, `i = 2`, `ν = 1`, green (`p = 2`): via `τ_1` -/
theorem A37G' (hx : H.Adj q (f (3 * i - 1 + 6))) {p : ℕ} (hp1 : i ≤ p) (hp2 : p < 2 * i)
    (hpv : VVal i μ ν p) (hq : H.Adj q (f p)) : VTw H i μ ν f q (3 * i - 1 + 4) := by
  have hi := C.hi
  by_cases hpG : ν = false ∨ 3 ≤ i
  · exact A37G C hf hpG hx hp1 hp2 hpv hq
  have h2 : i = 2 := by omega
  have hν : ν = true := by
    cases ν
    · exact absurd (Or.inl rfl) hpG
    · rfl
  subst hν
  have hp : p = 2 * i - 2 := by
    by_contra hc
    exact hpv.2.2 ⟨rfl, by omega⟩
  have hg := tau1_iso hi μ
  have := A37B' C (hf.comp hi hg) (q := q) (p := 2 * i)
    (by rw [Function.comp_apply, tau1_T]; exact hx) le_rfl (by omega)
    (by rw [Function.comp_apply, tau1_G' (by omega) (by omega),
      show 4 * i - 2 - 2 * i = p by omega]; exact hq)
  have := VTw.uncomp hi hg (by vval) this
  rw [tau1_T] at this
  exact this

end Attach3

end ZoomN3
