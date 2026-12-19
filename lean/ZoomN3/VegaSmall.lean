/-
No small traces: V22, V23, V24 ([LPR 4.22–4.24]; paper Lemmas A.23, A.24,
Corollary A.25).
-/
import ZoomN3.VegaGrow

namespace ZoomN3

variable {V : Type} {H : SimpleGraph V}

/-- a Grötzsch labelling inside a Vega copy (the eleven names as a list) -/
def mtab (l : List ℕ) (p : ℕ) : ℕ := l.getD p 0

/-- `Γ(π)`: a list of eleven Vega names whose twenty `M`-edges are Vega edges gives a copy of `M` -/
theorem VCopy.toM {i : ℕ} {μ ν : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f) (g : ℕ → ℕ)
    (he : ∀ e ∈ mE, VVal i μ ν (g e.1) ∧ VVal i μ ν (g e.2) ∧ VA i (g e.1) (g e.2)) :
    MHom H (f ∘ g) := fun e h => let ⟨a, b, c⟩ := he e h; hf _ _ a b c

set_option hygiene false in
/-- discharge the hypothesis of `VCopy.toM` for an explicit `mtab` -/
macro "mtoM" : tactic => `(tactic| (
  intro e he
  simp only [mE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [mtab, List.getD_cons_succ, List.getD_cons_zero] <;>
  refine ⟨?_, ?_, ?_⟩ <;>
  first | vval | (apply VVal.mkν (by assumption) <;> omega) | vadj))

/-- an edge of a Vega copy, after evaluating `mtab` -/
macro "medge" hf:term : tactic => `(tactic| (
  try simp only [Function.comp_apply, mtab, List.getD_cons_succ, List.getD_cons_zero]
  refine $hf _ _ ?_ ?_ ?_
  · first | vval | (apply VVal.mkν (by assumption) <;> omega)
  · first | vval | (apply VVal.mkν (by assumption) <;> omega)
  · vadj))

theorem VMax.of_eq {i i' : ℕ} {μ ν μ' ν' : Bool} (h : VMax H i μ ν)
    (he : vsize i' μ' ν' = vsize i μ ν) : VMax H i' μ' ν' :=
  fun a b c d e g => he ▸ h a b c d e g

section Small
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hcn hD

/-- **V22 (1)**: `i = 2`, (Max): no vertex is adjacent to `x, 1, 2`. -/
theorem V22_1 {μ ν : Bool} {f : ℕ → V} (hf : VCopy H 2 μ ν f) (hmax : VMax H 2 μ ν) {q : V}
    (hx : H.Adj q (f 11)) (h1 : H.Adj q (f 1)) (h2 : H.Adj q (f 2)) : False := by
  have hf' : VCopy H 2 ν μ (f ∘ rho) := hf.comp le_rfl (rho_iso ν μ)
  cases μ
  · obtain ⟨f', hf''⟩ := V21 htf hcn hD le_rfl hf' (q := q) h2 h1 (Or.inl hx)
    have := hmax _ _ _ _ (by norm_num) hf''
    cases ν <;> simp [vsize] at this
  · obtain ⟨f', hf''⟩ := V18 htf hcn hD le_rfl hf' (q := q) (Or.inr ⟨h2, h1, hx⟩)
    have := hmax _ _ _ _ le_rfl hf''
    cases ν <;> simp [vsize] at this

/-- **V22 (2)**: `i = 2`, `ν = 0`, (Max): if some vertex is adjacent to `x, 3, 4`, then `μ = 0`. -/
theorem V22_2 {μ : Bool} {f : ℕ → V} (hf : VCopy H 2 μ false f) (hmax : VMax H 2 μ false) {q : V}
    (hx : H.Adj q (f 11)) (h3 : H.Adj q (f 3)) (h4 : H.Adj q (f 4)) : μ = false := by
  cases μ
  · rfl
  exfalso
  have hf' : VCopy H 2 false true (f ∘ rho) := hf.comp le_rfl (rho_iso false true)
  have hf'' : VCopy H 2 false true ((f ∘ rho) ∘ sig 2 ∘ tau1 2) :=
    (hf'.comp le_rfl (sig_iso le_rfl true)).comp le_rfl (tau1_iso le_rfl false)
  exact V22_1 htf hcn hD hf'' (hmax.of_eq (by simp [vsize])) (q := q) h3 hx h4


/-- **V23, Step 1, Case I** (`i ≥ 3`; no (Max)): if `i ≤ m`, `m + 1 ≤ 2i − 2`, `q ∼ x` and `q ∼ m`
or `q ∼ m + 1`, then `q ∼ u, w`. Grötzsch graph `Γ(π_m)`, three labellings. -/
theorem V23_I {i : ℕ} (hi : 3 ≤ i) {μ ν : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f) {m : ℕ}
    (hm : i ≤ m) (hm' : m + 1 ≤ 2 * i - 2) {q : V} (hx : H.Adj q (f (3 * i - 1 + 6)))
    (hg : H.Adj q (f m) ∨ H.Adj q (f (m + 1))) :
    H.Adj q (f (3 * i - 1 + 3)) ∧ H.Adj q (f (3 * i - 1 + 5)) := by
  -- `a'_k = a_{k−1}`
  have M1 := hf.toM (mtab [3 * i - 1 + 4, 3 * i - 1 + 5, m, m + 1, 3 * i - 1 + 3, 3 * i - 1 + 6,
    m + 1 - i, 3 * i - 1 + 2, 3 * i - 1 + 0, m + i, 3 * i - 1 + 1]) (by mtoM)
  -- `a'_k = a_{k−2}`
  have M2 := hf.toM (mtab [3 * i - 1 + 4, 3 * i - 1 + 6, 3 * i - 1 + 5, m, m + 1, 3 * i - 1 + 3,
    3 * i - 1 + 1, m + 1 - i, 3 * i - 1 + 2, 3 * i - 1 + 0, m + i]) (by mtoM)
  -- `a'_k = a_{k+2}`
  have M3 := hf.toM (mtab [3 * i - 1 + 4, 3 * i - 1 + 3, 3 * i - 1 + 6, 3 * i - 1 + 5, m, m + 1,
    m + i, 3 * i - 1 + 1, m + 1 - i, 3 * i - 1 + 2, 3 * i - 1 + 0]) (by mtoM)
  -- `m + 1 + i ∈ Ext(a_0)`, `m − i ∈ Ext(a_1)`
  have e0 : H.Adj (f (m + 1 + i)) (f (3 * i - 1 + 5)) ∧ H.Adj (f (m + 1 + i)) (f (m + 1)) ∧
      H.Adj (f (m + 1 + i)) (f (3 * i - 1 + 2)) := ⟨by vedge hf, by vedge hf, by vedge hf⟩
  have e1 : H.Adj (f (m - i)) (f m) ∧ H.Adj (f (m - i)) (f (3 * i - 1 + 3)) ∧
      H.Adj (f (m - i)) (f (3 * i - 1 + 0)) := ⟨by vedge hf, by vedge hf, by vedge hf⟩
  -- `a_2` and `a_4` are reliable
  have r2 : ¬ (H.Adj q (f (m + 1)) ∧ H.Adj q (f (3 * i - 1 + 6)) ∧ H.Adj q (f (m + i))) :=
    fun h => G13 htf hcn hD M1 (t1 := f (m + 1 + i)) (t2 := f (m - i)) (t3 := q) e0 e1 h
  have r4 : ¬ (H.Adj q (f (3 * i - 1 + 6)) ∧ H.Adj q (f m) ∧ H.Adj q (f (m + 1 - i))) :=
    fun h => G13 htf hcn hD M2 (t1 := q) (t2 := f (m + 1 + i)) (t3 := f (m - i)) h e0 e1
  rcases hg with h0 | h1
  · rcases G10 htf hcn hD M1 (q := q) hx h0 with ⟨-, -, -, hu, -⟩ | h
    · refine ⟨hu, ?_⟩
      rcases G10 htf hcn hD M1 (q := q) hx h0 with ⟨hw, -⟩ | h
      · exact hw
      · exact absurd ⟨hx, h0, h⟩ r4
    · exact absurd ⟨hx, h0, h⟩ r4
  · rcases G10 htf hcn hD M3 (q := q) h1 hx with ⟨hu, -, hw, -⟩ | h
    · exact ⟨hu, hw⟩
    · exact absurd ⟨h1, hx, h⟩ r2

/-- **V23, Step 1, Case II**: `ν = 0`, (Max): no vertex is adjacent to `x`, `2i − 1` and a blue
vertex. -/
theorem V23_II {i : ℕ} (hi : 2 ≤ i) {μ : Bool} {f : ℕ → V} (hf : VCopy H i μ false f)
    (hmax : VMax H i μ false) {q : V} (hx : H.Adj q (f (3 * i - 1 + 6)))
    (hg : H.Adj q (f (2 * i - 1))) {β : ℕ} (hβ : 2 * i ≤ β) (hβ' : β < 3 * i - 1)
    (hb : H.Adj q (f β)) : False := by
  have hν : (false : Bool) = false := rfl
  -- `Γ(ω)`, `ω = i − β − (i−1) − (2i−1)`: `a_3 = x` is reliable, so `μ = 1`
  have hμ : μ = true := by
    by_contra hμ
    simp only [Bool.not_eq_true] at hμ
    subst hμ
    have M := hf.toM (mtab [3 * i - 1 + 4, i, 2 * i - 1, 3 * i - 1 + 3, 3 * i - 1 + 6,
      3 * i - 1 + 5, 3 * i - 1 + 2, 3 * i - 1 + 0, β, 3 * i - 1 + 1, i - 1]) (by mtoM)
    have hy : VVal i false false (3 * i - 1 + 7) := VVal.mkμ rfl (by omega) (by omega)
    exact G13 htf hcn hD M (t1 := f 0) (t2 := q) (t3 := f (3 * i - 1 + 7))
      ⟨by medge hf, by medge hf, by medge hf⟩ ⟨hg, hx, hb⟩
      (by
        simp only [Function.comp_apply, mtab, List.getD_cons_succ, List.getD_cons_zero]
        exact ⟨hf _ _ hy (by vval) (by vadj), hf _ _ hy (by vval) (by vadj),
          hf _ _ hy (by vval) (by vadj)⟩)
  subst hμ
  rcases Nat.lt_or_ge i 3 with h2 | hi3
  · -- `i = 2`: `β = 4`, V22 (2)
    have e : i = 2 := by omega
    subst e
    have : β = 4 := by omega
    subst this
    exact absurd (V22_2 htf hcn hD hf hmax hx hg hb) (by decide)
  -- `Γ(ϖ)`, `ϖ = i − 2i − 1 − (2i−1)`, reflected (`k ↦ 2 − k`) for G14 and rotated for G10
  have MR := hf.toM (mtab [3 * i - 1 + 4, 3 * i - 1 + 3, 2 * i - 1, i, 3 * i - 1 + 5,
    3 * i - 1 + 6, 2 * i, 3 * i - 1 + 0, 3 * i - 1 + 2, 1, 3 * i - 1 + 1]) (by mtoM)
  have M2 := hf.toM (mtab [3 * i - 1 + 4, 3 * i - 1 + 3, 3 * i - 1 + 6, 3 * i - 1 + 5, i,
    2 * i - 1, 2 * i, 3 * i - 1 + 1, 1, 3 * i - 1 + 2, 3 * i - 1 + 0]) (by mtoM)
  have ta : MTw H (f ∘ mtab [3 * i - 1 + 4, 3 * i - 1 + 3, 2 * i - 1, i, 3 * i - 1 + 5,
      3 * i - 1 + 6, 2 * i, 3 * i - 1 + 0, 3 * i - 1 + 2, 1, 3 * i - 1 + 1]) (f (i + 1)) 2 :=
    NG.tw_of_sup MR.ng htf (show (2 : ℕ) < 11 by decide) fun p hp h => by
      have : p = 0 ∨ p = 9 ∨ p = 10 :=
        (by decide : ∀ p, p < 11 → mA 2 p = true → p = 0 ∨ p = 9 ∨ p = 10) p hp h
      rcases this with rfl | rfl | rfl <;> medge hf
  have r2 : ¬ (H.Adj q (f (2 * i - 1)) ∧ H.Adj q (f (3 * i - 1 + 6)) ∧ H.Adj q (f (2 * i))) :=
    fun h => G14 htf hcn hD MR ta (t' := f (2 * i + 1)) (q := f 2) (t0 := q)
      ⟨by medge hf, by medge hf, by medge hf⟩ ⟨by medge hf, by medge hf, by medge hf⟩ h
  rcases G10 htf hcn hD M2 (q := q) hg hx with ⟨-, -, hw, -⟩ | h
  · exact htf _ _ _ hw (by medge hf) hb
  · exact r2 ⟨hg, hx, h⟩

/-- **V23, Step 1**: (Max); if `q ∼ x` and `q` has a green neighbour in `Ω`, then `q` has no red
and no blue neighbour in `Ω`. -/
theorem V23_step1 {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f)
    (hmax : VMax H i μ ν) {q : V} (hx : H.Adj q (f (3 * i - 1 + 6))) {g : ℕ} (hg1 : i ≤ g)
    (hg2 : g < 2 * i) (hgv : VVal i μ ν g) (hq : H.Adj q (f g)) :
    (∀ r, r < i → ¬ H.Adj q (f r)) ∧ (∀ β, 2 * i ≤ β → β < 3 * i - 1 → ¬ H.Adj q (f β)) := by
  by_cases hgl : g ≤ 2 * i - 2
  · rcases Nat.lt_or_ge i 3 with h2 | hi3
    · -- `i = 2`, `g = 2`
      have e : i = 2 := by omega
      subst e
      have : g = 2 := by omega
      subst this
      refine ⟨fun r hr hqr => ?_, fun β hβ hβ' hqb => ?_⟩
      · have : r = 0 ∨ r = 1 := by omega
        rcases this with rfl | rfl
        · exact htf _ _ _ hq (by vedge hf) hqr
        · exact V22_1 htf hcn hD hf hmax hx hqr hq
      · have : β = 4 := by omega
        subst this
        exact htf _ _ _ hq (by vedge hf) hqb
    · have huw : H.Adj q (f (3 * i - 1 + 3)) ∧ H.Adj q (f (3 * i - 1 + 5)) := by
        by_cases hg' : g + 1 ≤ 2 * i - 2
        · exact V23_I htf hcn hD hi3 hf hg1 hg' hx (Or.inl hq)
        · refine V23_I htf hcn hD hi3 hf (m := g - 1) (by omega) (by omega) hx (Or.inr ?_)
          rw [show g - 1 + 1 = g by omega]; exact hq
      refine ⟨fun r hr hqr => htf _ _ _ huw.1 (by vedge hf) hqr,
        fun β hβ hβ' hqb => htf _ _ _ huw.2 (by vedge hf) hqb⟩
  · -- `g = 2i − 1`, so `ν = 0`
    have hg : g = 2 * i - 1 := by omega
    subst hg
    cases ν
    · refine ⟨fun r hr hqr => htf _ _ _ hq ?_ hqr,
        fun β hβ hβ' hqb => V23_II htf hcn hD hi hf hmax hx hq hβ hβ' hqb⟩
      exact hf _ _ hgv (by vval) (by vadj)
    · exact absurd ⟨rfl, rfl⟩ hgv.2.2

/-- **V23** for `x`: (Max); no vertex is adjacent to `x` and a red and a blue vertex of `Ω`. -/
theorem V23_RB {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f)
    (hmax : VMax H i μ ν) {q : V} (hx : H.Adj q (f (3 * i - 1 + 6))) {r β : ℕ} (hr : r < i)
    (hβ : 2 * i ≤ β) (hβ' : β < 3 * i - 1) (hqr : H.Adj q (f r)) (hqb : H.Adj q (f β)) : False := by
  cases ν
  · -- `τ_0`: `r ↦ 2i − 1 − r` (green), `β ↦ 5i − 2 − β` (blue)
    have hf' := hf.comp hi (tau0_iso hi μ)
    have x' : H.Adj q ((f ∘ tau0 i) (3 * i - 1 + 6)) := by
      simp only [Function.comp, tau0, vmap_T, tab0]; exact hx
    have g' : H.Adj q ((f ∘ tau0 i) (2 * i - 1 - r)) := by
      simp only [Function.comp, tau0]
      rw [vmap_G _ _ (by omega), if_pos (by omega), show 2 * i - 1 - (2 * i - 1 - r) = r by omega]
      exact hqr
    have b' : H.Adj q ((f ∘ tau0 i) (5 * i - 2 - β)) := by
      simp only [Function.comp, tau0]
      rw [vmap_G _ _ (by omega), if_neg (by omega), show 5 * i - 2 - (5 * i - 2 - β) = β by omega]
      exact hqb
    exact (V23_step1 htf hcn hD hi hf' hmax x' (by omega) (by omega)
      (VVal.mkν rfl (by omega) (by omega)) g').2 _ (by omega) (by omega) b'
  · -- `τ_1`: `β ↦ 4i − 2 − β` (green), `r ↦ i − 1 − r` (red)
    have hf' := hf.comp hi (tau1_iso hi μ)
    have x' : H.Adj q ((f ∘ tau1 i) (3 * i - 1 + 6)) := by
      simp only [Function.comp, tau1, vmap_T, tab1]; exact hx
    have g' : H.Adj q ((f ∘ tau1 i) (4 * i - 2 - β)) := by
      simp only [Function.comp, tau1]
      rw [vmap_G _ _ (by omega), if_neg (by omega), show 4 * i - 2 - (4 * i - 2 - β) = β by omega]
      exact hqb
    have r' : H.Adj q ((f ∘ tau1 i) (i - 1 - r)) := by
      simp only [Function.comp, tau1]
      rw [vmap_G _ _ (by omega), if_pos (by omega), show i - 1 - (i - 1 - r) = r by omega]
      exact hqr
    exact (V23_step1 htf hcn hD hi hf' hmax x' (by omega) (by omega)
      (VVal.mk (by omega) (by omega) (by omega)) g').1 _ (by omega) r'

/-- the colour of a name of `Γ`: `0` red, `1` green, `2` blue -/
def vcol (i p : ℕ) : ℕ := if p < i then 0 else if p < 2 * i then 1 else 2

/-- **V23** (no small traces; [LPR 4.23]): (Max); no vertex is adjacent to `x` (or to `y`, if
`μ = 0`) and to two vertices of `Γ` of different colours. -/
theorem V23 {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f)
    (hmax : VMax H i μ ν) {q : V}
    (hxy : H.Adj q (f (3 * i - 1 + 6)) ∨ (μ = false ∧ H.Adj q (f (3 * i - 1 + 7))))
    {p p' : ℕ} (hp : VVal i μ ν p) (hp' : VVal i μ ν p') (hl : p < 3 * i - 1) (hl' : p' < 3 * i - 1)
    (hc : vcol i p ≠ vcol i p') (hq : H.Adj q (f p)) (hq' : H.Adj q (f p')) : False := by
  -- reduce `y` to `x` by `σ`
  wlog hx : H.Adj q (f (3 * i - 1 + 6)) generalizing f
  · rcases hxy with h | ⟨hμ, hy⟩
    · exact hx h
    subst hμ
    have hf' := hf.comp hi (sig_iso hi ν)
    have e : ∀ t, t < 3 * i - 1 → (f ∘ sig i) t = f t := fun t ht => by
      simp only [Function.comp, sig, vmap_G _ _ ht, id]
    refine this hf' (Or.inl ?_) (by rw [e p hl]; exact hq) (by rw [e p' hl']; exact hq') ?_
    · simp only [Function.comp, sig, vmap_T, tabS]; exact hy
    · simp only [Function.comp, sig, vmap_T, tabS]; exact hy
  unfold vcol at hc
  by_cases g1 : i ≤ p ∧ p < 2 * i
  · have := V23_step1 htf hcn hD hi hf hmax hx g1.1 g1.2 hp hq
    by_cases h : p' < i
    · exact this.1 p' h hq'
    · exact this.2 p' (by split_ifs at hc <;> omega) hl' hq'
  by_cases g2 : i ≤ p' ∧ p' < 2 * i
  · have := V23_step1 htf hcn hD hi hf hmax hx g2.1 g2.2 hp' hq'
    by_cases h : p < i
    · exact this.1 p h hq
    · exact this.2 p (by split_ifs at hc <;> omega) hl hq
  by_cases h : p < i
  · exact V23_RB htf hcn hD hi hf hmax hx h (by split_ifs at hc <;> omega) hl' hq hq'
  · exact V23_RB htf hcn hD hi hf hmax hx (r := p') (by split_ifs at hc <;> omega) (by omega) hl
      hq' hq

end Small

end ZoomN3
