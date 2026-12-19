/-
Enlargements of Vega copies: (Max), V18, V21 ([LPR 4.18, 4.21]; paper
Lemmas A.21, A.22).
-/
import ZoomN3.VegaAut

namespace ZoomN3

/-- number of vertices of `Υ_i^{μν}` -/
def vsize (i : ℕ) (μ ν : Bool) : ℕ := 3 * i + 7 - μ.toNat - ν.toNat

variable {V : Type} {H : SimpleGraph V}

/-- (Max): no copy of a Vega graph with more vertices -/
def VMax (H : SimpleGraph V) (i : ℕ) (μ ν : Bool) : Prop :=
  ∀ i' μ' ν' (f' : ℕ → V), 2 ≤ i' → VCopy H i' μ' ν' f' → vsize i' μ' ν' ≤ vsize i μ ν

theorem VCopy.comp {i : ℕ} (hi : 2 ≤ i) {μ ν μ' ν' : Bool} {f : ℕ → V} {g : ℕ → ℕ}
    (hf : VCopy H i μ' ν' f) (hg : NG.Iso (vNG i μ ν hi) (vNG i μ' ν' hi) g) :
    VCopy H i μ ν (f ∘ g) :=
  NG.Hom.comp (G := vNG i μ ν hi) (G' := vNG i μ' ν' hi) hf hg

theorem VTw.comp {i : ℕ} (hi : 2 ≤ i) {μ ν μ' ν' : Bool} {f : ℕ → V} {g : ℕ → ℕ} {x : V} {z : ℕ}
    (hg : NG.Iso (vNG i μ ν hi) (vNG i μ' ν' hi) g) (hz : VVal i μ ν z)
    (h : VTw H i μ' ν' f x (g z)) : VTw H i μ ν (f ∘ g) x z :=
  NG.Tw.comp (G := vNG i μ ν hi) (G' := vNG i μ' ν' hi) hg hz h

theorem VTw.uncomp {i : ℕ} (hi : 2 ≤ i) {μ ν μ' ν' : Bool} {f : ℕ → V} {g : ℕ → ℕ} {x : V}
    {z : ℕ} (hg : NG.Iso (vNG i μ ν hi) (vNG i μ' ν' hi) g) (hz : VVal i μ ν z)
    (h : VTw H i μ ν (f ∘ g) x z) : VTw H i μ' ν' f x (g z) :=
  NG.Tw.uncomp (G := vNG i μ ν hi) (G' := vNG i μ' ν' hi) hg hz h

/-! ### Building copies from a `Γ` part and an outer part -/

/-- the map with `fG` on `Γ` and `fT` on the outer names -/
def vbuild (i : ℕ) (fG fT : ℕ → V) (p : ℕ) : V :=
  if p < 3 * i - 1 then fG p else fT (p - (3 * i - 1))

theorem vbuild_G {i p : ℕ} (fG fT : ℕ → V) (hp : p < 3 * i - 1) : vbuild i fG fT p = fG p := by
  simp [vbuild, hp]

theorem vbuild_T (i k : ℕ) (fG fT : ℕ → V) : vbuild i fG fT (3 * i - 1 + k) = fT k := by
  simp [vbuild]

theorem VCopy.build {i : ℕ} {μ ν : Bool} {fG fT : ℕ → V}
    (hGG : ∀ p r, p < 3 * i - 1 → r < 3 * i - 1 → VVal i μ ν p → VVal i μ ν r → VA i p r →
      H.Adj (fG p) (fG r))
    (hGT : ∀ p k, p < 3 * i - 1 → k < 8 → VVal i μ ν p → VVal i μ ν (3 * i - 1 + k) →
      VA i p (3 * i - 1 + k) → H.Adj (fG p) (fT k))
    (hTT : ∀ a b, a < 8 → b < 8 → VVal i μ ν (3 * i - 1 + a) → VVal i μ ν (3 * i - 1 + b) →
      VA i (3 * i - 1 + a) (3 * i - 1 + b) → H.Adj (fT a) (fT b)) :
    VCopy H i μ ν (vbuild i fG fT) := by
  intro p r hp hr hpr
  rcases VVal_cases hp with hp' | ⟨a, ha, rfl⟩ <;> rcases VVal_cases hr with hr' | ⟨b, hb, rfl⟩
  · rw [vbuild_G _ _ hp', vbuild_G _ _ hr']; exact hGG p r hp' hr' hp hr hpr
  · rw [vbuild_G _ _ hp', vbuild_T]; exact hGT p b hp' hb hp hr hpr
  · rw [vbuild_T, vbuild_G _ _ hr']; exact (hGT r a hr' ha hr hp (VA_symm hpr)).symm
  · rw [vbuild_T, vbuild_T]; exact hTT a b ha hb hp hr hpr

/-- the outer–outer edges from a table `t` of the old outer names -/
theorem hTT_of_tab {i i' : ℕ} (hi : 1 ≤ i) {μ ν μ' ν' : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f)
    (t : ℕ → ℕ)
    (ht : ∀ a, a < 8 → ∀ b, b < 8 → topAdj a b = true → topAdj (t a) (t b) = true)
    (ht8 : ∀ a, a < 8 → t a < 8) (hty : ∀ a, a < 8 → t a = 7 → a = 7) (hμ : μ = true → μ' = true) :
    ∀ a b, a < 8 → b < 8 → VVal i' μ' ν' (3 * i' - 1 + a) → VVal i' μ' ν' (3 * i' - 1 + b) →
      VA i' (3 * i' - 1 + a) (3 * i' - 1 + b) → H.Adj (f (3 * i - 1 + t a)) (f (3 * i - 1 + t b)) := by
  intro a b ha hb hva hvb hab
  rw [VA_TT a b ha hb] at hab
  have hv : ∀ c, c < 8 → VVal i' μ' ν' (3 * i' - 1 + c) → VVal i μ ν (3 * i - 1 + t c) := by
    intro c hc hvc
    refine ⟨by have := ht8 c hc; omega, fun h => ?_, fun h => by omega⟩
    have h7 : t c = 7 := by omega
    have := hty c hc h7
    subst this
    exact hvc.2.1 ⟨hμ h.1, rfl⟩
  exact hf _ _ (hv a ha hva) (hv b hb hvb)
    ((VA_TT _ _ (ht8 a ha) (ht8 b hb)).mpr (ht a ha b hb hab))

section Grow
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
variable {i : ℕ} (hi : 2 ≤ i)
include htf hcn hD hi

/-- **V18**, first case: `ν = 1`, `q ∼ b, v, i − 1` ⇒ a copy of `Υ_i^{μ0}`. -/
theorem V18a {μ : Bool} {f : ℕ → V} (hf : VCopy H i μ true f) {q : V}
    (hb : H.Adj q (f (3 * i - 1 + 4))) (hv : H.Adj q (f (3 * i - 1 + 1)))
    (hr : H.Adj q (f (i - 1))) : VCopy H i μ false (Function.update f (2 * i - 1) q) := by
  have hR : ∀ t, t < i → H.Adj q (f t) := fun t ht =>
    V17a htf hcn hD hi hf hb hv (by omega) hr (by omega)
  have key : ∀ r, VVal i μ false r → r ≠ 2 * i - 1 → VA i (2 * i - 1) r → H.Adj q (f r) := by
    intro r hrv hne h
    rw [VA_G (by omega)] at h
    have : r < i ∨ r = 3 * i - 1 + 4 ∨ r = 3 * i - 1 + 1 := by omega
    rcases this with h | rfl | rfl
    · exact hR r h
    · exact hb
    · exact hv
  have val : ∀ r, VVal i μ false r → r ≠ 2 * i - 1 → VVal i μ true r :=
    fun r h hne => ⟨h.1, h.2.1, fun h' => hne h'.2⟩
  intro p r hp hr hpr
  by_cases h1 : p = 2 * i - 1
  · subst h1
    have hne : r ≠ 2 * i - 1 := fun e => VA_irrefl i _ (e ▸ hpr)
    rw [Function.update_self, Function.update_of_ne hne]
    exact key r hr hne hpr
  by_cases h2 : r = 2 * i - 1
  · subst h2
    rw [Function.update_self, Function.update_of_ne h1]
    exact (key p hp h1 (VA_symm hpr)).symm
  rw [Function.update_of_ne h1, Function.update_of_ne h2]
  exact hf p r (val p hp h1) (val r hr h2) hpr

/-- **V18**: `ν = 1`, `q ∼ b, v, i − 1` or `q ∼ c, w, 0` ⇒ `H` contains a copy of `Υ_i^{μ0}`. -/
theorem V18 {μ : Bool} {f : ℕ → V} (hf : VCopy H i μ true f) {q : V}
    (h : (H.Adj q (f (3 * i - 1 + 4)) ∧ H.Adj q (f (3 * i - 1 + 1)) ∧ H.Adj q (f (i - 1))) ∨
      (H.Adj q (f (3 * i - 1 + 2)) ∧ H.Adj q (f (3 * i - 1 + 5)) ∧ H.Adj q (f 0))) :
    ∃ f', VCopy H i μ false f' := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨_, V18a htf hcn hD hi hf h1 h2 h3⟩
  · have hf' := hf.comp hi (tau1_iso hi μ)
    refine ⟨_, V18a htf hcn hD hi hf' (q := q) ?_ ?_ ?_⟩
    · simp only [Function.comp, tau1, vmap_T, tab1]; exact h1
    · simp only [Function.comp, tau1, vmap_T, tab1]; exact h2
    · simp only [Function.comp, tau1]
      rw [vmap_G _ _ (by omega), if_pos (le_refl _), Nat.sub_self]; exact h3

/-- outer table of the first map of V21: `a, u ↦ c, w`; `b, v ↦ a, u`; `c, w ↦ b, v` -/
def tabV21a : ℕ → ℕ
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 0 | 5 => 1 | k => k

/-- outer table of the second map of V21: `a, u ↦ b, v`; `b, v ↦ c, w`; `c, w ↦ a, u` -/
def tabV21b : ℕ → ℕ
  | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | k => k

/-- V21, Case 1 -/
theorem V21_case1 {μ : Bool} {f : ℕ → V} (hf : VCopy H i μ false f) {q z : V}
    (hc : H.Adj q (f (3 * i - 1 + 2))) (hw : H.Adj q (f (3 * i - 1 + 5)))
    (hR : ∀ t, t < i → H.Adj q (f t))
    (zc : H.Adj z (f (3 * i - 1 + 2))) (zw : H.Adj z (f (3 * i - 1 + 5)))
    (hG : ∀ t, i ≤ t → t < 2 * i → H.Adj z (f t)) : ∃ f', VCopy H (i + 1) μ true f' := by
  let g1 : ℕ → ℕ := fun m => if m ≤ i - 1 then m + 2 * i - 1 else if m ≤ 2 * i then m - i - 1
    else m - i - 2
  refine ⟨vbuild (i + 1) (fun p => if p = 0 then q else if p = i then z else f (g1 p))
    (fun k => f (3 * i - 1 + tabV21a k)), VCopy.build ?_ ?_ ?_⟩
  · intro p r hp hr hvp hvr hpr
    have hp2 : p ≠ 2 * (i + 1) - 1 := fun h => hvp.2.2 ⟨rfl, h⟩
    have hr2 : r ≠ 2 * (i + 1) - 1 := fun h => hvr.2.2 ⟨rfl, h⟩
    rw [VA_GG hp hr] at hpr
    by_cases a0 : p = 0
    · subst a0
      rw [if_pos rfl, if_neg (by omega : r ≠ 0), if_neg (by omega : r ≠ i)]
      exact hR _ (by simp only [g1]; split_ifs <;> omega)
    by_cases ai : p = i
    · subst ai
      rw [if_neg a0, if_pos rfl, if_neg (by omega : r ≠ 0), if_neg (by omega : r ≠ p)]
      exact hG _ (by simp only [g1]; split_ifs <;> omega) (by simp only [g1]; split_ifs <;> omega)
    by_cases b0 : r = 0
    · subst b0
      rw [if_pos rfl, if_neg a0, if_neg ai]
      exact (hR _ (by simp only [g1]; split_ifs <;> omega)).symm
    by_cases bi : r = i
    · subst bi
      rw [if_neg b0, if_pos rfl, if_neg a0, if_neg ai]
      exact (hG _ (by simp only [g1]; split_ifs <;> omega)
        (by simp only [g1]; split_ifs <;> omega)).symm
    rw [if_neg a0, if_neg ai, if_neg b0, if_neg bi]
    have cp : (p ≤ i - 1 ∧ g1 p = p + 2 * i - 1) ∨ (i + 1 ≤ p ∧ p ≤ 2 * i ∧ g1 p = p - i - 1) ∨
        (2 * i + 2 ≤ p ∧ g1 p = p - i - 2) := by simp only [g1]; split_ifs <;> omega
    have cr : (r ≤ i - 1 ∧ g1 r = r + 2 * i - 1) ∨ (i + 1 ≤ r ∧ r ≤ 2 * i ∧ g1 r = r - i - 1) ∨
        (2 * i + 2 ≤ r ∧ g1 r = r - i - 2) := by simp only [g1]; split_ifs <;> omega
    generalize g1 p = gp at cp ⊢
    generalize g1 r = gr at cr ⊢
    refine hf _ _ (VVal.mkν rfl (by omega) (by omega)) (VVal.mkν rfl (by omega) (by omega)) ?_
    rw [VA_GG (by omega) (by omega)]
    omega
  · intro p k hp hk hvp hvk hpk
    have hp2 : p ≠ 2 * (i + 1) - 1 := fun h => hvp.2.2 ⟨rfl, h⟩
    rw [VA_GT hp] at hpk
    by_cases a0 : p = 0
    · subst a0
      rw [if_pos rfl]
      have : k = 0 ∨ k = 3 := by omega
      rcases this with rfl | rfl <;> simp only [tabV21a] <;> assumption
    by_cases ai : p = i
    · subst ai
      rw [if_neg a0, if_pos rfl]
      have : k = 0 ∨ k = 3 := by omega
      rcases this with rfl | rfl <;> simp only [tabV21a] <;> assumption
    rw [if_neg a0, if_neg ai]
    have hk7 : k ≠ 6 ∧ k ≠ 7 := by omega
    have cp : (p ≤ i - 1 ∧ g1 p = p + 2 * i - 1) ∨ (i + 1 ≤ p ∧ p ≤ 2 * i ∧ g1 p = p - i - 1) ∨
        (2 * i + 2 ≤ p ∧ g1 p = p - i - 2) := by simp only [g1]; split_ifs <;> omega
    generalize g1 p = gp at cp ⊢
    refine hf _ _ (VVal.mkν rfl (by omega) (by omega)) ?_ ?_
    · have : tabV21a k < 6 := by interval_cases k <;> simp only [tabV21a] <;> omega
      exact VVal.mk (by omega) (by omega) (by omega)
    · rw [VA_GT (by omega)]
      have : k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 1 ∨ k = 2 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [tabV21a] <;>
        (try simp only [true_or, or_true, true_and, and_true]) <;> omega
  · exact hTT_of_tab (by omega) hf tabV21a (by decide) (by decide) (by decide) id

/-- V21, Case 2 -/
theorem V21_case2 {μ : Bool} {f : ℕ → V} (hf : VCopy H i μ false f) {q z : V}
    (hc : H.Adj q (f (3 * i - 1 + 2))) (hw : H.Adj q (f (3 * i - 1 + 5)))
    (hR : ∀ t, t < i → H.Adj q (f t))
    (zb : H.Adj z (f (3 * i - 1 + 4))) (zv : H.Adj z (f (3 * i - 1 + 1))) (zq : H.Adj z q)
    (hB : ∀ t, 2 * i ≤ t → t < 3 * i - 1 → H.Adj z (f t)) : ∃ f', VCopy H (i + 1) μ true f' := by
  let g2 : ℕ → ℕ := fun m => if m ≤ i then m + i - 1 else if m ≤ 2 * i then m + i - 2
    else m - 2 * i - 2
  refine ⟨vbuild (i + 1) (fun p => if p = 0 then z else if p = i + 1 then q else f (g2 p))
    (fun k => f (3 * i - 1 + tabV21b k)), VCopy.build ?_ ?_ ?_⟩
  · intro p r hp hr hvp hvr hpr
    have hp2 : p ≠ 2 * (i + 1) - 1 := fun h => hvp.2.2 ⟨rfl, h⟩
    have hr2 : r ≠ 2 * (i + 1) - 1 := fun h => hvr.2.2 ⟨rfl, h⟩
    rw [VA_GG hp hr] at hpr
    by_cases a0 : p = 0
    · subst a0
      rw [if_pos rfl]
      by_cases b1 : r = i + 1
      · rw [if_neg (by omega), if_pos b1]; exact zq
      rw [if_neg (by omega : r ≠ 0), if_neg b1]
      exact hB _ (by simp only [g2]; split_ifs <;> omega) (by simp only [g2]; split_ifs <;> omega)
    by_cases ai : p = i + 1
    · subst ai
      rw [if_neg a0, if_pos rfl]
      by_cases b0 : r = 0
      · rw [if_pos b0]; exact zq.symm
      rw [if_neg b0, if_neg (by omega : r ≠ i + 1)]
      exact hR _ (by simp only [g2]; split_ifs <;> omega)
    by_cases b0 : r = 0
    · subst b0
      rw [if_pos rfl, if_neg a0, if_neg ai]
      exact (hB _ (by simp only [g2]; split_ifs <;> omega)
        (by simp only [g2]; split_ifs <;> omega)).symm
    by_cases bi : r = i + 1
    · subst bi
      rw [if_neg b0, if_pos rfl, if_neg a0, if_neg ai]
      exact (hR _ (by simp only [g2]; split_ifs <;> omega)).symm
    rw [if_neg a0, if_neg ai, if_neg b0, if_neg bi]
    have cp : (p ≤ i ∧ g2 p = p + i - 1) ∨ (i + 1 ≤ p ∧ p ≤ 2 * i ∧ g2 p = p + i - 2) ∨
        (2 * i + 1 ≤ p ∧ g2 p = p - 2 * i - 2) := by simp only [g2]; split_ifs <;> omega
    have cr : (r ≤ i ∧ g2 r = r + i - 1) ∨ (i + 1 ≤ r ∧ r ≤ 2 * i ∧ g2 r = r + i - 2) ∨
        (2 * i + 1 ≤ r ∧ g2 r = r - 2 * i - 2) := by simp only [g2]; split_ifs <;> omega
    generalize g2 p = gp at cp ⊢
    generalize g2 r = gr at cr ⊢
    refine hf _ _ (VVal.mkν rfl (by omega) (by omega)) (VVal.mkν rfl (by omega) (by omega)) ?_
    rw [VA_GG (by omega) (by omega)]
    omega
  · intro p k hp hk hvp hvk hpk
    have hp2 : p ≠ 2 * (i + 1) - 1 := fun h => hvp.2.2 ⟨rfl, h⟩
    rw [VA_GT hp] at hpk
    by_cases a0 : p = 0
    · subst a0
      rw [if_pos rfl]
      have : k = 0 ∨ k = 3 := by omega
      rcases this with rfl | rfl <;> simp only [tabV21b] <;> assumption
    by_cases ai : p = i + 1
    · subst ai
      rw [if_neg a0, if_pos rfl]
      have : k = 4 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp only [tabV21b] <;> assumption
    rw [if_neg a0, if_neg ai]
    have hk7 : k ≠ 6 ∧ k ≠ 7 := by omega
    have cp : (p ≤ i ∧ g2 p = p + i - 1) ∨ (i + 1 ≤ p ∧ p ≤ 2 * i ∧ g2 p = p + i - 2) ∨
        (2 * i + 1 ≤ p ∧ g2 p = p - 2 * i - 2) := by simp only [g2]; split_ifs <;> omega
    generalize g2 p = gp at cp ⊢
    refine hf _ _ (VVal.mkν rfl (by omega) (by omega)) ?_ ?_
    · have : tabV21b k < 6 := by interval_cases k <;> simp only [tabV21b] <;> omega
      exact VVal.mk (by omega) (by omega) (by omega)
    · rw [VA_GT (by omega)]
      have : k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 1 ∨ k = 2 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [tabV21b] <;>
        (try simp only [true_or, or_true, true_and, and_true]) <;> omega
  · exact hTT_of_tab (by omega) hf tabV21b (by decide) (by decide) (by decide) id

/-- **V21**: `ν = 0`, `q ∼ c, w, 0` ⇒ a copy of `Υ_{i+1}^{μ1}`. -/
theorem V21a {μ : Bool} {f : ℕ → V} (hf : VCopy H i μ false f) {q : V}
    (hc : H.Adj q (f (3 * i - 1 + 2))) (hw : H.Adj q (f (3 * i - 1 + 5))) (h0 : H.Adj q (f 0)) :
    ∃ f', VCopy H (i + 1) μ true f' := by
  have hR : ∀ t, t < i → H.Adj q (f t) := fun t ht =>
    V19a htf hcn hD hi hf hc hw h0 (Nat.zero_le t) ht
  have h2v : VVal i μ false (2 * i - 1) := VVal.mkν rfl (by omega) (by omega)
  obtain ⟨z, T, hT, hz⟩ := dm_list 2 hD (by norm_num) (by norm_num) htf
    [f (3 * i - 1 + 1), f (2 * i - 1), f (3 * i - 1 + 4), f (3 * i - 1 + 5), q, f (3 * i - 1 + 2)] q
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
    (by
      lbl_simp
      exact ⟨hf _ _ (by vval) h2v (by vadj), hf _ _ h2v (by vval) (by vadj), by vedge hf, hw.symm,
        hc, by vedge hf⟩)
    [[0, 2, 4], [1, 3, 5]] (by decide +kernel)
  lbl_simp at hT
  rcases hT with rfl | rfl <;> lbl_simp at hz
  · -- Case 2: `z ∼ v, b, q`
    obtain ⟨zv, zb, zq⟩ := hz
    have hqi : ¬ H.Adj q (f i) := fun h => htf _ _ _ h0 (by vedge hf) h
    have z2i : H.Adj z (f (2 * i)) :=
      cube htf hcn hD (a0 := z) (a1 := f (3 * i - 1 + 2)) (a2 := f (3 * i - 1 + 5)) (a3 := f i)
        (b0 := f (2 * i)) (b1 := f (3 * i - 1 + 4)) (b2 := f (3 * i - 1 + 1)) (b3 := q)
        zb zv zq (by vedge hf) (by vedge hf) hc.symm (by vedge hf) (by vedge hf) hw.symm
        (by vedge hf) (by vedge hf) (by vedge hf) (by vnedge hf) (by vnedge hf) (fun h => hqi h.symm)
    exact V21_case2 htf hcn hD hi hf hc hw hR zb zv zq fun t ht ht' =>
      V17b htf hcn hD hi hf zb zv (le_refl _) z2i ht ht'
  · obtain ⟨z2, zw, zc⟩ := hz
    exact V21_case1 htf hcn hD hi hf hc hw hR zc zw fun t ht ht' =>
      V19b htf hcn hD hi hf zc zw (by omega) h2v z2 ht (by omega)

/-- **V21**: `ν = 0`, `q ∼ c, w, 0` or `q ∼ c, w, 2i − 1` ⇒ a copy of `Υ_{i+1}^{μ1}`. -/
theorem V21 {μ : Bool} {f : ℕ → V} (hf : VCopy H i μ false f) {q : V}
    (hc : H.Adj q (f (3 * i - 1 + 2))) (hw : H.Adj q (f (3 * i - 1 + 5)))
    (h : H.Adj q (f 0) ∨ H.Adj q (f (2 * i - 1))) : ∃ f', VCopy H (i + 1) μ true f' := by
  rcases h with h | h
  · exact V21a htf hcn hD hi hf hc hw h
  · have hf' := hf.comp hi (tau0_iso hi μ)
    refine V21a htf hcn hD hi hf' (q := q) ?_ ?_ ?_
    · simp only [Function.comp, tau0, vmap_T, tab0]; exact hc
    · simp only [Function.comp, tau0, vmap_T, tab0]; exact hw
    · simp only [Function.comp, tau0]
      rw [vmap_G _ _ (by omega), if_pos (by omega), Nat.sub_zero]; exact h

end Grow

end ZoomN3
