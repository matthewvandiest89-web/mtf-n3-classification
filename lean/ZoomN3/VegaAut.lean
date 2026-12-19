/-
Lemma A (paper Lemma A.16; [LPR §4.1]): the isomorphisms `σ` (`μ = 0`), `τ_0`
(`ν = 0`), `τ_1` (`ν = 1`) of `Υ_i^{μν}` for all `i ≥ 2`, and `ϱ : Υ_2^{μν} → Υ_2^{νμ}`.
-/
import ZoomN3.VegaCopies

namespace ZoomN3

/-- both sides of an `↔` between two `VA` facts, by the case lemmas -/
macro "viff" : tactic => `(tactic| first
  | (rw [VA_TT _ _ (by decide) (by decide), VA_TT _ _ (by decide) (by decide)]; decide)
  | (rw [VA_GG (by omega) (by omega), VA_GG (by omega) (by omega)]; omega)
  | (rw [VA_GT (by omega), VA_GT (by omega)]; omega)
  | (rw [VA_TG (by omega), VA_TG (by omega)]; omega)
  | (rw [VA_GT (by omega), VA_TG (by omega)]; omega)
  | (rw [VA_TG (by omega), VA_GT (by omega)]; omega))

set_option hygiene false in
/-- split a valid name into `Γ` or one of the eight outer names -/
macro "vsplit" h:ident : tactic => `(tactic|
  (rcases VVal_cases $h with $h | ⟨_k, _hk, rfl⟩ <;> [skip; interval_cases _k]))

/-- a name map: `gG` on `Γ`, the table `t` on the outer names -/
def vmap (i : ℕ) (gG : ℕ → ℕ) (t : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p < 3 * i - 1 then gG p else 3 * i - 1 + t (p - (3 * i - 1))

theorem vmap_G {i p : ℕ} (gG t : ℕ → ℕ) (hp : p < 3 * i - 1) : vmap i gG t p = gG p := by
  simp [vmap, hp]

theorem vmap_T (i k : ℕ) (gG t : ℕ → ℕ) : vmap i gG t (3 * i - 1 + k) = 3 * i - 1 + t k := by
  simp [vmap]

/-! ### `τ_0` -/

/-- the outer table of `τ_0`: `a ↔ b`, `u ↔ v` -/
def tab0 : ℕ → ℕ
  | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 0 | k => k

/-- `τ_0`: `a ↔ b`, `u ↔ v`, `p ↦ 2i − 1 − p` (mod `n`) on `Γ` -/
def tau0 (i : ℕ) : ℕ → ℕ :=
  vmap i (fun p => if p ≤ 2 * i - 1 then 2 * i - 1 - p else 5 * i - 2 - p) tab0

theorem tau0_iso {i : ℕ} (hi : 2 ≤ i) (μ : Bool) :
    NG.Iso (vNG i μ false hi) (vNG i μ false hi) (tau0 i) := by
  refine ⟨fun p hp => ?_, fun p q hp hq => ?_, fun p hp => ?_⟩
  · change VVal i μ false p at hp; change VVal i μ false (tau0 i p)
    have hy := hp.2.1
    vsplit hp
    · rw [tau0, vmap_G _ _ hp]
      split_ifs <;> exact ⟨by omega, fun h => by omega, fun h => Bool.false_ne_true h.1⟩
    all_goals rw [tau0, vmap_T]; simp only [tab0]
    all_goals exact ⟨by omega, fun h => hy ⟨h.1, by omega⟩, fun h => Bool.false_ne_true h.1⟩
  · change VVal i μ false p at hp; change VVal i μ false q at hq
    change VA i (tau0 i p) (tau0 i q) ↔ VA i p q
    have hp2 := hp.2.2; have hq2 := hq.2.2
    vsplit hp <;> vsplit hq <;> simp only [tau0, vmap_T, tab0] <;>
      (try rw [vmap_G _ _ hp]) <;> (try rw [vmap_G _ _ hq]) <;> (try split_ifs) <;> viff
  · change VVal i μ false p at hp
    refine ⟨tau0 i p, ?_, ?_⟩
    · have hy := hp.2.1
      vsplit hp
      · rw [tau0, vmap_G _ _ hp]
        split_ifs <;> exact ⟨by omega, fun h => by omega, fun h => Bool.false_ne_true h.1⟩
      all_goals rw [tau0, vmap_T]; simp only [tab0]
      all_goals exact ⟨by omega, fun h => hy ⟨h.1, by omega⟩, fun h => Bool.false_ne_true h.1⟩
    · vsplit hp
      · rw [tau0, vmap_G _ _ hp]
        split_ifs <;> rw [vmap_G _ _ (by omega)] <;> split_ifs <;> omega
      all_goals simp only [tau0, vmap_T, tab0]

/-! ### `σ` (`μ = 0`) -/

/-- the outer table of `σ`: `x ↔ y`, `a ↔ u`, `b ↔ v`, `c ↔ w` -/
def tabS : ℕ → ℕ
  | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 7 | 7 => 6 | k => k

/-- `σ`: identity on `Γ` -/
def sig (i : ℕ) : ℕ → ℕ := vmap i id tabS

theorem sig_iso {i : ℕ} (hi : 2 ≤ i) (ν : Bool) :
    NG.Iso (vNG i false ν hi) (vNG i false ν hi) (sig i) := by
  refine ⟨fun p hp => ?_, fun p q hp hq => ?_, fun p hp => ?_⟩
  · change VVal i false ν p at hp; change VVal i false ν (sig i p)
    have hn := hp.2.2
    vsplit hp
    · rw [sig, vmap_G _ _ hp]; exact ⟨by simp; omega, fun h => Bool.false_ne_true h.1, hn⟩
    all_goals rw [sig, vmap_T]; simp only [tabS]
    all_goals exact ⟨by omega, fun h => Bool.false_ne_true h.1, fun h => hn ⟨h.1, by omega⟩⟩
  · change VVal i false ν p at hp; change VVal i false ν q at hq
    change VA i (sig i p) (sig i q) ↔ VA i p q
    vsplit hp <;> vsplit hq <;> simp only [sig, vmap_T, tabS] <;>
      (try rw [vmap_G _ _ hp]) <;> (try rw [vmap_G _ _ hq]) <;> (try simp only [id]) <;>
      first | exact Iff.rfl | viff
  · change VVal i false ν p at hp
    refine ⟨sig i p, ?_, ?_⟩
    · have hn := hp.2.2
      vsplit hp
      · rw [sig, vmap_G _ _ hp]; exact ⟨by simp; omega, fun h => Bool.false_ne_true h.1, hn⟩
      all_goals rw [sig, vmap_T]; simp only [tabS]
      all_goals exact ⟨by omega, fun h => Bool.false_ne_true h.1, fun h => hn ⟨h.1, by omega⟩⟩
    · vsplit hp
      · simp [sig, vmap, hp]
      all_goals simp only [sig, vmap_T, tabS]

/-! ### `τ_1` (`ν = 1`) -/

/-- the outer table of `τ_1`: `b ↔ c`, `v ↔ w` -/
def tab1 : ℕ → ℕ
  | 0 => 0 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1 | k => k

/-- `τ_1`: `p ↦ i − 1 − p` (mod `n`) on `Γ` -/
def tau1 (i : ℕ) : ℕ → ℕ :=
  vmap i (fun p => if p ≤ i - 1 then i - 1 - p else 4 * i - 2 - p) tab1

theorem tau1_iso {i : ℕ} (hi : 2 ≤ i) (μ : Bool) :
    NG.Iso (vNG i μ true hi) (vNG i μ true hi) (tau1 i) := by
  refine ⟨fun p hp => ?_, fun p q hp hq => ?_, fun p hp => ?_⟩
  · change VVal i μ true p at hp; change VVal i μ true (tau1 i p)
    have hy := hp.2.1; have hn := hp.2.2
    vsplit hp
    · rw [tau1, vmap_G _ _ hp]
      split_ifs <;> exact ⟨by omega, fun h => by omega, fun h => hn ⟨rfl, by omega⟩⟩
    all_goals rw [tau1, vmap_T]; simp only [tab1]
    all_goals exact ⟨by omega, fun h => hy ⟨h.1, by omega⟩, fun h => by omega⟩
  · change VVal i μ true p at hp; change VVal i μ true q at hq
    change VA i (tau1 i p) (tau1 i q) ↔ VA i p q
    have hp2 : p ≠ 2 * i - 1 := fun h => hp.2.2 ⟨rfl, h⟩
    have hq2 : q ≠ 2 * i - 1 := fun h => hq.2.2 ⟨rfl, h⟩
    vsplit hp <;> vsplit hq <;> simp only [tau1, vmap_T, tab1] <;>
      (try rw [vmap_G _ _ hp]) <;> (try rw [vmap_G _ _ hq]) <;> (try split_ifs) <;> viff
  · change VVal i μ true p at hp
    refine ⟨tau1 i p, ?_, ?_⟩
    · have hy := hp.2.1; have hn := hp.2.2
      vsplit hp
      · rw [tau1, vmap_G _ _ hp]
        split_ifs <;> exact ⟨by omega, fun h => by omega, fun h => hn ⟨rfl, by omega⟩⟩
      all_goals rw [tau1, vmap_T]; simp only [tab1]
      all_goals exact ⟨by omega, fun h => hy ⟨h.1, by omega⟩, fun h => by omega⟩
    · vsplit hp
      · rw [tau1, vmap_G _ _ hp]
        split_ifs <;> rw [vmap_G _ _ (by omega)] <;> split_ifs <;> omega
      all_goals simp only [tau1, vmap_T, tab1]

/-! ### `ϱ` (`i = 2`) -/

/-- `ϱ : Υ_2^{μν} → Υ_2^{νμ}`: `c ↔ 2`, `u ↔ b`, `1 ↔ w`, `x ↔ 0`, `3 ↔ y` -/
def rho : ℕ → ℕ
  | 7 => 2 | 2 => 7 | 8 => 9 | 9 => 8 | 1 => 10 | 10 => 1 | 11 => 0 | 0 => 11 | 3 => 12 | 12 => 3
  | k => k

theorem rho_iso (μ ν : Bool) :
    NG.Iso (vNG 2 μ ν le_rfl) (vNG 2 ν μ le_rfl) rho := by
  have h1 : ∀ μ ν : Bool, ∀ p, p < 13 → VVal 2 μ ν p → VVal 2 ν μ (rho p) := by decide
  have h2 : ∀ μ ν : Bool, ∀ p, p < 13 → ∀ q, q < 13 → VVal 2 μ ν p → VVal 2 μ ν q →
      (VA 2 (rho p) (rho q) ↔ VA 2 p q) := by decide
  have h3 : ∀ μ ν : Bool, ∀ p, p < 13 → VVal 2 ν μ p → ∃ q, q < 13 ∧ VVal 2 μ ν q ∧ rho q = p := by
    decide
  refine ⟨fun p hp => h1 μ ν p hp.1 hp, fun p q hp hq => h2 μ ν p hp.1 q hq.1 hp hq,
    fun p hp => ?_⟩
  obtain ⟨q, -, hq, e⟩ := h3 μ ν p hp.1 hp
  exact ⟨q, hq, e⟩

end ZoomN3
