/-
Copies of Vega graphs `Υ_i^{μν}` (all `i ≥ 2`) as name graphs; Lemmas V16, V17, V19, V20
([LPR 4.16, 4.17, 4.19, 4.20]; paper Lemmas A.19 and A.20, Appendix A.7).

Names (`Vega.lean`): `Γ = [0, n)`, `n = 3i − 1`; then `n + 0, …, n + 7 = a v c u b w x y`.
Colours: `R = [0, i)`, `G = [i, 2i)` (without `2i − 1` if `ν`), `B = [2i, n)`.
-/
import ZoomN3.Grotzsch2
import ZoomN3.Vega4

namespace ZoomN3

/-- `VA` decided by `omega` (for any symbolic `i` with `2 ≤ i` in context) -/
macro "vadj" : tactic => `(tactic| first
  | (rw [VA_TT _ _ (by omega) (by omega)]; decide)
  | (rw [VA_GT (by omega)]; omega)
  | (rw [VA_TG (by omega)]; omega)
  | (rw [VA_GG (by omega) (by omega)]; omega))

instance (i p q : ℕ) : Decidable (V1 i p q) := by unfold V1; infer_instance
instance (i p q : ℕ) : Decidable (VA i p q) := by unfold VA; infer_instance
instance (i : ℕ) (μ ν : Bool) (p : ℕ) : Decidable (VVal i μ ν p) := by unfold VVal; infer_instance

theorem VA_irrefl (i p : ℕ) : ¬ VA i p p := fun h => h.1 rfl

theorem VVal.mk {i : ℕ} {μ ν : Bool} {p : ℕ} (h1 : p < 3 * i - 1 + 8) (h2 : p ≠ 3 * i - 1 + 7)
    (h3 : p ≠ 2 * i - 1) : VVal i μ ν p := ⟨h1, fun h => h2 h.2, fun h => h3 h.2⟩

theorem VVal.mkμ {i : ℕ} {μ ν : Bool} {p : ℕ} (hμ : μ = false) (h1 : p < 3 * i - 1 + 8)
    (h3 : p ≠ 2 * i - 1) : VVal i μ ν p := ⟨h1, fun h => by simp_all, fun h => h3 h.2⟩

theorem VVal.mkν {i : ℕ} {μ ν : Bool} {p : ℕ} (hν : ν = false) (h1 : p < 3 * i - 1 + 8)
    (h2 : p ≠ 3 * i - 1 + 7) : VVal i μ ν p := ⟨h1, fun h => h2 h.2, fun h => by simp_all⟩

/-- `VVal` for names other than `y` and `2i − 1` -/
macro "vval" : tactic => `(tactic| (apply VVal.mk <;> omega))

/-- the Vega graph `Υ_i^{μν}` as a name graph -/
def vNG (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) : NG where
  val := VVal i μ ν
  adj := VA i
  symm _ _ h := VA_symm h
  irrefl p := VA_irrefl i p
  common p q hp hq hne hn := V_common i μ ν hi p q hp hq hne hn
  twin p q hp hq hne := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hne (V_twin i μ ν hi p q hp hq h)
  nbr p hp := by
    rcases VVal_cases hp with h | ⟨k, hk, rfl⟩
    · -- `p ∈ Γ`: an outer neighbour
      by_cases h1 : p < i
      · exact ⟨3 * i - 1 + 0, by vval, by vadj⟩
      by_cases h2 : p < 2 * i
      · exact ⟨3 * i - 1 + 4, by vval, by vadj⟩
      · exact ⟨3 * i - 1 + 2, by vval, by vadj⟩
    · -- outer: `x ∼ a`, the others have a hexagon neighbour
      interval_cases k
      · exact ⟨3 * i - 1 + 1, by vval, by vadj⟩
      · exact ⟨3 * i - 1 + 0, by vval, by vadj⟩
      · exact ⟨3 * i - 1 + 1, by vval, by vadj⟩
      · exact ⟨3 * i - 1 + 2, by vval, by vadj⟩
      · exact ⟨3 * i - 1 + 3, by vval, by vadj⟩
      · exact ⟨3 * i - 1 + 4, by vval, by vadj⟩
      · exact ⟨3 * i - 1 + 0, by vval, by vadj⟩
      · exact ⟨3 * i - 1 + 3, by vval, by vadj⟩

variable {V : Type} {H : SimpleGraph V}

/-- a copy of `Υ_i^{μν}` -/
abbrev VCopy (H : SimpleGraph V) (i : ℕ) (μ ν : Bool) (f : ℕ → V) : Prop :=
  ∀ p q, VVal i μ ν p → VVal i μ ν q → VA i p q → H.Adj (f p) (f q)

/-- twins w.r.t. a copy of `Υ_i^{μν}` -/
abbrev VTw (H : SimpleGraph V) (i : ℕ) (μ ν : Bool) (f : ℕ → V) (x : V) (z : ℕ) : Prop :=
  ∀ p, VVal i μ ν p → (H.Adj x (f p) ↔ VA i z p)

theorem VCopy.ng {i : ℕ} {μ ν : Bool} (hi : 2 ≤ i) {f : ℕ → V} (hf : VCopy H i μ ν f) :
    (vNG i μ ν hi).Hom H f := hf

/-- adjacency in a copy by `omega` -/
macro "vedge" hf:term : tactic => `(tactic| (refine $hf _ _ ?_ ?_ ?_; vval; vval; vadj))

theorem VCopy.nadj {i : ℕ} {μ ν : Bool} (hi : 2 ≤ i) {f : ℕ → V} (hf : VCopy H i μ ν f)
    (htf : TriFree H) {p q : ℕ} (hp : VVal i μ ν p) (hq : VVal i μ ν q) (h : ¬ VA i p q) :
    ¬ H.Adj (f p) (f q) := fun e => h (((hf.ng hi).adj_iff htf hp hq).mp e)

macro "vnedge" hf:term : tactic =>
  `(tactic| (refine VCopy.nadj (by omega) $hf ‹_› ?_ ?_ ?_; vval; vval; vadj))

/-! ### V16, V17, V19, V20 (cubes) -/

section Cubes
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
variable {i : ℕ} {μ ν : Bool} (hi : 2 ≤ i) {f : ℕ → V} (hf : VCopy H i μ ν f)
include htf hcn hD hi hf

/-- **V16 (a)**: `q ∼ u, v, w ⇒ q ∼ x`. -/
theorem V16a {q : V} (hu : H.Adj q (f (3 * i - 1 + 3))) (hv : H.Adj q (f (3 * i - 1 + 1)))
    (hw : H.Adj q (f (3 * i - 1 + 5))) : H.Adj q (f (3 * i - 1 + 6)) :=
  cube htf hcn hD (a0 := q) (a1 := f (3 * i - 1 + 0)) (a2 := f (3 * i - 1 + 4))
    (a3 := f (3 * i - 1 + 2)) (b0 := f (3 * i - 1 + 6)) (b1 := f (3 * i - 1 + 3))
    (b2 := f (3 * i - 1 + 1)) (b3 := f (3 * i - 1 + 5)) hu hv hw
    (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf)
    (by vedge hf) (by vedge hf) (by vedge hf) (by vnedge hf) (by vnedge hf) (by vnedge hf)

/-- **V16 (b)**: `μ = 0`, `q ∼ a, b, c ⇒ q ∼ y`. -/
theorem V16b (hμ : μ = false) {q : V} (ha : H.Adj q (f (3 * i - 1 + 0)))
    (hb : H.Adj q (f (3 * i - 1 + 4))) (hc : H.Adj q (f (3 * i - 1 + 2))) :
    H.Adj q (f (3 * i - 1 + 7)) := by
  have hy : VVal i μ ν (3 * i - 1 + 7) := VVal.mkμ hμ (by omega) (by omega)
  exact cube htf hcn hD (a0 := q) (a1 := f (3 * i - 1 + 3)) (a2 := f (3 * i - 1 + 1))
    (a3 := f (3 * i - 1 + 5)) (b0 := f (3 * i - 1 + 7)) (b1 := f (3 * i - 1 + 0))
    (b2 := f (3 * i - 1 + 4)) (b3 := f (3 * i - 1 + 2)) ha hb hc
    (hf _ _ (by vval) hy (by vadj)) (by vedge hf) (by vedge hf)
    (hf _ _ (by vval) hy (by vadj)) (by vedge hf) (by vedge hf)
    (hf _ _ (by vval) hy (by vadj)) (by vedge hf) (by vedge hf)
    (by vnedge hf) (by vnedge hf) (by vnedge hf)

/-- **V17 (a)**: `q ∼ b, v` and `q ∼ j ∈ R` ⇒ `q ∼ t` for `t ≤ j`. -/
theorem V17a {q : V} (hb : H.Adj q (f (3 * i - 1 + 4))) (hv : H.Adj q (f (3 * i - 1 + 1)))
    {j : ℕ} (hj : j < i) (hq : H.Adj q (f j)) {t : ℕ} (ht : t ≤ j) : H.Adj q (f t) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · exact hq
  exact cube htf hcn hD (a0 := q) (a1 := f (3 * i - 1 + 0)) (a2 := f (3 * i - 1 + 3))
    (a3 := f (t + i)) (b0 := f t) (b1 := f (3 * i - 1 + 4)) (b2 := f (3 * i - 1 + 1)) (b3 := f j)
    hb hv hq (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf)
    (by vedge hf) (by vedge hf) (by vedge hf) (by vnedge hf) (by vnedge hf) (by vnedge hf)

/-- **V17 (b)**: `q ∼ b, v` and `q ∼ j ∈ B` ⇒ `q ∼ t` for `j ≤ t ≤ 3i − 2`. -/
theorem V17b {q : V} (hb : H.Adj q (f (3 * i - 1 + 4))) (hv : H.Adj q (f (3 * i - 1 + 1)))
    {j : ℕ} (hj : 2 * i ≤ j) (hq : H.Adj q (f j)) {t : ℕ} (ht : j ≤ t) (ht' : t < 3 * i - 1) :
    H.Adj q (f t) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · exact hq
  exact cube htf hcn hD (a0 := q) (a1 := f (3 * i - 1 + 2)) (a2 := f (3 * i - 1 + 5))
    (a3 := f (t - i)) (b0 := f t) (b1 := f (3 * i - 1 + 4)) (b2 := f (3 * i - 1 + 1)) (b3 := f j)
    hb hv hq (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf)
    (by vedge hf) (by vedge hf) (by vedge hf) (by vnedge hf) (by vnedge hf) (by vnedge hf)

/-- **V19 (a)**: `q ∼ c, w` and `q ∼ j ∈ R` ⇒ `q ∼ t` for `j ≤ t ≤ i − 1`. -/
theorem V19a {q : V} (hc : H.Adj q (f (3 * i - 1 + 2))) (hw : H.Adj q (f (3 * i - 1 + 5)))
    {j : ℕ} (hq : H.Adj q (f j)) {t : ℕ} (ht : j ≤ t) (ht' : t < i) : H.Adj q (f t) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · exact hq
  exact cube htf hcn hD (a0 := q) (a1 := f (3 * i - 1 + 0)) (a2 := f (3 * i - 1 + 3))
    (a3 := f (t + 2 * i - 1)) (b0 := f t) (b1 := f (3 * i - 1 + 2)) (b2 := f (3 * i - 1 + 5))
    (b3 := f j)
    hc hw hq (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf)
    (by vedge hf) (by vedge hf) (by vedge hf) (by vnedge hf) (by vnedge hf) (by vnedge hf)

/-- **V19 (b)**: `q ∼ c, w` and `q ∼ j ∈ G` ⇒ `q ∼ t` for `i ≤ t ≤ j`. -/
theorem V19b {q : V} (hc : H.Adj q (f (3 * i - 1 + 2))) (hw : H.Adj q (f (3 * i - 1 + 5)))
    {j : ℕ} (hj : j < 2 * i) (hjv : VVal i μ ν j) (hq : H.Adj q (f j)) {t : ℕ} (ht : i ≤ t)
    (ht' : t ≤ j) : H.Adj q (f t) := by
  rcases eq_or_lt_of_le ht' with rfl | ht'
  · exact hq
  exact cube htf hcn hD (a0 := q) (a1 := f (3 * i - 1 + 4)) (a2 := f (3 * i - 1 + 1))
    (a3 := f (t + i)) (b0 := f t) (b1 := f (3 * i - 1 + 2)) (b2 := f (3 * i - 1 + 5))
    (b3 := f j)
    hc hw hq (by vedge hf) (by vedge hf) (hf _ _ (by vval) hjv (by vadj)) (by vedge hf)
    (by vedge hf) (hf _ _ (by vval) hjv (by vadj)) (by vedge hf) (by vedge hf)
    (by vedge hf) (by vnedge hf) (by vnedge hf)
    (VCopy.nadj hi hf htf (by vval) hjv (by vadj))

/-- **V20 (a)**: `q ∼ a, u` and `q ∼ j ∈ G` ⇒ `q ∼ t` for `j ≤ t ≤ 2i − 1 − ν` (valid `t`). -/
theorem V20a {q : V} (ha : H.Adj q (f (3 * i - 1 + 0))) (hu : H.Adj q (f (3 * i - 1 + 3)))
    {j : ℕ} (hj : i ≤ j) (hq : H.Adj q (f j)) {t : ℕ} (ht : j ≤ t) (ht' : t < 2 * i)
    (htv : VVal i μ ν t) : H.Adj q (f t) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · exact hq
  have hj' : VVal i μ ν j := by
    refine ⟨by omega, fun h => by omega, fun h => ?_⟩
    exact htv.2.2 ⟨h.1, by omega⟩
  exact cube htf hcn hD (a0 := q) (a1 := f (3 * i - 1 + 4)) (a2 := f (3 * i - 1 + 1))
    (a3 := f (t - i)) (b0 := f t) (b1 := f (3 * i - 1 + 0)) (b2 := f (3 * i - 1 + 3))
    (b3 := f j)
    ha hu hq (hf _ _ (by vval) htv (by vadj)) (by vedge hf) (hf _ _ (by vval) hj' (by vadj))
    (hf _ _ (by vval) htv (by vadj)) (by vedge hf) (hf _ _ (by vval) hj' (by vadj))
    (hf _ _ (by vval) htv (by vadj)) (by vedge hf) (by vedge hf) (by vnedge hf) (by vnedge hf)
    (VCopy.nadj hi hf htf (by vval) hj' (by vadj))

/-- **V20 (b)**: `q ∼ a, u` and `q ∼ j ∈ B` ⇒ `q ∼ t` for `2i ≤ t ≤ j`. -/
theorem V20b {q : V} (ha : H.Adj q (f (3 * i - 1 + 0))) (hu : H.Adj q (f (3 * i - 1 + 3)))
    {j : ℕ} (hj : j < 3 * i - 1) (hq : H.Adj q (f j)) {t : ℕ} (ht : 2 * i ≤ t) (ht' : t ≤ j) :
    H.Adj q (f t) := by
  rcases eq_or_lt_of_le ht' with rfl | ht'
  · exact hq
  exact cube htf hcn hD (a0 := q) (a1 := f (3 * i - 1 + 2)) (a2 := f (3 * i - 1 + 5))
    (a3 := f (t - 2 * i + 1)) (b0 := f t) (b1 := f (3 * i - 1 + 0)) (b2 := f (3 * i - 1 + 3))
    (b3 := f j)
    ha hu hq (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf) (by vedge hf)
    (by vedge hf) (by vedge hf) (by vedge hf) (by vnedge hf) (by vnedge hf) (by vnedge hf)

end Cubes

end ZoomN3
