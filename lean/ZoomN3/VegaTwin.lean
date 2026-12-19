/-
The twin lemma R1: W26, W27, W28 ([LPR 4.26–4.28]; paper Lemmas A.27, A.29,
A.30, Appendix A.8).
-/
import ZoomN3.VegaV15

set_option linter.deprecated false

namespace ZoomN3

variable {V : Type} {H : SimpleGraph V}

/-- the `(Υ_i^{μν}, st)`-twin property -/
def VET (H : SimpleGraph V) (i : ℕ) (μ ν : Bool) (s t : ℕ) : Prop :=
  ∀ f, VCopy H i μ ν f → ∀ x y, VTw H i μ ν f x s → VTw H i μ ν f y t → H.Adj x y

theorem VET.symm {i : ℕ} {μ ν : Bool} {s t : ℕ} (h : VET H i μ ν s t) : VET H i μ ν t s :=
  fun f hf x y hx hy => (h f hf y x hy hx).symm

/-- relabelling: the twin property for `st` follows from that for `s′t′` if an isomorphism
`h : Υ′ → Υ` maps `s′t′` to `st` -/
theorem VET.of_iso {i : ℕ} (hi : 2 ≤ i) {μ ν μ' ν' : Bool} {g : ℕ → ℕ}
    (hg : NG.Iso (vNG i μ' ν' hi) (vNG i μ ν hi) g) {s t s' t' : ℕ} (hs' : VVal i μ' ν' s')
    (ht' : VVal i μ' ν' t') (es : g s' = s) (et : g t' = t) (h : VET H i μ' ν' s' t') :
    VET H i μ ν s t := by
  intro f hf x y hx hy
  subst es et
  exact h (f ∘ g) (hf.comp hi hg) x y (VTw.comp hi hg hs' hx) (VTw.comp hi hg ht' hy)

/-- the twin property for all edges -/
def VETall (H : SimpleGraph V) (i : ℕ) (μ ν : Bool) : Prop :=
  ∀ s t, VVal i μ ν s → VVal i μ ν t → VA i s t → VET H i μ ν s t

theorem VETall.twinProp {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (h : VETall H i μ ν) :
    NG.TwinProp (vNG i μ ν hi) H :=
  fun f hf s t hs ht hst x y hx hy => h s t hs ht hst f hf x y hx hy

/-! ### Grötzsch labellings as name maps -/

/-- `g` labels a copy of `M` by Vega names: every `M`-edge is a Vega edge -/
def MV (i : ℕ) (μ ν : Bool) (g : ℕ → ℕ) : Prop :=
  ∀ p q, p < 11 → q < 11 → mA p q = true → VVal i μ ν (g p) ∧ VVal i μ ν (g q) ∧ VA i (g p) (g q)

theorem MV.of_list {i : ℕ} {μ ν : Bool} {g : ℕ → ℕ}
    (he : ∀ e ∈ mE, VVal i μ ν (g e.1) ∧ VVal i μ ν (g e.2) ∧ VA i (g e.1) (g e.2)) :
    MV i μ ν g := by
  intro p q _ _ h
  simp only [mA, Kof, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · subst h1 h2; exact he e he'
  · subst h1 h2; obtain ⟨a, b, c⟩ := he e he'; exact ⟨b, a, VA_symm c⟩

theorem MV.toM {i : ℕ} {μ ν : Bool} {g : ℕ → ℕ} (hg : MV i μ ν g) {f : ℕ → V}
    (hf : VCopy H i μ ν f) : MHom H (f ∘ g) := by
  intro e he
  have hlt := mA_lt (p := e.1) (q := e.2) (by
    simp only [mA, Kof, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
  have hA : mA e.1 e.2 = true := by
    simp only [mA, Kof, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨a, b, c⟩ := hg _ _ hlt.1 hlt.2 hA
  exact hf _ _ a b c

theorem MV.comp {i : ℕ} {μ ν : Bool} {g : ℕ → ℕ} (hg : MV i μ ν g) (r : ℕ → ℕ)
    (hr : ∀ p, p < 11 → r p < 11)
    (hr' : ∀ p, p < 11 → ∀ q, q < 11 → mA p q = true → mA (r p) (r q) = true) :
    MV i μ ν (g ∘ r) :=
  fun p q hp hq h => hg _ _ (hr p hp) (hr q hq) (hr' p hp q hq h)

theorem MV.rot {i : ℕ} {μ ν : Bool} {g : ℕ → ℕ} (hg : MV i μ ν g) : MV i μ ν (g ∘ mRot) :=
  hg.comp _ (by decide) (by decide)

theorem MV.refl {i : ℕ} {μ ν : Bool} {g : ℕ → ℕ} (hg : MV i μ ν g) : MV i μ ν (g ∘ mRefl) :=
  hg.comp _ (by decide) (by decide)

/-- a Vega twin of `g k` is an `M`-twin of `k` in `Γ(g)` -/
theorem MV.tw {i : ℕ} {μ ν : Bool} {g : ℕ → ℕ} (hg : MV i μ ν g) {f : ℕ → V}
    (hf : VCopy H i μ ν f) (htf : TriFree H) {x : V} {k : ℕ} (hk : k < 11)
    (hx : VTw H i μ ν f x (g k)) : MTw H (f ∘ g) x k :=
  NG.tw_of_sup (hg.toM hf).ng htf hk fun p hp h => by
    obtain ⟨-, b, c⟩ := hg k p hk hp h
    exact (hx _ b).mpr c

set_option hygiene false in
/-- `MV` for an explicit `mtab` -/
macro "mvtab" : tactic => `(tactic| (
  apply MV.of_list
  intro e he
  simp only [mE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [mtab, List.getD_cons_succ, List.getD_cons_zero] <;>
  refine ⟨?_, ?_, ?_⟩ <;>
  first | assumption | vval | (apply VVal.mkν (by assumption) <;> omega) | (apply VVal.mkμ (by assumption) <;> omega) | vadj))

/-- validity of a name, also for `y` (`μ = 0`) and `2i − 1` (`ν = 0`) -/
macro "vval'" : tactic => `(tactic| first | assumption | vval | (apply VVal.mkν (by assumption) <;> omega) | (apply VVal.mkμ (by assumption) <;> omega))

set_option hygiene false in
/-- an edge or non-edge in a cube: copy edges, twin edges of `hx`, `hy` -/
macro "ce" : tactic => `(tactic| first
  | exact (hx _ (by vval')).mpr (by vadj) | exact ((hx _ (by vval')).mpr (by vadj)).symm
  | exact (hy _ (by vval')).mpr (by vadj) | exact ((hy _ (by vval')).mpr (by vadj)).symm
  | (refine hf _ _ ?_ ?_ ?_ <;> (first | vval' | vadj))
  | (refine VCopy.nadj (by omega) hf htf ?_ ?_ ?_ <;> (first | vval' | vadj)))

section W26
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
variable {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f)
include htf hcn hD hi hf

/-- **W26**, `xy` (`μ = 0`) -/
theorem W26xy (_hμ : μ = false) {x y : V} (hx : VTw H i μ ν f x (3 * i - 1 + 6))
    (hy : VTw H i μ ν f y (3 * i - 1 + 7)) : H.Adj x y :=
  cube htf hcn hD (a0 := x) (a1 := f (3 * i - 1 + 3)) (a2 := f (3 * i - 1 + 1))
    (a3 := f (3 * i - 1 + 5)) (b0 := y) (b1 := f (3 * i - 1 + 0)) (b2 := f (3 * i - 1 + 4))
    (b3 := f (3 * i - 1 + 2)) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce)
    (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce)

/-- **W26**, long red–green edge `j, m` (`m − j > i`) -/
theorem W26RG {j m : ℕ} (hj : j < i) (hm : m < 2 * i) (hm' : j + i < m)
    {x y : V} (hx : VTw H i μ ν f x j) (hy : VTw H i μ ν f y m) : H.Adj x y :=
  cube htf hcn hD (a0 := x) (a1 := f (3 * i - 1 + 4)) (a2 := f (3 * i - 1 + 1))
    (a3 := f (m - i)) (b0 := y) (b1 := f (3 * i - 1 + 0)) (b2 := f (3 * i - 1 + 3))
    (b3 := f (j + i)) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce)
    (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce)

/-- **W26**, long green–blue edge `j, m` (`m − j > i`) -/
theorem W26GB {j m : ℕ} (hj : i ≤ j) (hm : m < 3 * i - 1) (hm' : j + i < m) {x y : V}
    (hx : VTw H i μ ν f x j) (hy : VTw H i μ ν f y m) : H.Adj x y :=
  cube htf hcn hD (a0 := x) (a1 := f (3 * i - 1 + 2)) (a2 := f (3 * i - 1 + 5))
    (a3 := f (m - i)) (b0 := y) (b1 := f (3 * i - 1 + 4)) (b2 := f (3 * i - 1 + 1))
    (b3 := f (j + i)) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce)
    (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce)

/-- **W26**, long red–blue edge `j, m` (`2i ≤ m ≤ j + 2i − 2`) -/
theorem W26RB {j m : ℕ} (hm : 2 * i ≤ m) (hm' : m + 2 ≤ j + 2 * i) (hj : j < i) {x y : V}
    (hx : VTw H i μ ν f x j) (hy : VTw H i μ ν f y m) : H.Adj x y :=
  cube htf hcn hD (a0 := x) (a1 := f (3 * i - 1 + 2)) (a2 := f (3 * i - 1 + 5))
    (a3 := f (m + 1 - 2 * i)) (b0 := y) (b1 := f (3 * i - 1 + 0)) (b2 := f (3 * i - 1 + 3))
    (b3 := f (j + 2 * i - 1)) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce)
    (by ce) (by ce) (by ce) (by ce) (by ce) (by ce) (by ce)

end W26

/-! ### Inserting three vertices (the maps of W27, after Lemma I) -/

/-- new index ↦ old index, the new indices `P1 < P2 < P3` being skipped -/
def insG (P1 P2 P3 n : ℕ) : ℕ :=
  if n < P1 then n else if n < P2 then n - 1 else if n < P3 then n - 2 else n - 3

theorem insG_cases {P1 P2 P3 n : ℕ} (h12 : P1 < P2) (h23 : P2 < P3) (h1 : n ≠ P1) (h2 : n ≠ P2)
    (h3 : n ≠ P3) :
    (n < P1 ∧ insG P1 P2 P3 n = n) ∨ (P1 < n ∧ n < P2 ∧ insG P1 P2 P3 n = n - 1) ∨
      (P2 < n ∧ n < P3 ∧ insG P1 P2 P3 n = n - 2) ∨ (P3 < n ∧ insG P1 P2 P3 n = n - 3) := by
  unfold insG; split_ifs <;> omega

/-- the new copy on `Γ_{i+1}` -/
def insF (P1 P2 P3 : ℕ) (z1 z2 z3 : V) (f : ℕ → V) (n : ℕ) : V :=
  if n = P1 then z1 else if n = P2 then z2 else if n = P3 then z3 else f (insG P1 P2 P3 n)

/-- **insertion**: a copy of `Υ_i^{μν}` and three vertices adjacent as required give a copy of
`Υ_{i+1}^{μν}` (new red `P1`, green `P2`, blue `P3`). The Γ–Γ edges between old vertices are
the hypothesis `hold` (Lemma I). -/
theorem VCopy.ins {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f)
    {P1 P2 P3 : ℕ} (hp1 : P1 ≤ i) (hp2 : i + 1 ≤ P2) (hp2' : P2 < 2 * i + 1) (hp3 : 2 * i + 2 ≤ P3)
    (hp3' : P3 ≤ 3 * i + 1) {z1 z2 z3 : V}
    (hold : ∀ n n', n < 3 * i + 2 → n' < 3 * i + 2 → n ≠ P1 → n ≠ P2 → n ≠ P3 → n' ≠ P1 →
      n' ≠ P2 → n' ≠ P3 → VA (i + 1) n n' → VA i (insG P1 P2 P3 n) (insG P1 P2 P3 n'))
    (hz1 : ∀ n, n < 3 * i + 2 → n ≠ P1 → n ≠ P2 → n ≠ P3 → VVal i μ ν (insG P1 P2 P3 n) →
      VA (i + 1) P1 n → H.Adj z1 (f (insG P1 P2 P3 n)))
    (hz2 : ∀ n, n < 3 * i + 2 → n ≠ P1 → n ≠ P2 → n ≠ P3 → VVal i μ ν (insG P1 P2 P3 n) →
      VA (i + 1) P2 n → H.Adj z2 (f (insG P1 P2 P3 n)))
    (hz3 : ∀ n, n < 3 * i + 2 → n ≠ P1 → n ≠ P2 → n ≠ P3 → VVal i μ ν (insG P1 P2 P3 n) →
      VA (i + 1) P3 n → H.Adj z3 (f (insG P1 P2 P3 n)))
    (o1 : H.Adj z1 (f (3 * i - 1 + 0)) ∧ H.Adj z1 (f (3 * i - 1 + 3)))
    (o2 : H.Adj z2 (f (3 * i - 1 + 4)) ∧ H.Adj z2 (f (3 * i - 1 + 1)))
    (o3 : H.Adj z3 (f (3 * i - 1 + 2)) ∧ H.Adj z3 (f (3 * i - 1 + 5)))
    (h12 : VA (i + 1) P1 P2 → H.Adj z1 z2) (h13 : VA (i + 1) P1 P3 → H.Adj z1 z3)
    (h23 : VA (i + 1) P2 P3 → H.Adj z2 z3) :
    VCopy H (i + 1) μ ν (vbuild (i + 1) (insF P1 P2 P3 z1 z2 z3 f) (fun k => f (3 * i - 1 + k))) := by
  have hval : ∀ n, n < 3 * i + 2 → n ≠ P1 → n ≠ P2 → n ≠ P3 → VVal (i + 1) μ ν n →
      VVal i μ ν (insG P1 P2 P3 n) := by
    intro n hn a1 a2 a3 hv
    have c := insG_cases (by omega) (by omega) a1 a2 a3
    generalize insG P1 P2 P3 n = g at c ⊢
    refine ⟨by omega, fun h => by omega, fun h => hv.2.2 ⟨h.1, by omega⟩⟩
  refine VCopy.build ?_ ?_ ?_
  · intro p r hp hr hvp hvr hpr
    have hp' : p < 3 * i + 2 := by omega
    have hr' : r < 3 * i + 2 := by omega
    have hpr' := hpr
    rw [VA_GG hp hr] at hpr'
    unfold insF
    by_cases a1 : p = P1
    · subst a1
      rw [if_pos rfl]
      by_cases b2 : r = p
      · omega
      rw [if_neg b2]
      by_cases b2 : r = P2
      · rw [if_pos b2]; exact h12 (b2 ▸ hpr)
      rw [if_neg b2]
      by_cases b3 : r = P3
      · rw [if_pos b3]; exact h13 (b3 ▸ hpr)
      rw [if_neg b3]
      exact hz1 r hr' (by omega) b2 b3 (hval r hr' (by omega) b2 b3 hvr) hpr
    rw [if_neg a1]
    by_cases a2 : p = P2
    · subst a2
      rw [if_pos rfl]
      by_cases b1 : r = P1
      · rw [if_pos b1]; exact (h12 (b1 ▸ VA_symm hpr)).symm
      rw [if_neg b1]
      by_cases b2 : r = p
      · omega
      rw [if_neg b2]
      by_cases b3 : r = P3
      · rw [if_pos b3]; exact h23 (b3 ▸ hpr)
      rw [if_neg b3]
      exact hz2 r hr' b1 (by omega) b3 (hval r hr' b1 (by omega) b3 hvr) hpr
    rw [if_neg a2]
    by_cases a3 : p = P3
    · subst a3
      rw [if_pos rfl]
      by_cases b1 : r = P1
      · rw [if_pos b1]; exact (h13 (b1 ▸ VA_symm hpr)).symm
      rw [if_neg b1]
      by_cases b2 : r = P2
      · rw [if_pos b2]; exact (h23 (b2 ▸ VA_symm hpr)).symm
      rw [if_neg b2]
      by_cases b3 : r = p
      · omega
      rw [if_neg b3]
      exact hz3 r hr' b1 b2 (by omega) (hval r hr' b1 b2 (by omega) hvr) hpr
    rw [if_neg a3]
    by_cases b1 : r = P1
    · rw [if_pos b1]; exact (hz1 p hp' a1 a2 a3 (hval p hp' a1 a2 a3 hvp) (b1 ▸ VA_symm hpr)).symm
    rw [if_neg b1]
    by_cases b2 : r = P2
    · rw [if_pos b2]; exact (hz2 p hp' a1 a2 a3 (hval p hp' a1 a2 a3 hvp) (b2 ▸ VA_symm hpr)).symm
    rw [if_neg b2]
    by_cases b3 : r = P3
    · rw [if_pos b3]; exact (hz3 p hp' a1 a2 a3 (hval p hp' a1 a2 a3 hvp) (b3 ▸ VA_symm hpr)).symm
    rw [if_neg b3]
    exact hf _ _ (hval p hp' a1 a2 a3 hvp) (hval r hr' b1 b2 b3 hvr)
      (hold p r hp' hr' a1 a2 a3 b1 b2 b3 hpr)
  · intro p k hp hk hvp hvk hpk
    rw [VA_GT hp] at hpk
    unfold insF
    by_cases a1 : p = P1
    · subst a1; rw [if_pos rfl]
      have : k = 0 ∨ k = 3 := by omega
      rcases this with rfl | rfl
      · exact o1.1
      · exact o1.2
    rw [if_neg a1]
    by_cases a2 : p = P2
    · subst a2; rw [if_pos rfl]
      have : k = 4 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · exact o2.1
      · exact o2.2
    rw [if_neg a2]
    by_cases a3 : p = P3
    · subst a3; rw [if_pos rfl]
      have : k = 2 ∨ k = 5 := by omega
      rcases this with rfl | rfl
      · exact o3.1
      · exact o3.2
    rw [if_neg a3]
    have hp' : p < 3 * i + 2 := by omega
    have hv := hval p hp' a1 a2 a3 hvp
    have c := insG_cases (by omega) (by omega) a1 a2 a3
    generalize insG P1 P2 P3 p = g at c hv ⊢
    have hk7 : k ≠ 6 ∧ k ≠ 7 := by omega
    refine hf _ _ hv ?_ ?_
    · exact VVal.mk (by omega) (by omega) (by omega)
    · rw [VA_GT (by omega)]; omega
  · exact hTT_of_tab (by omega) hf id (fun a _ b _ h => h) (fun a h => h) (fun a _ h => h) id

set_option hygiene false in
/-- a new vertex that is a twin `hx` of an old vertex `j`: adjacency to the old vertices -/
macro "hztw" hx:term : tactic => `(tactic| (
  intro n hn a1 a2 a3 hv h
  have c := insG_cases (by omega) (by omega) a1 a2 a3
  generalize insG _ _ _ n = g at c hv ⊢
  refine ($hx g hv).mpr ?_
  rw [VA_GG (by omega) (by omega)] at h
  rw [VA_GG (by omega) (by omega)]
  omega))

/-- Lemma I for the insertion `P = (j+1, j+i+1, j+2i+2)` -/
theorem holdRG {i j : ℕ} (hi : 2 ≤ i) (hj : j + 2 ≤ i) : ∀ n n', n < 3 * i + 2 → n' < 3 * i + 2 →
    n ≠ j + 1 → n ≠ j + i + 1 → n ≠ j + 2 * i + 2 → n' ≠ j + 1 → n' ≠ j + i + 1 →
    n' ≠ j + 2 * i + 2 → VA (i + 1) n n' →
    VA i (insG (j + 1) (j + i + 1) (j + 2 * i + 2) n) (insG (j + 1) (j + i + 1) (j + 2 * i + 2) n') := by
  intro n n' hn hn' a1 a2 a3 b1 b2 b3 h
  have c := insG_cases (by omega) (by omega) a1 a2 a3
  have c' := insG_cases (by omega) (by omega) b1 b2 b3
  generalize insG _ _ _ n = g at c ⊢
  generalize insG _ _ _ n' = g' at c' ⊢
  rw [VA_GG (by omega) (by omega)] at h
  rw [VA_GG (by omega) (by omega)]
  omega

/-- Lemma I for the insertion `P = (j+1, j+i+2, j+2i+2)` -/
theorem holdGB {i j : ℕ} (hi : 2 ≤ i) (hj : j + 2 ≤ i) : ∀ n n', n < 3 * i + 2 → n' < 3 * i + 2 →
    n ≠ j + 1 → n ≠ j + i + 2 → n ≠ j + 2 * i + 2 → n' ≠ j + 1 → n' ≠ j + i + 2 →
    n' ≠ j + 2 * i + 2 → VA (i + 1) n n' →
    VA i (insG (j + 1) (j + i + 2) (j + 2 * i + 2) n) (insG (j + 1) (j + i + 2) (j + 2 * i + 2) n') := by
  intro n n' hn hn' a1 a2 a3 b1 b2 b3 h
  have c := insG_cases (by omega) (by omega) a1 a2 a3
  have c' := insG_cases (by omega) (by omega) b1 b2 b3
  generalize insG _ _ _ n = g at c ⊢
  generalize insG _ _ _ n' = g' at c' ⊢
  rw [VA_GG (by omega) (by omega)] at h
  rw [VA_GG (by omega) (by omega)]
  omega

/-- Lemma I for the insertion `P = (j+1, j+i+2, j+2i+3)` -/
theorem holdRB {i j : ℕ} (hi : 2 ≤ i) (hj : j + 2 ≤ i) : ∀ n n', n < 3 * i + 2 → n' < 3 * i + 2 →
    n ≠ j + 1 → n ≠ j + i + 2 → n ≠ j + 2 * i + 3 → n' ≠ j + 1 → n' ≠ j + i + 2 →
    n' ≠ j + 2 * i + 3 → VA (i + 1) n n' →
    VA i (insG (j + 1) (j + i + 2) (j + 2 * i + 3) n) (insG (j + 1) (j + i + 2) (j + 2 * i + 3) n') := by
  intro n n' hn hn' a1 a2 a3 b1 b2 b3 h
  have c := insG_cases (by omega) (by omega) a1 a2 a3
  have c' := insG_cases (by omega) (by omega) b1 b2 b3
  generalize insG _ _ _ n = g at c ⊢
  generalize insG _ _ _ n' = g' at c' ⊢
  rw [VA_GG (by omega) (by omega)] at h
  rw [VA_GG (by omega) (by omega)]
  omega

section W27
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
variable {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (hmax : VMax H i μ ν) {f : ℕ → V} (hf : VCopy H i μ ν f)
include htf hcn hD hi hmax hf

/-- **W27 (RG)**: twins of the ends of a short red–green edge `j, j + i` (`j ≤ i − 2`) are
adjacent. -/
theorem W27RG {j : ℕ} (hj : j + 2 ≤ i) {x y : V} (hx : VTw H i μ ν f x j)
    (hy : VTw H i μ ν f y (j + i)) : H.Adj x y := by
  by_contra hn
  have hL : MV i μ ν (mtab [3 * i - 1 + 0, j, j + 1, 3 * i - 1 + 5, 3 * i - 1 + 6, 3 * i - 1 + 1,
    3 * i - 1 + 4, 3 * i - 1 + 2, j + i, 3 * i - 1 + 3, j + 2 * i]) := by mvtab
  obtain ⟨q, q1, q2, qw, qc⟩ := G6 htf hcn hD (hL.toM hf) (hL.tw hf htf (by decide) hx)
    (hL.tw hf htf (by decide) hy) hn
  change H.Adj q (f (3 * i - 1 + 5)) at qw
  change H.Adj q (f (3 * i - 1 + 2)) at qc
  have hfx : VCopy H i μ ν (NG.repl f j x) := NG.Hom.repl (G := vNG i μ ν hi) hf hx
  have hfy : VCopy H i μ ν (NG.repl f (j + i) y) := NG.Hom.repl (G := vNG i μ ν hi) hf hy
  have hR : ∀ t, j + 1 ≤ t → t < i → H.Adj q (f t) := fun t h1 h2 => by
    have := V19a htf hcn hD hi hfx (q := q) (by rw [NG.repl_ne _ (by omega)]; exact qc)
      (by rw [NG.repl_ne _ (by omega)]; exact qw) (j := j) (by rw [NG.repl_eq]; exact q1)
      (t := t) (by omega) h2
    rwa [NG.repl_ne _ (by omega)] at this
  have hG : ∀ t, i ≤ t → t + 1 ≤ j + i → H.Adj q (f t) := fun t h1 h2 => by
    have := V19b htf hcn hD hi hfy (q := q) (by rw [NG.repl_ne _ (by omega)]; exact qc)
      (by rw [NG.repl_ne _ (by omega)]; exact qw) (j := j + i) (by omega) (by vval)
      (by rw [NG.repl_eq]; exact q2) (t := t) h1 (by omega)
    rwa [NG.repl_ne _ (by omega)] at this
  have hF := hf.ins hi (P1 := j + 1) (P2 := j + i + 1) (P3 := j + 2 * i + 2) (z1 := x) (z2 := y)
    (z3 := q) (by omega) (by omega) (by omega) (by omega) (by omega) (holdRG hi hj)
    (by hztw hx) (by hztw hy)
    (by
      intro n hn a1 a2 a3 hv h
      have c := insG_cases (by omega) (by omega) a1 a2 a3
      generalize insG _ _ _ n = g at c hv ⊢
      rw [VA_GG (by omega) (by omega)] at h
      by_cases hgi : g < i
      · exact hR g (by omega) hgi
      · exact hG g (by omega) (by omega))
    ⟨(hx _ (by vval)).mpr (by vadj), (hx _ (by vval)).mpr (by vadj)⟩
    ⟨(hy _ (by vval)).mpr (by vadj), (hy _ (by vval)).mpr (by vadj)⟩ ⟨qc, qw⟩
    (fun h => by rw [VA_GG (by omega) (by omega)] at h; omega) (fun _ => q1.symm)
    (fun _ => q2.symm)
  have := hmax _ _ _ _ (by omega) hF
  cases μ <;> cases ν <;> simp [vsize] at this

/-- **W27 (GB)**: twins of the ends of a short green–blue edge `j + i, j + 2i` (`j ≤ i − 2`) are
adjacent. -/
theorem W27GB {j : ℕ} (hj : j + 2 ≤ i) {x y : V} (hx : VTw H i μ ν f x (j + i))
    (hy : VTw H i μ ν f y (j + 2 * i)) : H.Adj x y := by
  by_contra hn
  have hL : MV i μ ν (mtab [3 * i - 1 + 0, 3 * i - 1 + 5, 3 * i - 1 + 6, 3 * i - 1 + 1, j, j + 1,
    j + i, 3 * i - 1 + 3, j + 2 * i, 3 * i - 1 + 4, 3 * i - 1 + 2]) := by mvtab
  obtain ⟨q, q1, q2, qu, qa⟩ := G7 htf hcn hD (hL.toM hf) (hL.tw hf htf (by decide) hx)
    (hL.tw hf htf (by decide) hy) hn
  change H.Adj q (f (3 * i - 1 + 3)) at qu
  change H.Adj q (f (3 * i - 1 + 0)) at qa
  have hfx : VCopy H i μ ν (NG.repl f (j + i) x) := NG.Hom.repl (G := vNG i μ ν hi) hf hx
  have hfy : VCopy H i μ ν (NG.repl f (j + 2 * i) y) := NG.Hom.repl (G := vNG i μ ν hi) hf hy
  have hG : ∀ t, j + i + 1 ≤ t → t < 2 * i → VVal i μ ν t → H.Adj q (f t) := fun t h1 h2 h3 => by
    have := V20a htf hcn hD hi hfx (q := q) (by rw [NG.repl_ne _ (by omega)]; exact qa)
      (by rw [NG.repl_ne _ (by omega)]; exact qu) (j := j + i) (by omega)
      (by rw [NG.repl_eq]; exact q1) (t := t) (by omega) h2 h3
    rwa [NG.repl_ne _ (by omega)] at this
  have hB : ∀ t, 2 * i ≤ t → t + 1 ≤ j + 2 * i → H.Adj q (f t) := fun t h1 h2 => by
    have := V20b htf hcn hD hi hfy (q := q) (by rw [NG.repl_ne _ (by omega)]; exact qa)
      (by rw [NG.repl_ne _ (by omega)]; exact qu) (j := j + 2 * i) (by omega)
      (by rw [NG.repl_eq]; exact q2) (t := t) h1 (by omega)
    rwa [NG.repl_ne _ (by omega)] at this
  have hF := hf.ins hi (P1 := j + 1) (P2 := j + i + 2) (P3 := j + 2 * i + 2) (z1 := q) (z2 := x)
    (z3 := y) (by omega) (by omega) (by omega) (by omega) (by omega) (holdGB hi hj)
    (by
      intro n hn a1 a2 a3 hv h
      have c := insG_cases (by omega) (by omega) a1 a2 a3
      generalize insG _ _ _ n = g at c hv ⊢
      rw [VA_GG (by omega) (by omega)] at h
      by_cases hgi : g < 2 * i
      · exact hG g (by omega) hgi hv
      · exact hB g (by omega) (by omega))
    (by hztw hx) (by hztw hy)
    ⟨qa, qu⟩ ⟨(hx _ (by vval)).mpr (by vadj), (hx _ (by vval)).mpr (by vadj)⟩
    ⟨(hy _ (by vval)).mpr (by vadj), (hy _ (by vval)).mpr (by vadj)⟩
    (fun _ => q1) (fun _ => q2) (fun h => by rw [VA_GG (by omega) (by omega)] at h; omega)
  have := hmax _ _ _ _ (by omega) hF
  cases μ <;> cases ν <;> simp [vsize] at this

/-- **W27 (RB)**: twins of the ends of a short red–blue edge `j + 1, j + 2i` (`j ≤ i − 2`) are
adjacent. -/
theorem W27RB {j : ℕ} (hj : j + 2 ≤ i) {x y : V} (hx : VTw H i μ ν f x (j + 1))
    (hy : VTw H i μ ν f y (j + 2 * i)) : H.Adj x y := by
  by_contra hn
  have hL : MV i μ ν (mtab [3 * i - 1 + 0, j + 1, j, 3 * i - 1 + 1, 3 * i - 1 + 6, 3 * i - 1 + 5,
    3 * i - 1 + 2, 3 * i - 1 + 4, j + 2 * i, 3 * i - 1 + 3, j + i]) := by mvtab
  obtain ⟨q, q1, q2, qv, qb⟩ := G6 htf hcn hD (hL.toM hf) (hL.tw hf htf (by decide) hx)
    (hL.tw hf htf (by decide) hy) hn
  change H.Adj q (f (3 * i - 1 + 1)) at qv
  change H.Adj q (f (3 * i - 1 + 4)) at qb
  have hfx : VCopy H i μ ν (NG.repl f (j + 1) x) := NG.Hom.repl (G := vNG i μ ν hi) hf hx
  have hfy : VCopy H i μ ν (NG.repl f (j + 2 * i) y) := NG.Hom.repl (G := vNG i μ ν hi) hf hy
  have hR : ∀ t, t ≤ j → H.Adj q (f t) := fun t h1 => by
    have := V17a htf hcn hD hi hfx (q := q) (by rw [NG.repl_ne _ (by omega)]; exact qb)
      (by rw [NG.repl_ne _ (by omega)]; exact qv) (j := j + 1) (by omega)
      (by rw [NG.repl_eq]; exact q1) (t := t) (by omega)
    rwa [NG.repl_ne _ (by omega)] at this
  have hB : ∀ t, j + 2 * i + 1 ≤ t → t < 3 * i - 1 → H.Adj q (f t) := fun t h1 h2 => by
    have := V17b htf hcn hD hi hfy (q := q) (by rw [NG.repl_ne _ (by omega)]; exact qb)
      (by rw [NG.repl_ne _ (by omega)]; exact qv) (j := j + 2 * i) (by omega)
      (by rw [NG.repl_eq]; exact q2) (t := t) (by omega) h2
    rwa [NG.repl_ne _ (by omega)] at this
  have hF := hf.ins hi (P1 := j + 1) (P2 := j + i + 2) (P3 := j + 2 * i + 3) (z1 := x) (z2 := q)
    (z3 := y) (by omega) (by omega) (by omega) (by omega) (by omega) (holdRB hi hj)
    (by hztw hx)
    (by
      intro n hn a1 a2 a3 hv h
      have c := insG_cases (by omega) (by omega) a1 a2 a3
      generalize insG _ _ _ n = g at c hv ⊢
      rw [VA_GG (by omega) (by omega)] at h
      by_cases hgi : g ≤ j
      · exact hR g hgi
      · exact hB g (by omega) (by omega))
    (by hztw hy)
    ⟨(hx _ (by vval)).mpr (by vadj), (hx _ (by vval)).mpr (by vadj)⟩ ⟨qb, qv⟩
    ⟨(hy _ (by vval)).mpr (by vadj), (hy _ (by vval)).mpr (by vadj)⟩
    (fun _ => q1.symm) (fun h => by rw [VA_GG (by omega) (by omega)] at h; omega) (fun _ => q2)
  have := hmax _ _ _ _ (by omega) hF
  cases μ <;> cases ν <;> simp [vsize] at this

end W27

/-! ### W28: the edges at the outer vertices, via `Γ(π)` -/

/-- the Grötzsch labelling `Γ(π_j)` for the colour `φ` (`0, 1, 2` = red, green, blue) -/
def ptab (φ i j : ℕ) : List ℕ :=
  match φ with
  | 0 => [3 * i - 1 + 0, j, j + 1, 3 * i - 1 + 5, 3 * i - 1 + 6, 3 * i - 1 + 1, 3 * i - 1 + 4,
      3 * i - 1 + 2, j + i, 3 * i - 1 + 3, j + 2 * i]
  | 1 => [3 * i - 1 + 4, j, j + 1, 3 * i - 1 + 3, 3 * i - 1 + 6, 3 * i - 1 + 5, 3 * i - 1 + 2,
      3 * i - 1 + 0, j + i, 3 * i - 1 + 1, j + 1 - i]
  | _ => [3 * i - 1 + 2, j, j + 1, 3 * i - 1 + 1, 3 * i - 1 + 6, 3 * i - 1 + 3, 3 * i - 1 + 0,
      3 * i - 1 + 4, j + 1 - 2 * i, 3 * i - 1 + 5, j + 1 - i]

theorem MV_R {i j : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (hj : j + 2 ≤ i) : MV i μ ν (mtab (ptab 0 i j)) := by
  simp only [ptab]; mvtab

theorem MV_G {i j : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (hj : i ≤ j) (hj' : j + 2 ≤ 2 * i)
    (hv : VVal i μ ν (j + 1)) : MV i μ ν (mtab (ptab 1 i j)) := by
  simp only [ptab]; mvtab

theorem MV_B {i j : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (hj : 2 * i ≤ j) (hj' : j + 2 < 3 * i) :
    MV i μ ν (mtab (ptab 2 i j)) := by
  simp only [ptab]; mvtab

section W28core
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hcn hD

/-- **W28 (ii)** core: in `Γ(g)`, twins of `c` and `a_k` are adjacent (G5). -/
theorem W28_ii {i : ℕ} {μ ν : Bool} {g : ℕ → ℕ} (hg : MV i μ ν g) {k : ℕ} (hk : k < 5) :
    VET H i μ ν (g 0) (g (1 + k)) := by
  intro f hf x y hx hy
  interval_cases k
  · exact (G5 htf hcn hD (hg.toM hf) (hg.tw hf htf (by decide) hy)
      (hg.tw hf htf (by decide) hx)).symm
  · have h' := hg.rot
    exact (G5 htf hcn hD (h'.toM hf) (h'.tw hf htf (k := 1) (by decide) hy)
      (h'.tw hf htf (k := 0) (by decide) hx)).symm
  · have h' := hg.rot.rot
    exact (G5 htf hcn hD (h'.toM hf) (h'.tw hf htf (k := 1) (by decide) hy)
      (h'.tw hf htf (k := 0) (by decide) hx)).symm
  · have h' := hg.rot.rot.rot
    exact (G5 htf hcn hD (h'.toM hf) (h'.tw hf htf (k := 1) (by decide) hy)
      (h'.tw hf htf (k := 0) (by decide) hx)).symm
  · have h' := hg.rot.rot.rot.rot
    exact (G5 htf hcn hD (h'.toM hf) (h'.tw hf htf (k := 1) (by decide) hy)
      (h'.tw hf htf (k := 0) (by decide) hx)).symm

/-- **W28 (iii)** core: (Max); in `Γ(g)` with `a_3 = x`, twins of `a_0 ∈ Γ` and `b_3` are adjacent
(G6 for `k = 0, ε = −1`, then V23 in `Ω(a_0′)`). -/
theorem W28_iii {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (hmax : VMax H i μ ν) {g : ℕ → ℕ}
    (hg : MV i μ ν g) (h4 : g 4 = 3 * i - 1 + 6) (h1 : g 1 < 3 * i - 1) (h10 : g 10 < 3 * i - 1)
    (hc : vcol i (g 1) ≠ vcol i (g 10)) : VET H i μ ν (g 1) (g 9) := by
  intro f hf x y hx hy
  by_contra hn
  have h' := hg.refl
  obtain ⟨q, q1, q2, qx, qp⟩ := G6 htf hcn hD (h'.toM hf) (h'.tw hf htf (k := 1) (by decide) hx)
    (h'.tw hf htf (k := 8) (by decide) hy) hn
  change H.Adj q (f (g 4)) at qx
  change H.Adj q (f (g 10)) at qp
  have hv1 : VVal i μ ν (g 1) := (hg 1 0 (by decide) (by decide) (by decide)).1
  have hv10 : VVal i μ ν (g 10) := (hg 10 7 (by decide) (by decide) (by decide)).1
  have hfx : VCopy H i μ ν (NG.repl f (g 1) x) := NG.Hom.repl (G := vNG i μ ν hi) hf hx
  have hne : g 10 ≠ g 1 := fun e => hc (by rw [e])
  refine V23 htf hcn hD hi hfx hmax (q := q) (Or.inl ?_) hv1 hv10 h1 h10 hc ?_ ?_
  · rw [NG.repl_ne _ (by omega), ← h4]; exact qx
  · rw [NG.repl_eq]; exact q1
  · rw [NG.repl_ne _ hne]; exact qp

end W28core

section W28col
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
variable {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool}
include htf hcn hD hi

/-- (ii) for `a`: twins of `a` and of any neighbour of `a` are adjacent -/
theorem W28a {t : ℕ} (htv : VVal i μ ν t) (h : VA i (3 * i - 1 + 0) t) :
    VET H i μ ν (3 * i - 1 + 0) t := by
  rcases VVal_cases htv with ht | ⟨k, hk, rfl⟩
  · rw [VA_TG ht] at h
    by_cases h2 : t + 2 ≤ i
    · exact W28_ii htf hcn hD (MV_R (μ := μ) (ν := ν) hi h2) (k := 0) (by decide)
    · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      exact W28_ii htf hcn hD (MV_R (μ := μ) (ν := ν) hi (j := j) (by omega)) (k := 1) (by decide)
  · rw [VA_TT _ _ (by omega) hk] at h
    have hR := MV_R (μ := μ) (ν := ν) hi (j := 0) (by omega)
    interval_cases k <;> simp [topAdj, pairIn, vegaTop] at h
    · exact W28_ii htf hcn hD hR (k := 4) (by decide)
    · exact W28_ii htf hcn hD hR (k := 2) (by decide)
    · exact W28_ii htf hcn hD hR (k := 3) (by decide)

/-- (ii) for `b` (green has paths) -/
theorem W28b (hpG : ν = false ∨ 3 ≤ i) {t : ℕ} (htv : VVal i μ ν t)
    (h : VA i (3 * i - 1 + 4) t) : VET H i μ ν (3 * i - 1 + 4) t := by
  rcases VVal_cases htv with ht | ⟨k, hk, rfl⟩
  · rw [VA_TG ht] at h
    by_cases h2 : t + 2 ≤ 2 * i ∧ VVal i μ ν (t + 1)
    · exact W28_ii htf hcn hD (MV_G hi (j := t) (by omega) h2.1 h2.2) (k := 0) (by decide)
    · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      have : i ≤ j := by
        by_contra hc
        apply h2
        refine ⟨by omega, ?_⟩
        rcases hpG with hν | h3
        · exact VVal.mkν hν (by omega) (by omega)
        · exact VVal.mk (by omega) (by omega) (by omega)
      exact W28_ii htf hcn hD (MV_G hi (j := j) this (by omega) htv) (k := 1) (by decide)
  · rw [VA_TT _ _ (by omega) hk] at h
    obtain ⟨j, hj1, hj2, hjv⟩ : ∃ j, i ≤ j ∧ j + 2 ≤ 2 * i ∧ VVal i μ ν (j + 1) := by
      rcases hpG with hν | h3
      · exact ⟨i, le_rfl, by omega, VVal.mkν hν (by omega) (by omega)⟩
      · exact ⟨i, le_rfl, by omega, VVal.mk (by omega) (by omega) (by omega)⟩
    have hG := MV_G hi hj1 hj2 hjv
    interval_cases k <;> simp [topAdj, pairIn, vegaTop] at h
    · exact W28_ii htf hcn hD hG (k := 2) (by decide)
    · exact W28_ii htf hcn hD hG (k := 4) (by decide)
    · exact W28_ii htf hcn hD hG (k := 3) (by decide)

/-- (ii) for `c` (blue has paths: `i ≥ 3`) -/
theorem W28c (h3 : 3 ≤ i) {t : ℕ} (htv : VVal i μ ν t) (h : VA i (3 * i - 1 + 2) t) :
    VET H i μ ν (3 * i - 1 + 2) t := by
  rcases VVal_cases htv with ht | ⟨k, hk, rfl⟩
  · rw [VA_TG ht] at h
    by_cases h2 : t + 2 < 3 * i
    · exact W28_ii htf hcn hD (MV_B (μ := μ) (ν := ν) hi (j := t) (by omega) h2) (k := 0)
        (by decide)
    · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      exact W28_ii htf hcn hD (MV_B (μ := μ) (ν := ν) hi (j := j) (by omega) (by omega)) (k := 1)
        (by decide)
  · rw [VA_TT _ _ (by omega) hk] at h
    have hB := MV_B (μ := μ) (ν := ν) hi (j := 2 * i) (by omega) (by omega)
    interval_cases k <;> simp [topAdj, pairIn, vegaTop] at h
    · exact W28_ii htf hcn hD hB (k := 2) (by decide)
    · exact W28_ii htf hcn hD hB (k := 4) (by decide)
    · exact W28_ii htf hcn hD hB (k := 3) (by decide)

variable (hmax : VMax H i μ ν)
include hmax

/-- (iii) for `u`: twins of a red vertex and of `u` are adjacent -/
theorem W28u {p : ℕ} (hp : p < i) : VET H i μ ν p (3 * i - 1 + 3) := by
  by_cases h2 : p + 2 ≤ i
  · exact W28_iii htf hcn hD hi hmax (MV_R hi h2) rfl (show p < 3 * i - 1 by omega)
      (show p + 2 * i < 3 * i - 1 by omega)
      (show vcol i p ≠ vcol i (p + 2 * i) by simp only [vcol]; split_ifs <;> omega)
  · obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    exact W28_iii htf hcn hD hi hmax (MV_R (μ := μ) (ν := ν) hi (j := j) (by omega)).rot.refl rfl
      (show j + 1 < 3 * i - 1 by omega) (show j + i < 3 * i - 1 by omega)
      (show vcol i (j + 1) ≠ vcol i (j + i) by simp only [vcol]; split_ifs <;> omega)

/-- (iii) for `v` (green has paths) -/
theorem W28v (hpG : ν = false ∨ 3 ≤ i) {p : ℕ} (hp : i ≤ p) (hp' : p < 2 * i)
    (hpv : VVal i μ ν p) : VET H i μ ν p (3 * i - 1 + 1) := by
  by_cases h2 : p + 2 ≤ 2 * i ∧ VVal i μ ν (p + 1)
  · exact W28_iii htf hcn hD hi hmax (MV_G hi (j := p) hp h2.1 h2.2) rfl
      (show p < 3 * i - 1 by omega) (show p + 1 - i < 3 * i - 1 by omega)
      (show vcol i p ≠ vcol i (p + 1 - i) by simp only [vcol]; split_ifs <;> omega)
  · obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    have : i ≤ j := by
      by_contra hc
      apply h2
      refine ⟨by omega, ?_⟩
      rcases hpG with hν | h3
      · exact VVal.mkν hν (by omega) (by omega)
      · exact VVal.mk (by omega) (by omega) (by omega)
    exact W28_iii htf hcn hD hi hmax (MV_G hi (j := j) this (by omega) hpv).rot.refl rfl
      (show j + 1 < 3 * i - 1 by omega) (show j + i < 3 * i - 1 by omega)
      (show vcol i (j + 1) ≠ vcol i (j + i) by simp only [vcol]; split_ifs <;> omega)

/-- (iii) for `w` (`i ≥ 3`) -/
theorem W28w (h3 : 3 ≤ i) {p : ℕ} (hp : 2 * i ≤ p) (hp' : p < 3 * i - 1) :
    VET H i μ ν p (3 * i - 1 + 5) := by
  by_cases h2 : p + 2 < 3 * i
  · exact W28_iii htf hcn hD hi hmax (MV_B hi (j := p) hp h2) rfl
      (show p < 3 * i - 1 by omega) (show p + 1 - i < 3 * i - 1 by omega)
      (show vcol i p ≠ vcol i (p + 1 - i) by simp only [vcol]; split_ifs <;> omega)
  · obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    exact W28_iii htf hcn hD hi hmax (MV_B (μ := μ) (ν := ν) hi (j := j) (by omega)
      (by omega)).rot.refl rfl
      (show j + 1 < 3 * i - 1 by omega) (show j + 1 - 2 * i < 3 * i - 1 by omega)
      (show vcol i (j + 1) ≠ vcol i (j + 1 - 2 * i) by simp only [vcol]; split_ifs <;> omega)

end W28col

section W28gam
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
variable {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (hmax : VMax H i μ ν)
include htf hcn hD hi hmax

/-- **W26 + W27**: the twin property for every edge of `Γ` -/
theorem W28gam {s t : ℕ} (hs : s < 3 * i - 1) (ht : t < 3 * i - 1) (hsv : VVal i μ ν s)
    (htv : VVal i μ ν t) (h : VA i s t) : VET H i μ ν s t := by
  wlog hlt : s < t generalizing s t
  · exact (this ht hs htv hsv (VA_symm h) (by have := h.1; omega)).symm
  rw [VA_GG hs ht] at h
  by_cases hsR : s < i
  · by_cases htG : t < 2 * i
    · by_cases hl : s + i < t
      · intro f hf x y hx hy; exact W26RG htf hcn hD hi hf hsR htG hl hx hy
      obtain rfl : t = s + i := by omega
      by_cases h2 : s + 2 ≤ i
      · intro f hf x y hx hy; exact W27RG htf hcn hD hi hmax hf h2 hx hy
      · -- `(i − 1, 2i − 1)`, `ν = 0`: `τ_0` and `(0, i)`
        obtain rfl : s = i - 1 := by omega
        cases ν
        · have e1 : tau0 i i = i - 1 := by
            rw [tau0, vmap_G _ _ (by omega), if_pos (by omega)]; omega
          have e2 : tau0 i 0 = i - 1 + i := by
            rw [tau0, vmap_G _ _ (by omega), if_pos (by omega)]; omega
          refine VET.of_iso hi (tau0_iso hi μ) (s' := i) (t' := 0) (by vval) (by vval) e1 e2 ?_
          intro f hf x y hx hy
          exact (W27RG htf hcn hD hi hmax hf (j := 0) (by omega) hy (by simpa using hx)).symm
        · exact absurd ⟨rfl, by omega⟩ htv.2.2
    · by_cases hl : t + 2 ≤ s + 2 * i
      · intro f hf x y hx hy; exact W26RB htf hcn hD hi hf (by omega) hl hsR hx hy
      obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
      obtain rfl : t = j + 2 * i := by omega
      intro f hf x y hx hy; exact W27RB htf hcn hD hi hmax hf (by omega) hx hy
  · by_cases hsG : s < 2 * i
    · by_cases hl : s + i < t
      · intro f hf x y hx hy; exact W26GB htf hcn hD hi hf (by omega) ht hl hx hy
      obtain ⟨j, rfl⟩ : ∃ j, s = j + i := ⟨s - i, by omega⟩
      obtain rfl : t = j + 2 * i := by omega
      intro f hf x y hx hy; exact W27GB htf hcn hD hi hmax hf (by omega) hx hy
    · omega

end W28gam

/-! ### W28: assembly -/

theorem sig_T {i : ℕ} (k : ℕ) : sig i (3 * i - 1 + k) = 3 * i - 1 + tabS k := vmap_T _ _ _ _

/-- the twin property for all edges, from the edges at the outer vertices `a, b, c, u, v, w`, the
Γ-edges and `xy` (`y u_φ` by `σ`) -/
theorem VETall_of {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool}
    (hA : ∀ t, VVal i μ ν t → VA i (3 * i - 1 + 0) t → VET H i μ ν (3 * i - 1 + 0) t)
    (hB : ∀ t, VVal i μ ν t → VA i (3 * i - 1 + 4) t → VET H i μ ν (3 * i - 1 + 4) t)
    (hC : ∀ t, VVal i μ ν t → VA i (3 * i - 1 + 2) t → VET H i μ ν (3 * i - 1 + 2) t)
    (hU : ∀ p, p < i → VET H i μ ν p (3 * i - 1 + 3))
    (hV : ∀ p, i ≤ p → p < 2 * i → VVal i μ ν p → VET H i μ ν p (3 * i - 1 + 1))
    (hW : ∀ p, 2 * i ≤ p → p < 3 * i - 1 → VET H i μ ν p (3 * i - 1 + 5))
    (hΓ : ∀ s t, s < 3 * i - 1 → t < 3 * i - 1 → VVal i μ ν s → VVal i μ ν t → VA i s t →
      VET H i μ ν s t)
    (hxy : μ = false → VET H i μ ν (3 * i - 1 + 6) (3 * i - 1 + 7)) : VETall H i μ ν := by
  -- `Γ`–outer
  have go : ∀ p k, p < 3 * i - 1 → k < 8 → VVal i μ ν p → VVal i μ ν (3 * i - 1 + k) →
      VA i p (3 * i - 1 + k) → VET H i μ ν p (3 * i - 1 + k) := by
    intro p k hp hk hpv hkv h
    have h' := h
    rw [VA_GT hp] at h'
    rcases h' with ⟨rfl | rfl, h2⟩ | ⟨rfl | rfl, h2⟩ | ⟨rfl | rfl, h2⟩
    · exact (hA p hpv (VA_symm h)).symm
    · exact hU p h2
    · exact (hB p hpv (VA_symm h)).symm
    · exact hV p h2.1 h2.2 hpv
    · exact (hC p hpv (VA_symm h)).symm
    · exact hW p h2 hp
  -- `y u_φ` from `x a_φ` by `σ`
  have hy : ∀ k, k < 6 → VVal i μ ν (3 * i - 1 + 7) → VA i (3 * i - 1 + 7) (3 * i - 1 + k) →
      VET H i μ ν (3 * i - 1 + 7) (3 * i - 1 + k) := by
    intro k hk hyv h
    have hμ : μ = false := by
      cases μ
      · rfl
      · exact (hyv.2.1 ⟨rfl, rfl⟩).elim
    subst hμ
    rw [VA_TT _ _ (by omega) (by omega)] at h
    interval_cases k <;> simp [topAdj, pairIn, vegaTop] at h
    · refine VET.of_iso hi (sig_iso hi ν) (s' := 3 * i - 1 + 6) (t' := 3 * i - 1 + 4) (by vval)
        (by vval) (sig_T 6) (sig_T 4) ((hB _ (by vval) (by vadj)).symm)
    · refine VET.of_iso hi (sig_iso hi ν) (s' := 3 * i - 1 + 6) (t' := 3 * i - 1 + 0) (by vval)
        (by vval) (sig_T 6) (sig_T 0) ((hA _ (by vval) (by vadj)).symm)
    · refine VET.of_iso hi (sig_iso hi ν) (s' := 3 * i - 1 + 6) (t' := 3 * i - 1 + 2) (by vval)
        (by vval) (sig_T 6) (sig_T 2) ((hC _ (by vval) (by vadj)).symm)
  intro s t hs ht h
  rcases VVal_cases hs with hs' | ⟨k, hk, rfl⟩ <;> rcases VVal_cases ht with ht' | ⟨k', hk', rfl⟩
  · exact hΓ s t hs' ht' hs ht h
  · exact go s k' hs' hk' hs ht h
  · exact (go t k ht' hk ht hs (VA_symm h)).symm
  · have h' := h
    rw [VA_TT _ _ hk hk'] at h'
    interval_cases k <;> interval_cases k' <;> simp [topAdj, pairIn, vegaTop] at h'
    all_goals first
      | exact hA _ ht h | exact hB _ ht h | exact hC _ ht h
      | exact (hA _ hs (VA_symm h)).symm | exact (hB _ hs (VA_symm h)).symm
      | exact (hC _ hs (VA_symm h)).symm
      | exact hy _ (by omega) hs h | exact (hy _ (by omega) ht (VA_symm h)).symm
      | skip
    · have hμ : μ = false := by
        cases μ
        · rfl
        · exact (ht.2.1 ⟨rfl, rfl⟩).elim
      exact hxy hμ
    · have hμ : μ = false := by
        cases μ
        · rfl
        · exact (hs.2.1 ⟨rfl, rfl⟩).elim
      exact (hxy hμ).symm

section W28
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hcn hD

/-- the `xy` part of W26 as a twin property -/
theorem VET_xy {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (hμ : μ = false) :
    VET H i μ ν (3 * i - 1 + 6) (3 * i - 1 + 7) :=
  fun f hf x y hx hy => W26xy htf hcn hD hi hf hμ hx hy

/-- **W28 = R1** for `i ≥ 3`: (Max) ⇒ the Υ-twin property. -/
theorem W28_ge3 {i : ℕ} (hi : 3 ≤ i) {μ ν : Bool} (hmax : VMax H i μ ν) : VETall H i μ ν :=
  VETall_of (by omega)
    (fun t ht h => W28a htf hcn hD (by omega) ht h)
    (fun t ht h => W28b htf hcn hD (by omega) (Or.inr hi) ht h)
    (fun t ht h => W28c htf hcn hD (by omega) hi ht h)
    (fun p hp => W28u htf hcn hD (by omega) hmax hp)
    (fun p hp hp' hpv => W28v htf hcn hD (by omega) hmax (Or.inr hi) hp hp' hpv)
    (fun p hp hp' => W28w htf hcn hD (by omega) hmax hi hp hp')
    (fun s t hs ht hsv htv h => W28gam htf hcn hD (by omega) hmax hs ht hsv htv h)
    (VET_xy htf hcn hD (by omega))

end W28

/-! ### W28 (v): `i = 2`, the 38-entry table -/

section I2
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hcn hD

section V00
variable (hm : VMax H 2 false false)
include hm

/-- W28 (v), entry 1: `4w`, `ϱ` → `14` -/
theorem e1 : VET H 2 false false 4 10 :=
  VET.of_iso le_rfl (rho_iso false false) (s' := 4) (t' := 1) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl hm (s := 4) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 3: `cx`, `ϱ` → `02` -/
theorem e3 : VET H 2 false false 7 11 :=
  VET.of_iso le_rfl (rho_iso false false) (s' := 2) (t' := 0) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl hm (s := 2) (t := 0) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 4: `4c`, `σ` → `4w` -/
theorem e4 : VET H 2 false false 4 7 :=
  VET.of_iso le_rfl (sig_iso le_rfl false) (s' := 4) (t' := 10) (by decide) (by decide) (by decide) (by decide)
    (e1 htf hcn hD hm)
/-- W28 (v), entry 5: `cv`, `σ` → `bw` -/
theorem e5 : VET H 2 false false 7 6 :=
  VET.of_iso le_rfl (sig_iso le_rfl false) (s' := 10) (t' := 9) (by decide) (by decide) (by decide) (by decide)
    (W28b htf hcn hD le_rfl (Or.inl rfl) (t := 10) (by decide) (by decide)).symm
/-- W28 (v), entry 6: `cu`, `σ` → `aw` -/
theorem e6 : VET H 2 false false 7 8 :=
  VET.of_iso le_rfl (sig_iso le_rfl false) (s' := 10) (t' := 5) (by decide) (by decide) (by decide) (by decide)
    (W28a htf hcn hD le_rfl (t := 10) (by decide) (by decide)).symm
end V00

section V01
variable (hm : VMax H 2 false true)
include hm

/-- W28 (v), entry 10 -/
theorem e10 : VET H 2 false true 4 10 :=
  VET.of_iso le_rfl (rho_iso true false) (s' := 4) (t' := 1) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl (hm.of_eq (μ' := true) (ν' := false) rfl) (s := 4) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 11 -/
theorem e11 : VET H 2 false true 7 11 :=
  VET.of_iso le_rfl (rho_iso true false) (s' := 2) (t' := 0) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl (hm.of_eq (μ' := true) (ν' := false) rfl) (s := 2) (t := 0) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 12: `bw`, `ϱ` → `1u` in `Υ_2^{10}` -/
theorem e12 : VET H 2 false true 9 10 :=
  VET.of_iso le_rfl (rho_iso true false) (s' := 8) (t' := 1) (by decide) (by decide) (by decide) (by decide)
    (W28u htf hcn hD le_rfl (hm.of_eq (μ' := true) (ν' := false) rfl) (p := 1) (by decide)).symm
/-- W28 (v), entry 13: `yv`, `ϱ` → `3v` in `Υ_2^{10}` -/
theorem e13 : VET H 2 false true 12 6 :=
  VET.of_iso le_rfl (rho_iso true false) (s' := 3) (t' := 6) (by decide) (by decide) (by decide) (by decide)
    (W28v htf hcn hD le_rfl (hm.of_eq (μ' := true) (ν' := false) rfl) (Or.inl rfl) (p := 3) (by decide) (by decide) (by decide))
/-- W28 (v), entry 14 -/
theorem e14 : VET H 2 false true 4 7 :=
  VET.of_iso le_rfl (sig_iso le_rfl true) (s' := 4) (t' := 10) (by decide) (by decide) (by decide) (by decide)
    (e10 htf hcn hD hm)
/-- W28 (v), entry 15: `2b`, `τ_1` → `4c` -/
theorem e15 : VET H 2 false true 2 9 :=
  VET.of_iso le_rfl (tau1_iso le_rfl false) (s' := 4) (t' := 7) (by decide) (by decide) (by decide) (by decide)
    (e14 htf hcn hD hm)
/-- W28 (v), entry 16 -/
theorem e16 : VET H 2 false true 2 6 :=
  VET.of_iso le_rfl (sig_iso le_rfl true) (s' := 2) (t' := 9) (by decide) (by decide) (by decide) (by decide)
    (e15 htf hcn hD hm)
/-- W28 (v), entry 17 -/
theorem e17 : VET H 2 false true 9 8 :=
  VET.of_iso le_rfl (sig_iso le_rfl true) (s' := 6) (t' := 5) (by decide) (by decide) (by decide) (by decide)
    (W28a htf hcn hD le_rfl (t := 6) (by decide) (by decide)).symm
/-- W28 (v), entry 18 -/
theorem e18 : VET H 2 false true 7 6 :=
  VET.of_iso le_rfl (sig_iso le_rfl true) (s' := 10) (t' := 9) (by decide) (by decide) (by decide) (by decide)
    (e12 htf hcn hD hm).symm
/-- W28 (v), entry 19 -/
theorem e19 : VET H 2 false true 7 8 :=
  VET.of_iso le_rfl (sig_iso le_rfl true) (s' := 10) (t' := 5) (by decide) (by decide) (by decide) (by decide)
    (W28a htf hcn hD le_rfl (t := 10) (by decide) (by decide)).symm
/-- W28 (v), entry 20 -/
theorem e20 : VET H 2 false true 9 11 :=
  VET.of_iso le_rfl (sig_iso le_rfl true) (s' := 6) (t' := 12) (by decide) (by decide) (by decide) (by decide)
    (e13 htf hcn hD hm).symm
end V01

section V10
variable (hm : VMax H 2 true false)
include hm

/-- W28 (v), entry 23 -/
theorem e23 : VET H 2 true false 4 10 :=
  VET.of_iso le_rfl (rho_iso false true) (s' := 4) (t' := 1) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl (hm.of_eq (μ' := false) (ν' := true) rfl) (s := 4) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 25 -/
theorem e25 : VET H 2 true false 7 11 :=
  VET.of_iso le_rfl (rho_iso false true) (s' := 2) (t' := 0) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl (hm.of_eq (μ' := false) (ν' := true) rfl) (s := 2) (t := 0) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 26 -/
theorem e26 : VET H 2 true false 4 7 :=
  VET.of_iso le_rfl (rho_iso false true) (s' := 4) (t' := 2) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl (hm.of_eq (μ' := false) (ν' := true) rfl) (s := 4) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 27: `cu`, `ϱ` → `2b` in `Υ_2^{01}` -/
theorem e27 : VET H 2 true false 7 8 :=
  VET.of_iso le_rfl (rho_iso false true) (s' := 2) (t' := 9) (by decide) (by decide) (by decide) (by decide)
    (e15 htf hcn hD (hm.of_eq (μ' := false) (ν' := true) rfl))
/-- W28 (v), entry 28 -/
theorem e28 : VET H 2 true false 7 6 :=
  VET.of_iso le_rfl (tau0_iso le_rfl true) (s' := 7) (t' := 8) (by decide) (by decide) (by decide) (by decide)
    (e27 htf hcn hD hm)
end V10

section V11
variable (hm : VMax H 2 true true)
include hm

/-- W28 (v), entry 29 -/
theorem e29 : VET H 2 true true 4 10 :=
  VET.of_iso le_rfl (rho_iso true true) (s' := 4) (t' := 1) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl hm (s := 4) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 30 -/
theorem e30 : VET H 2 true true 7 11 :=
  VET.of_iso le_rfl (rho_iso true true) (s' := 2) (t' := 0) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl hm (s := 2) (t := 0) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 31 -/
theorem e31 : VET H 2 true true 4 7 :=
  VET.of_iso le_rfl (rho_iso true true) (s' := 4) (t' := 2) (by decide) (by decide) (by decide) (by decide)
    (W28gam htf hcn hD le_rfl hm (s := 4) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- W28 (v), entry 32 -/
theorem e32 : VET H 2 true true 9 10 :=
  VET.of_iso le_rfl (rho_iso true true) (s' := 8) (t' := 1) (by decide) (by decide) (by decide) (by decide)
    (W28u htf hcn hD le_rfl hm (p := 1) (by decide)).symm
/-- W28 (v), entry 33 -/
theorem e33 : VET H 2 true true 2 9 :=
  VET.of_iso le_rfl (tau1_iso le_rfl true) (s' := 4) (t' := 7) (by decide) (by decide) (by decide) (by decide)
    (e31 htf hcn hD hm)
/-- W28 (v), entry 34 -/
theorem e34 : VET H 2 true true 7 8 :=
  VET.of_iso le_rfl (rho_iso true true) (s' := 2) (t' := 9) (by decide) (by decide) (by decide) (by decide)
    (e33 htf hcn hD hm)
/-- W28 (v), entry 35 -/
theorem e35 : VET H 2 true true 7 6 :=
  VET.of_iso le_rfl (tau1_iso le_rfl true) (s' := 9) (t' := 10) (by decide) (by decide) (by decide) (by decide)
    (e32 htf hcn hD hm)
/-- W28 (v), entry 36 -/
theorem e36 : VET H 2 true true 9 11 :=
  VET.of_iso le_rfl (tau1_iso le_rfl true) (s' := 7) (t' := 11) (by decide) (by decide) (by decide) (by decide)
    (e30 htf hcn hD hm)
/-- W28 (v), entry 37 -/
theorem e37 : VET H 2 true true 9 8 :=
  VET.of_iso le_rfl (tau1_iso le_rfl true) (s' := 7) (t' := 8) (by decide) (by decide) (by decide) (by decide)
    (e34 htf hcn hD hm)
/-- W28 (v), entry 38 -/
theorem e38 : VET H 2 true true 2 6 :=
  VET.of_iso le_rfl (tau1_iso le_rfl true) (s' := 4) (t' := 10) (by decide) (by decide) (by decide) (by decide)
    (e29 htf hcn hD hm)
end V11

end I2

theorem nbr_c2 : ∀ μ ν : Bool, ∀ t, t < 13 → VVal 2 μ ν t → VA 2 7 t →
    t = 4 ∨ t = 6 ∨ t = 8 ∨ t = 11 := by decide

theorem nbr_b2 : ∀ μ : Bool, ∀ t, t < 13 → VVal 2 μ true t → VA 2 9 t →
    t = 2 ∨ t = 8 ∨ t = 10 ∨ t = 11 := by decide

section I2all
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hcn hD

theorem W28_00 (hm : VMax H 2 false false) : VETall H 2 false false :=
  VETall_of le_rfl (fun t ht h => W28a htf hcn hD le_rfl ht h)
    (fun t ht h => W28b htf hcn hD le_rfl (Or.inl rfl) ht h)
    (fun t ht h => by
      rcases nbr_c2 _ _ t ht.1 ht h with rfl | rfl | rfl | rfl
      · exact (e4 htf hcn hD hm).symm
      · exact e5 htf hcn hD hm
      · exact e6 htf hcn hD hm
      · exact e3 htf hcn hD hm)
    (fun p hp => W28u htf hcn hD le_rfl hm hp)
    (fun p hp hp' hpv => W28v htf hcn hD le_rfl hm (Or.inl rfl) hp hp' hpv)
    (fun p hp hp' => by obtain rfl : p = 4 := by omega
                        exact e1 htf hcn hD hm)
    (fun s t hs ht hsv htv h => W28gam htf hcn hD le_rfl hm hs ht hsv htv h)
    (VET_xy htf hcn hD le_rfl)

theorem W28_10 (hm : VMax H 2 true false) : VETall H 2 true false :=
  VETall_of le_rfl (fun t ht h => W28a htf hcn hD le_rfl ht h)
    (fun t ht h => W28b htf hcn hD le_rfl (Or.inl rfl) ht h)
    (fun t ht h => by
      rcases nbr_c2 _ _ t ht.1 ht h with rfl | rfl | rfl | rfl
      · exact (e26 htf hcn hD hm).symm
      · exact e28 htf hcn hD hm
      · exact e27 htf hcn hD hm
      · exact e25 htf hcn hD hm)
    (fun p hp => W28u htf hcn hD le_rfl hm hp)
    (fun p hp hp' hpv => W28v htf hcn hD le_rfl hm (Or.inl rfl) hp hp' hpv)
    (fun p hp hp' => by obtain rfl : p = 4 := by omega
                        exact e23 htf hcn hD hm)
    (fun s t hs ht hsv htv h => W28gam htf hcn hD le_rfl hm hs ht hsv htv h)
    (fun h => absurd h (by decide))

theorem W28_01 (hm : VMax H 2 false true) : VETall H 2 false true :=
  VETall_of le_rfl (fun t ht h => W28a htf hcn hD le_rfl ht h)
    (fun t ht h => by
      rcases nbr_b2 _ t ht.1 ht h with rfl | rfl | rfl | rfl
      · exact (e15 htf hcn hD hm).symm
      · exact e17 htf hcn hD hm
      · exact e12 htf hcn hD hm
      · exact e20 htf hcn hD hm)
    (fun t ht h => by
      rcases nbr_c2 _ _ t ht.1 ht h with rfl | rfl | rfl | rfl
      · exact (e14 htf hcn hD hm).symm
      · exact e18 htf hcn hD hm
      · exact e19 htf hcn hD hm
      · exact e11 htf hcn hD hm)
    (fun p hp => W28u htf hcn hD le_rfl hm hp)
    (fun p hp hp' hpv => by
      obtain rfl : p = 2 := by
        by_contra hc; exact hpv.2.2 ⟨rfl, by omega⟩
      exact e16 htf hcn hD hm)
    (fun p hp hp' => by obtain rfl : p = 4 := by omega
                        exact e10 htf hcn hD hm)
    (fun s t hs ht hsv htv h => W28gam htf hcn hD le_rfl hm hs ht hsv htv h)
    (VET_xy htf hcn hD le_rfl)

theorem W28_11 (hm : VMax H 2 true true) : VETall H 2 true true :=
  VETall_of le_rfl (fun t ht h => W28a htf hcn hD le_rfl ht h)
    (fun t ht h => by
      rcases nbr_b2 _ t ht.1 ht h with rfl | rfl | rfl | rfl
      · exact (e33 htf hcn hD hm).symm
      · exact e37 htf hcn hD hm
      · exact e32 htf hcn hD hm
      · exact e36 htf hcn hD hm)
    (fun t ht h => by
      rcases nbr_c2 _ _ t ht.1 ht h with rfl | rfl | rfl | rfl
      · exact (e31 htf hcn hD hm).symm
      · exact e35 htf hcn hD hm
      · exact e34 htf hcn hD hm
      · exact e30 htf hcn hD hm)
    (fun p hp => W28u htf hcn hD le_rfl hm hp)
    (fun p hp hp' hpv => by
      obtain rfl : p = 2 := by
        by_contra hc; exact hpv.2.2 ⟨rfl, by omega⟩
      exact e38 htf hcn hD hm)
    (fun p hp hp' => by obtain rfl : p = 4 := by omega
                        exact e29 htf hcn hD hm)
    (fun s t hs ht hsv htv h => W28gam htf hcn hD le_rfl hm hs ht hsv htv h)
    (fun h => absurd h (by decide))

/-- **W28** (twin lemma; [LPR 4.28]) = **R1**: (Max) ⇒ `H` has the `Υ_i^{μν}`-twin property. -/
theorem W28 {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (hmax : VMax H i μ ν) : VETall H i μ ν := by
  rcases Nat.lt_or_ge i 3 with h | h
  · obtain rfl : i = 2 := by omega
    cases μ <;> cases ν
    · exact W28_00 htf hcn hD hmax
    · exact W28_01 htf hcn hD hmax
    · exact W28_10 htf hcn hD hmax
    · exact W28_11 htf hcn hD hmax
  · exact W28_ge3 htf hcn hD h hmax

/-- R1 in the form used by `Copies.lean` -/
theorem R1 {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (hmax : VMax H i μ ν) :
    NG.TwinProp (vNG i μ ν hi) H :=
  (W28 htf hcn hD hi hmax).twinProp hi

end I2all

end ZoomN3
