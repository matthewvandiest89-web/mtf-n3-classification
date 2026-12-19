/-
The Grötzsch graph `M` in the Mycielski labelling of [LPR §4.3] (paper Appendix A.4):
names `c = 0`, `a_k = 1 + k`, `b_k = 6 + k` (`k ∈ ℤ/5`); edges `a_k c`, `a_k b_{k±2}`, `b_k b_{k+2}`.
Copies are edge-preserving maps `MHom` (not necessarily injective).  **Lemma B** (beautiful lemma,
paper Lemma A.5, [LPR, Lemma 4.4]) is proved for every edge-preserving map.
-/
import ZoomN3.Tools

namespace ZoomN3

/-- the 20 edges of `M` -/
def mE : List (ℕ × ℕ) :=
  [(1, 0), (1, 8), (1, 9), (6, 8), (2, 0), (2, 9), (2, 10), (7, 9), (3, 0), (3, 10), (3, 6), (8, 10),
   (4, 0), (4, 6), (4, 7), (9, 6), (5, 0), (5, 7), (5, 8), (10, 7)]

/-- adjacency in `M` -/
def mA (p q : ℕ) : Bool := Kof mE p q

/-- names: `a k`, `b k` (indices mod 5) -/
def ma (k : ℕ) : ℕ := 1 + k % 5
def mb (k : ℕ) : ℕ := 6 + k % 5

variable {V : Type} {H : SimpleGraph V}

/-- an edge-preserving map from `M` (on names) to `H` -/
def MHom (H : SimpleGraph V) (f : ℕ → V) : Prop := ∀ e ∈ mE, H.Adj (f e.1) (f e.2)

theorem MHom.adj {f : ℕ → V} (hf : MHom H f) {p q : ℕ} (h : mA p q = true) : H.Adj (f p) (f q) :=
  Kof_sound hf h

theorem MHom.comp {f : ℕ → V} (hf : MHom H f) (g : ℕ → ℕ)
    (hg : mE.all (fun e => mA (g e.1) (g e.2)) = true) : MHom H (f ∘ g) := by
  intro e he
  exact hf.adj (List.all_eq_true.mp hg e he)

/-- the rotation `k ↦ k + 1` -/
def mRot (p : ℕ) : ℕ := if p = 0 then 0 else if p ≤ 5 then 1 + p % 5 else 6 + (p - 5) % 5
/-- the reflection `k ↦ −k` -/
def mRefl (p : ℕ) : ℕ := if p = 0 then 0 else if p ≤ 5 then 1 + (6 - p) % 5 else 6 + (11 - p) % 5

theorem MHom.rot {f : ℕ → V} (hf : MHom H f) : MHom H (f ∘ mRot) := hf.comp _ (by decide)
theorem MHom.refl {f : ℕ → V} (hf : MHom H f) : MHom H (f ∘ mRefl) := hf.comp _ (by decide)

/-- `M` has common neighbours and no twins, on names `< 11` -/
theorem mA_common : ∀ p, p < 11 → ∀ q, q < 11 → p ≠ q → mA p q = false →
    ∃ z, z < 11 ∧ mA p z = true ∧ mA q z = true := by decide

theorem mA_twin : ∀ p, p < 11 → ∀ q, q < 11 → p ≠ q → ∃ z, z < 11 ∧ mA p z ≠ mA q z := by
  decide

theorem mA_symm (p q : ℕ) : mA p q = mA q p := by
  unfold mA Kof; congr 1; funext e; rw [Bool.or_comm]

theorem mA_irrefl : ∀ p, p < 11 → mA p p = false := by decide

/-- an edge-preserving map is induced on non-edges -/
theorem MHom.nadj {f : ℕ → V} (hf : MHom H f) (htf : TriFree H) {p q : ℕ} (hp : p < 11)
    (hq : q < 11) (hpq : p ≠ q) (h : mA p q = false) : ¬ H.Adj (f p) (f q) := fun he => by
  obtain ⟨z, -, h1, h2⟩ := mA_common p hp q hq hpq h
  exact htf _ _ _ he (hf.adj h2) (hf.adj h1)

theorem MHom.adj_iff {f : ℕ → V} (hf : MHom H f) (htf : TriFree H) {p q : ℕ} (hp : p < 11)
    (hq : q < 11) : H.Adj (f p) (f q) ↔ mA p q = true := by
  refine ⟨fun he => ?_, hf.adj⟩
  by_contra hn
  rw [Bool.not_eq_true] at hn
  by_cases hpq : p = q
  · subst hpq; exact H.loopless.irrefl _ he
  · exact hf.nadj htf hp hq hpq hn he

/-! ### Lemma B -/

section LemmaB
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hcn hD

theorem lemmaB1 {f : ℕ → V} (hf : MHom H f) {q : V} (h0 : H.Adj q (f 1)) (h2 : H.Adj q (f 3)) :
    H.Adj q (f 2) := by
  by_contra hn
  have hne : q ≠ f 2 := by
    rintro rfl
    exact htf _ _ _ h0 (hf.adj (p := 1) (q := 0) (by decide))
      (hf.adj (p := 2) (q := 0) (by decide))
  obtain ⟨z, hzq, hz2⟩ := hcn _ _ hne hn
  have hfa := fun p q (h : mA p q = true) => hf.adj h
  obtain ⟨b', T, hT, hb⟩ := dm_list 4 hD (by norm_num) le_rfl htf
    [f 0, f 1, f 2, f 3, f 5, f 6, f 7, f 8, f 9, f 10, q, z] q
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (1, 8), (2, 8), (2, 9), (3, 5), (3, 9), (4, 6), (4, 7),
     (5, 7), (5, 8), (6, 8), (6, 9), (7, 9), (10, 1), (10, 3), (10, 11), (11, 2)]
    (by lbl_simp; lbl_close hfa) [[1, 4, 5, 9, 11]] (by decide +kernel)
  lbl_simp at hT
  subst hT
  lbl_simp at hb
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  exact dm_none 4 hD (by norm_num) le_rfl htf
    [f 0, f 1, f 2, f 3, f 4, f 6, f 7, f 9, f 10, b', q, z] q
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 7), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (5, 7),
     (6, 7), (6, 8), (10, 1), (10, 3), (10, 11), (11, 2), (9, 1), (9, 5), (9, 8), (9, 11)]
    (by lbl_simp; lbl_close hfa) (by decide +kernel)

/-- **Lemma B** ([LPR, Lemma 4.4]): for an edge-preserving map `f` of `M`, if
`q ∼ a_{k−1}, a_{k+1}` then `q ∼ a_k`. -/
theorem lemmaB {f : ℕ → V} (hf : MHom H f) (k : ℕ) {q : V} (h0 : H.Adj q (f (ma (k + 4))))
    (h2 : H.Adj q (f (ma (k + 1)))) : H.Adj q (f (ma k)) := by
  have hk : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have e1 : ma (k + 4) = ma (k % 5 + 4) := by simp [ma, Nat.add_mod]
  have e2 : ma (k + 1) = ma (k % 5 + 1) := by simp [ma, Nat.add_mod]
  have e3 : ma k = ma (k % 5) := by simp [ma]
  rw [e1] at h0; rw [e2] at h2; rw [e3]
  generalize k % 5 = j at hk h0 h2
  -- rotate `j + 4` times so that `a_j` becomes `a_1`
  have R : ∀ (g : ℕ → V), MHom H g → ∀ q, H.Adj q (g 1) → H.Adj q (g 3) → H.Adj q (g 2) :=
    fun g hg q h0 h2 => lemmaB1 htf hcn hD hg h0 h2
  interval_cases j
  · exact R _ (hf.rot.rot.rot.rot) q h0 h2
  · exact R _ hf q h0 h2
  · exact R _ hf.rot q h0 h2
  · exact R _ hf.rot.rot q h0 h2
  · exact R _ hf.rot.rot.rot q h0 h2

end LemmaB

end ZoomN3
