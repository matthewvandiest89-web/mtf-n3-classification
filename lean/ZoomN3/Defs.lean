/-
Definitions for the classification of maximal triangle-free graphs with minimum degree ≥ n/3
(paper §§2–3).  No proofs of substance here; see `Basic.lean` for the first lemmas.
-/
import Mathlib

namespace ZoomN3

open Finset

universe u v

section Graph
variable {V : Type u} {W : Type v}

/-- Triangle-free, in the elementary form used throughout. -/
def TriFree (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → False

/-- Every two distinct non-adjacent vertices have a common neighbour. -/
def CommonNbr (G : SimpleGraph V) : Prop :=
  ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ c, G.Adj a c ∧ G.Adj b c

/-- Maximal triangle-free (MTF), paper §2. -/
def IsMTF (G : SimpleGraph V) : Prop := TriFree G ∧ CommonNbr G

/-- Two vertices with the same neighbourhood. -/
def Twins (G : SimpleGraph V) (x y : V) : Prop := ∀ z, G.Adj x z ↔ G.Adj y z

/-- No two distinct vertices are twins. -/
def TwinFree (G : SimpleGraph V) : Prop := ∀ x y, Twins G x y → x = y

/-- The blow-up `H[m]`: vertex `v` is replaced by an independent set of `m v` vertices. -/
def blowup (H : SimpleGraph V) (m : V → ℕ) : SimpleGraph (Σ v : V, Fin (m v)) :=
  H.comap Sigma.fst

@[simp] theorem blowup_adj (H : SimpleGraph V) (m : V → ℕ) (x y : Σ v : V, Fin (m v)) :
    (blowup H m).Adj x y ↔ H.Adj x.1 y.1 := Iff.rfl

/-- `G` is (isomorphic to) a blow-up of `H` with all classes non-empty. -/
def IsBlowupOf (G : SimpleGraph W) (H : SimpleGraph V) : Prop :=
  ∃ m : V → ℕ, (∀ v, 0 < m v) ∧ Nonempty (G ≃g blowup H m)

/-- The twin relation as a setoid. -/
def twinSetoid (G : SimpleGraph V) : Setoid V where
  r := Twins G
  iseqv := ⟨fun _ _ => Iff.rfl, fun h z => (h z).symm, fun h h' z => (h z).trans (h' z)⟩

/-- The twin quotient of `G`: one vertex per twin class. -/
def twinQuotient (G : SimpleGraph V) : SimpleGraph (Quotient (twinSetoid G)) where
  Adj := Quotient.lift₂ (fun x y => G.Adj x y) (by
    intro a b a' b' (ha : Twins G a a') (hb : Twins G b b')
    simp only [eq_iff_iff]
    rw [ha b, G.adj_comm a' b, hb a', G.adj_comm])
  symm := ⟨by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact fun h => G.adj_symm h⟩
  loopless := ⟨by
    intro x
    induction x using Quotient.inductionOn
    exact G.loopless.irrefl _⟩

@[simp] theorem twinQuotient_adj (G : SimpleGraph V) (x y : V) :
    (twinQuotient G).Adj (Quotient.mk (twinSetoid G) x) (Quotient.mk (twinSetoid G) y) ↔ G.Adj x y :=
  Iff.rfl

end Graph

/-! ### Weightings -/

section Weights
variable {V : Type u} [Fintype V] {K : Type*} [Semiring K]

open Classical in
/-- Weighted degree `d_w(v) = Σ_{u ∈ N(v)} w u`. -/
noncomputable def wdeg (G : SimpleGraph V) (w : V → K) (v : V) : K :=
  ∑ u, if G.Adj v u then w u else 0

end Weights

section WeightsOrd
variable {V : Type u} [Fintype V] {K : Type*} [Field K] [LinearOrder K]

/-- `w ≥ 0`, `Σ w = 1`. -/
def IsWeighting (w : V → K) : Prop := (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1

/-- The polytope `P_H` of paper §2: weightings all of whose weighted degrees are `≥ 1/3`. -/
def InP (G : SimpleGraph V) (w : V → K) : Prop :=
  IsWeighting w ∧ ∀ v, 1 / 3 ≤ wdeg G w v

/-- A positive point of `P_H`. -/
def PosPoint (G : SimpleGraph V) (w : V → K) : Prop :=
  (∀ v, 0 < w v) ∧ ∑ v, w v = 1 ∧ ∀ v, 1 / 3 ≤ wdeg G w v

end WeightsOrd

section IntWeights
variable {V : Type u} [Fintype V]

/-- Integer form: `3 · Σ_{u ∈ N(v)} m u ≥ Σ_u m u` for every `v` (condition (ii) of Theorem A). -/
def IntAdmissible (G : SimpleGraph V) (m : V → ℕ) : Prop :=
  ∀ v, ∑ u, m u ≤ 3 * wdeg G m v

/-- `H` is twin-free, MTF, and `P_H` has a positive (rational) point. -/
def NormalForm (G : SimpleGraph V) : Prop :=
  TwinFree G ∧ IsMTF G ∧ ∃ w : V → ℚ, PosPoint G w

/-- A near-frame of order `m`: `Σ c = 3m`, `A c ≤ m`. -/
def IsNearFrame (G : SimpleGraph V) (m : ℕ) (c : V → ℕ) : Prop :=
  ∑ v, c v = 3 * m ∧ ∀ v, wdeg G c v ≤ m

/-- A frame of order `m`: `Σ c = 3m`, `A c = m`. -/
def IsFrame (G : SimpleGraph V) (m : ℕ) (c : V → ℕ) : Prop :=
  ∑ v, c v = 3 * m ∧ ∀ v, wdeg G c v = m

open Classical in
/-- Property `D_k` of Łuczak–Polcyn–Reiher (Definition 1.1; paper Definition 2.2):
for every `1 ≤ m ≤ k` and every sequence of `3m` vertices some vertex is adjacent to at least
`m + 1` terms. (`m = 0` is excluded: the empty sequence has no vertex adjacent to one term.) -/
def PropD (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ k → ∀ x : Fin (3 * m) → V, ∃ v, m + 1 ≤ (univ.filter fun i => G.Adj v (x i)).card

end IntWeights

end ZoomN3
