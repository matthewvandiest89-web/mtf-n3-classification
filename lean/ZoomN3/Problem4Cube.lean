/-
Problem 4 of Li–Li, literal reading: small counterexamples via the cube lemma.

A *cube pattern* in `G` is `a_0..a_3, b_0..b_3` with `a_i ∼ b_j ⇔ i ≠ j`.  Every Vega graph `Υ_i^{μν}`
is MTF and has property `D_4` (for `i ≥ 2`: `t* > 1/3`, `vega_isAbove`, and `IsAbove ⇒ D_k`;
for `i ≤ 1` it is an induced subgraph of `Υ_2^{00}`), so by the cube lemma (`cube_free`,
[LPR, Lemma 4.2]) it has no cube pattern.  A cube pattern only needs adjacency and non-adjacency, so
it passes through any map `f` with `x ∼ y ⇔ f x ∼ f y` — an induced embedding, or the projection
of a blow-up (empty classes allowed) to its base.  Hence no graph with a cube pattern is an induced
subgraph of, or a blow-up of, any Vega graph.

* `Q3` (the cube, 8 vertices, 3-regular, `a = (0,3,5,6)`, `b = (7,4,2,1)`): `not_LiLi_Problem4_Q3`.
* `K12 = Cay(ℤ_12, {±2, ±3})` (`a = (4,9,10,3)`, `b = (0,1,6,7)`): not induced in any Vega graph.
* `H15` (graph6 `N]CaC?rr?mDWROb_?Fw`, MTF, degrees `5^14 6^1`, `a = (12,13,2,3)`, `b = (0,1,4,5)`):
  `not_LiLi_Problem4_H15`, a maximal counterexample.
-/
import ZoomN3.Problem4
import ZoomN3.Tools

namespace ZoomN3

open Finset

/-! ### `t* > 1/3` implies `D_k` -/

theorem propD_of_isAbove {V : Type} [Fintype V] {H : SimpleGraph V} (h : IsAbove H) (k : ℕ) :
    PropD H k := by
  by_contra hD
  obtain ⟨m, h1, -, c, hc1, hc2⟩ := (not_propD_iff_nearFrame H k).mp hD
  obtain ⟨w, -, hw⟩ := h
  obtain ⟨v0, hv0⟩ : ∃ v, 0 < c v := by
    by_contra h0
    push Not at h0
    have : ∑ v, c v = 0 := sum_eq_zero fun v _ => by have := h0 v; omega
    omega
  have hlt : ∑ v, c v * ∑ u, w u < ∑ v, c v * (3 * wdeg H w v) :=
    sum_lt_sum (fun v _ => Nat.mul_le_mul_left _ (hw v).le)
      ⟨v0, mem_univ _, Nat.mul_lt_mul_of_pos_left (hw v0) hv0⟩
  have hle : ∑ v, c v * (3 * wdeg H w v) ≤ 3 * m * ∑ u, w u := by
    have e : ∑ v, c v * (3 * wdeg H w v) = 3 * ∑ y, w y * wdeg H c y := by
      rw [← wdeg_comm, mul_sum]; exact sum_congr rfl fun v _ => by ring
    have h' : ∑ y, w y * wdeg H c y ≤ ∑ y, w y * m :=
      sum_le_sum fun y _ => Nat.mul_le_mul_left _ (hc2 y)
    rw [← sum_mul] at h'
    rw [e]
    calc 3 * ∑ y, w y * wdeg H c y ≤ 3 * ((∑ y, w y) * m) := Nat.mul_le_mul_left 3 h'
      _ = 3 * m * ∑ u, w u := by ring
  rw [← sum_mul, hc1] at hlt
  omega

/-! ### Cube patterns -/

section Pattern
variable {V W : Type}

def CubePat (G : SimpleGraph V) (a b : ℕ → V) : Prop :=
  (∀ i j, i < 4 → j < 4 → i ≠ j → G.Adj (a i) (b j)) ∧ ∀ i, i < 4 → ¬ G.Adj (a i) (b i)

theorem CubePat.map {G : SimpleGraph V} {H : SimpleGraph W} {a b : ℕ → V} (h : CubePat G a b)
    (f : V → W) (hf : ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)) : CubePat H (f ∘ a) (f ∘ b) :=
  ⟨fun i j hi hj hij => (hf _ _).mp (h.1 i j hi hj hij), fun i hi h' => h.2 i hi ((hf _ _).mpr h')⟩

theorem no_cubePat [Fintype V] {H : SimpleGraph V} (hm : IsMTF H) (hD : PropD H 4) (a b : ℕ → V) :
    ¬ CubePat H a b := fun h => cube_free hm.1 hm.2 hD h.1 h.2

end Pattern

/-! ### Vega graphs have no cube pattern (every `i`) -/

instance vega_decAdj (i : ℕ) (μ ν : Bool) : DecidableRel (vega i μ ν).Adj := fun p q =>
  inferInstanceAs (Decidable (symB _ p.val q.val = true))

theorem vega2_len : 0 < (vegaKeep 2 false false).length := by decide

/-- a map `Fin (vegaKeep i μ ν).length → Fin 13` from a list -/
def toV2 (i : ℕ) (μ ν : Bool) (l : List ℕ) : Fin (vegaKeep i μ ν).length → Fin (vegaKeep 2 false false).length :=
  fun p => ⟨lst l p % (vegaKeep 2 false false).length, Nat.mod_lt _ vega2_len⟩

/-- induced embeddings of the Vega graphs with `i ≤ 1` into `Υ_2^{00}` -/
def smallMap (i : ℕ) (μ ν : Bool) : List ℕ :=
  match i, μ, ν with
  | 0, false, false => [1, 5, 6, 2, 9, 8, 3, 0]
  | 0, false, true => [1, 5, 0, 2, 9, 6, 3]
  | 0, true, false => [1, 3, 6, 12, 10, 4, 5]
  | 0, true, true => [0, 2, 4, 7, 11, 6]
  | 1, false, false => [0, 2, 5, 6, 7, 8, 9, 10, 11, 12]
  | 1, false, true => [0, 5, 6, 7, 8, 9, 10, 11, 12]
  | 1, true, false => [0, 2, 5, 6, 7, 8, 9, 10, 11]
  | _, _, _ => [0, 5, 1, 4, 2, 9, 11, 10]

theorem smallMap_ok (i : ℕ) (hi : i < 2) (μ ν : Bool) :
    ∀ p q : Fin (vegaKeep i μ ν).length,
      (vega i μ ν).Adj p q ↔ (vega 2 false false).Adj (toV2 i μ ν (smallMap i μ ν) p) (toV2 i μ ν (smallMap i μ ν) q) := by
  interval_cases i <;> cases μ <;> cases ν <;> decide +kernel

theorem vega_isMTF_D4 (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i) : IsMTF (vega i μ ν) ∧ PropD (vega i μ ν) 4 :=
  ⟨vega_isMTF i μ ν hi, propD_of_isAbove (vega_isAbove i μ ν hi) 4⟩

/-- **No Vega graph `Υ_i^{μν}` (any `i`) contains a cube pattern.** -/
theorem vega_no_cubePat (i : ℕ) (μ ν : Bool) (a b : ℕ → Fin (vegaKeep i μ ν).length) :
    ¬ CubePat (vega i μ ν) a b := by
  intro h
  rcases lt_or_ge i 2 with hi | hi
  · have h2 := vega_isMTF_D4 2 false false le_rfl
    exact no_cubePat h2.1 h2.2 _ _ (h.map _ (smallMap_ok i hi μ ν))
  · have h2 := vega_isMTF_D4 i μ ν hi
    exact no_cubePat h2.1 h2.2 _ _ h

/-- a graph with a cube pattern is not an induced subgraph of any Vega graph -/
theorem not_embed_vega_of_cubePat {V : Type} {G : SimpleGraph V} {a b : ℕ → V} (h : CubePat G a b)
    (i : ℕ) (μ ν : Bool) : IsEmpty (G ↪g vega i μ ν) :=
  ⟨fun e => vega_no_cubePat i μ ν _ _ (h.map e fun _ _ => e.map_adj_iff.symm)⟩

/-- … nor a blow-up (empty classes allowed) of any Vega graph -/
theorem not_blowup_vega_of_cubePat {V : Type} {G : SimpleGraph V} {a b : ℕ → V} (h : CubePat G a b)
    (i : ℕ) (μ ν : Bool) (m : Fin (vegaKeep i μ ν).length → ℕ) : IsEmpty (G ≃g blowup (vega i μ ν) m) :=
  ⟨fun e => vega_no_cubePat i μ ν _ _ (h.map (fun x => (e x).1) fun _ _ => e.map_rel_iff.symm)⟩

/-! ### Cube patterns in `bgraph`s, checked by the kernel -/

def cubeB (n : ℕ) (s : ℕ → ℕ → Bool) (a b : List ℕ) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    decide (lst a i < n) && decide (lst b j < n) && (s (lst a i) (lst b j) == (i != j))

theorem cubePat_of {n : ℕ} {b : ℕ → ℕ → Bool} {la lb : List ℕ} (h : cubeB n (symB b) la lb = true) :
    ∃ a c : ℕ → Fin n, CubePat (bgraph n b) a c := by
  simp only [cubeB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  have hn : 0 < n := by have := (h 0 (by norm_num) 0 (by norm_num)).1.1; omega
  let f : List ℕ → ℕ → Fin n := fun l i => ⟨lst l i % n, Nat.mod_lt _ hn⟩
  have hf : ∀ l i, lst l i < n → (f l i).val = lst l i := fun l i hl => Nat.mod_eq_of_lt hl
  refine ⟨f la, f lb, fun i j hi hj hij => ?_, fun i hi => ?_⟩
  · have := h i hi j hj
    show symB b (f la i).val (f lb j).val = true
    rw [hf _ _ this.1.1, hf _ _ this.1.2, this.2]; simpa using hij
  · have := h i hi i hi
    show ¬ symB b (f la i).val (f lb i).val = true
    rw [hf _ _ this.1.1, hf _ _ this.1.2, this.2]; simp

/-- a triangle-free `bgraph` with all degrees `≥ n/3`, one degree `> n/3`, and a cube pattern
refutes Li–Li's Problem 4 (literal reading). -/
theorem not_LiLi_of {n : ℕ} {b : ℕ → ℕ → Bool} (h1 : triFreeB n (symB b) = true)
    (h2 : admB n (symB b) (fun _ => 1) = true) (v : ℕ) (hv : v < n)
    (h3 : n < 3 * nbrSum n (symB b) (fun _ => 1) v) {la lb : List ℕ}
    (h4 : cubeB n (symB b) la lb = true) : ¬ LiLi_Problem4 := by
  intro h
  have hne : Nonempty (Fin n) := ⟨⟨v, hv⟩⟩
  have hdeg : ∀ x, Fintype.card (Fin n) ≤ 3 * (bgraph n b).degree x := by
    intro x
    have := intAdmissible_of (m := fun _ => 1) h2 x
    rw [wdeg_one_eq_degree] at this
    simpa [Fintype.card_fin] using this
  have h6 : Fintype.card (Fin n) < 3 * (bgraph n b).degree ⟨v, hv⟩ := by
    rw [← wdeg_one_eq_degree, wdeg_bgraph_nat (fun _ => 1), Fintype.card_fin]; exact h3
  obtain ⟨i, μ, ν, m, ⟨e⟩⟩ := h _ (bgraph n b) ((triFree_iff_cliqueFree _).mp (triFree_of h1))
    (card_le_three_minDegree _ hdeg) ⟨_, h6⟩
  obtain ⟨a, c, hp⟩ := cubePat_of h4
  exact (not_blowup_vega_of_cubePat hp i μ ν m).false e

/-! ### The cube `Q₃` -/

def q3B (i j : ℕ) : Bool := (i ^^^ j) == 1 || (i ^^^ j) == 2 || (i ^^^ j) == 4

/-- the cube `Q₃` on `Fin 8` (`i ∼ j` iff they differ in one bit) -/
abbrev Q3 : SimpleGraph (Fin 8) := bgraph 8 q3B

namespace C
theorem Q3_triFree : triFreeB 8 (symB q3B) = true := by decide +kernel
theorem Q3_adm : admB 8 (symB q3B) (fun _ => 1) = true := by decide +kernel
theorem Q3_deg : nbrSum 8 (symB q3B) (fun _ => 1) 0 = 3 := by decide +kernel
theorem Q3_cube : cubeB 8 (symB q3B) [0, 3, 5, 6] [7, 4, 2, 1] = true := by decide +kernel
end C

theorem Q3_cubePat : ∃ a b : ℕ → Fin 8, CubePat Q3 a b := cubePat_of C.Q3_cube

/-- **(a) `Q₃` is not an induced subgraph of any Vega graph** (any `i`, `μ`, `ν`). -/
theorem Q3_not_induced_vega (i : ℕ) (μ ν : Bool) : IsEmpty (Q3 ↪g vega i μ ν) := by
  obtain ⟨a, b, h⟩ := Q3_cubePat; exact not_embed_vega_of_cubePat h i μ ν

/-- **`Q₃` refutes Li–Li's Problem 4 (literal reading)**: triangle-free, 3-regular on 8 vertices
(`3·3 > 8`), not a blow-up of any Vega graph. -/
theorem not_LiLi_Problem4_Q3 : ¬ LiLi_Problem4 :=
  not_LiLi_of C.Q3_triFree C.Q3_adm 0 (by norm_num) (by rw [C.Q3_deg]; norm_num) C.Q3_cube

/-! ### `K = Cay(ℤ_12, {±2, ±3})` -/

def k12B (i j : ℕ) : Bool :=
  let d := (j + 12 - i) % 12
  d == 2 || d == 3 || d == 9 || d == 10

abbrev K12 : SimpleGraph (Fin 12) := bgraph 12 k12B

namespace C
theorem K12_cube : cubeB 12 (symB k12B) [4, 9, 10, 3] [0, 1, 6, 7] = true := by decide +kernel
end C

/-- **(b) `K = Cay(ℤ_12, {±2, ±3})` is not an induced subgraph of any Vega graph.** -/
theorem K12_not_induced_vega (i : ℕ) (μ ν : Bool) : IsEmpty (K12 ↪g vega i μ ν) := by
  obtain ⟨a, b, h⟩ := cubePat_of C.K12_cube; exact not_embed_vega_of_cubePat h i μ ν

/-! ### `H15` -/

def H15codes : List ℕ := [78, 93, 67, 97, 67, 63, 114, 114, 63, 109, 68, 87, 82, 79, 98, 95, 63, 70, 119]

theorem H15_g6_string : "N]CaC?rr?mDWROb_?Fw".toList.map Char.toNat = H15codes := by decide

abbrev H15 := g6graph H15codes

namespace C
theorem H15_n : H15codes.headD 63 - 63 = 15 := by decide
theorem H15_triFree : triFreeB (H15codes.headD 63 - 63) (symB (g6B H15codes)) = true := by decide +kernel
theorem H15_common : commonB (H15codes.headD 63 - 63) (symB (g6B H15codes)) = true := by decide +kernel
theorem H15_adm : admB (H15codes.headD 63 - 63) (symB (g6B H15codes)) (fun _ => 1) = true := by
  decide +kernel
theorem H15_degs : (List.range 15).map (nbrSum (H15codes.headD 63 - 63) (symB (g6B H15codes)) (fun _ => 1)) =
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6] := by decide +kernel
theorem H15_cube : cubeB (H15codes.headD 63 - 63) (symB (g6B H15codes)) [12, 13, 2, 3] [0, 1, 4, 5] = true := by
  decide +kernel
end C

theorem H15_isMTF : IsMTF H15 := isMTF_of C.H15_triFree C.H15_common

/-- **(c) `H15` is a (maximal) counterexample to Li–Li's Problem 4, literal reading**: MTF,
15 vertices, degrees `5^14 6^1`, not a blow-up of any Vega graph. -/
theorem not_LiLi_Problem4_H15 : ¬ LiLi_Problem4 :=
  not_LiLi_of C.H15_triFree C.H15_adm 14 (by decide)
    (by rw [show nbrSum (H15codes.headD 63 - 63) (symB (g6B H15codes)) (fun _ => 1) 14 = 6 from
      congrArg (fun l => l.getD 14 0) C.H15_degs]; decide) C.H15_cube

theorem H15_not_blowup_vega (i : ℕ) (μ ν : Bool) (m : Fin (vegaKeep i μ ν).length → ℕ) :
    IsEmpty (H15 ≃g blowup (vega i μ ν) m) := by
  obtain ⟨a, b, h⟩ := cubePat_of C.H15_cube; exact not_blowup_vega_of_cubePat h i μ ν m

end ZoomN3
