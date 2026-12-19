/-
Problem 4 of Li–Li (arXiv:2609.24097, p. 31, attributed to [LPR]):

  "Let G be an n-vertex triangle-free graph with δ(G) ≥ n/3. If G contains a vertex of degree
   greater than n/3, must G be a blow-up of a Vega graph?"

Two readings (paper §1.3 and §9):

* `LiLi_Problem4` — literal: triangle-free, blow-up in Li–Li's sense (empty classes allowed; our
  `blowup H m` allows `m v = 0`), of a Vega graph `Υ_i^{μν}` for ANY `i` (Li–Li give no range).
* `LPR_Problem4` — LPR's Question 5.4: MTF, blow-up with non-empty classes (`IsBlowupOf`), of an
  Andrásfai graph `Γ_k` (`k ≥ 1`) or a Vega graph `Υ_i^{μν}` (`i ≥ 2`).

Both are refuted:

* `not_LPR_Problem4` by `G15` (Corollary D, `G15_not_AV`);
* `not_LiLi_Problem4` by `G21 = L2[m]`, `m = (2,1,2,1,1,2,2,1,1,1,2,2,2,1)` in the vertex order of
  the graph6 string `MsaAR@g[@cA{BU@{?` (`L2G = g6graph C.L2_g6`, `≅ L2` by `L2_iso_g6`):
  21 vertices, MTF, `δ = 7`, a vertex of degree 8, `χ = 4`; it is not `≅ Υ_i^{μν}[m']` for any
  `i, μ, ν` and any `m' ≥ 0` (`G21_not_vega`), nor `≅ Γ_k[m']` (`G21_not_andrasfai`).

Proof of `G21_not_vega` (no deletion lemma needed).  From `e : G21 ≅ Υ[m']` pick one vertex
per class of `G21`; their images give a map `g : L2 → Υ` with `u ∼ v ⟺ g u ∼ g v`, injective
because `L2` is twin-free.  Give every name of `Υ_i` its *type*: the outer vertices `a v c u b w x y`
are types `0..7`, an inner vertex of colour class `R/G/B` (`[0,i)`, `[i,2i)`, `[2i,3i-1)`) has type
`8/9/10`.  The type map `τ = type ∘ g : L2 → {0..10}` satisfies, for `u ≠ v` (`tyOK_VA`):
outer types are distinct and adjacent as in the top graph; inner–outer adjacency is fixed by the
class; two vertices of the same inner class are non-adjacent.  A verified exhaustive search
(`P4.noSol`, soundness `P4.noSol_sound`) shows that `L2` has no such type map.  This holds for
every `i` at once; for `i = 0` the Vega recipe has only 8 vertices.
-/
import ZoomN3.TheoremAComplete
import ZoomN3.P4Search

set_option linter.deprecated false
set_option linter.unusedTactic false

namespace ZoomN3

open Finset

instance blowup_decAdj {W : Type} (H : SimpleGraph W) [DecidableRel H.Adj] (m : W → ℕ) :
    DecidableRel (blowup H m).Adj := fun x y => inferInstanceAs (Decidable (H.Adj x.1 y.1))

/-! ### The two readings -/

/-- Li–Li's Problem 4, literal reading (empty classes allowed, any `i`). -/
def LiLi_Problem4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → Fintype.card V ≤ 3 * G.minDegree → (∃ v, Fintype.card V < 3 * G.degree v) →
    ∃ (i : ℕ) (μ ν : Bool) (m : Fin (vegaKeep i μ ν).length → ℕ), Nonempty (G ≃g blowup (vega i μ ν) m)

/-- LPR's reading (their Question 5.4): MTF, non-empty classes, Andrásfai or Vega. -/
def LPR_Problem4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMTF G → Fintype.card V ≤ 3 * G.minDegree → (∃ v, Fintype.card V < 3 * G.degree v) →
    (∃ k, 1 ≤ k ∧ IsBlowupOf G (andrasfai k)) ∨ (∃ i μ ν, 2 ≤ i ∧ IsBlowupOf G (vega i μ ν))

/-! ### Degrees of blow-ups -/

theorem blowup_degree {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (m : W → ℕ)
    (x : Σ w, Fin (m w)) : (blowup H m).degree x = wdeg H m x.1 := by
  rw [← wdeg_one_eq_degree, wdeg_blowup_one]

/-- from per-vertex bounds to `3 δ ≥ n` -/
theorem card_le_three_minDegree {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∀ x, Fintype.card V ≤ 3 * G.degree x) :
    Fintype.card V ≤ 3 * G.minDegree := by
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  rw [hx]; exact h x

/-! ### The LPR reading: `G15` -/

instance G15_decAdj : DecidableRel G15.Adj :=
  inferInstanceAs (DecidableRel (bgraph (G15codes.headD 63 - 63) (g6B G15codes)).Adj)

theorem not_LPR_Problem4 : ¬ LPR_Problem4 := by
  intro h
  have hne : Nonempty (Fin (G15codes.headD 63 - 63)) := ⟨⟨0, by decide⟩⟩
  have hdeg : ∀ x, Fintype.card (Fin (G15codes.headD 63 - 63)) ≤ 3 * G15.degree x := by
    intro x
    have := G15_minDeg x
    rw [wdeg_one_eq_degree] at this
    simpa [Fintype.card_fin] using this
  have h6 : Fintype.card (Fin (G15codes.headD 63 - 63)) < 3 * G15.degree ⟨14, by decide⟩ := by
    rw [← wdeg_one_eq_degree, G15_deg6, G15_card]; norm_num
  exact G15_not_AV.elim (fun hA hV => by
    rcases h _ G15 G15_isMTF (card_le_three_minDegree G15 hdeg) ⟨_, h6⟩ with h' | h'
    · exact hA h'
    · exact hV h')

/-! ### The literal reading: `G21 = L2[m]` -/

/-- `L2` in the vertex order of graph6 `MsaAR@g[@cA{BU@{?` -/
abbrev L2G := bgraph (C.L2_g6.headD 63 - 63) (g6B C.L2_g6)

theorem L2_g6_string : "MsaAR@g[@cA{BU@{?".toList.map Char.toNat = C.L2_g6 := by decide

def m21L : List ℕ := [2, 1, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 1]
def m21 (w : Fin (C.L2_g6.headD 63 - 63)) : ℕ := lst m21L w

/-- the 21-vertex counterexample -/
abbrev G21 := blowup L2G m21

theorem L2G_n : C.L2_g6.headD 63 - 63 = 14 := by decide

namespace C
theorem L2G_triFree : triFreeB (L2_g6.headD 63 - 63) (symB (g6B L2_g6)) = true := by decide +kernel
theorem L2G_common : commonB (L2_g6.headD 63 - 63) (symB (g6B L2_g6)) = true := by decide +kernel
theorem L2G_twinFree : twinFreeB (L2_g6.headD 63 - 63) (symB (g6B L2_g6)) = true := by
  decide +kernel
theorem L2G_not3 : has3ColB (L2_g6.headD 63 - 63) (symB (g6B L2_g6)) = false := by decide +kernel
theorem m21_adm : admB (L2_g6.headD 63 - 63) (symB (g6B L2_g6)) (lst m21L) = true := by
  decide +kernel
theorem m21_sum : sumB (L2_g6.headD 63 - 63) (lst m21L) = 21 := by decide +kernel
theorem m21_deg8 : nbrSum (L2_g6.headD 63 - 63) (symB (g6B L2_g6)) (lst m21L) 7 = 8 := by
  decide +kernel
theorem m21_deg7 : nbrSum (L2_g6.headD 63 - 63) (symB (g6B L2_g6)) (lst m21L) 0 = 7 := by
  decide +kernel
end C

theorem L2G_twinFree : TwinFree L2G := twinFree_of C.L2G_twinFree
theorem L2G_isMTF : IsMTF L2G := isMTF_of C.L2G_triFree C.L2G_common
theorem L2G_not_colorable3 : ¬ L2G.Colorable 3 := not_colorable3_of C.L2G_not3

theorem m21_pos : ∀ w, 0 < m21 w := by decide +kernel

theorem G21_card : Fintype.card (Σ w, Fin (m21 w)) = 21 := by
  rw [card_blowup]
  rw [show (∑ w, m21 w) = sumB _ (lst m21L) from sumB_fin_nat _ _]
  exact C.m21_sum

theorem G21_degree (x : Σ w, Fin (m21 w)) :
    G21.degree x = nbrSum (C.L2_g6.headD 63 - 63) (symB (g6B C.L2_g6)) (lst m21L) x.1 := by
  rw [blowup_degree]
  exact wdeg_bgraph_nat (lst m21L) x.1

theorem G21_cliqueFree : G21.CliqueFree 3 :=
  (triFree_iff_cliqueFree _).mp (blowup_triFree (triFree_of C.L2G_triFree) m21)

theorem G21_isMTF : IsMTF G21 := by
  have : Nontrivial (Fin (C.L2_g6.headD 63 - 63)) :=
    ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  exact blowup_isMTF L2G_isMTF m21 m21_pos

/-- every degree is `≥ 7 = n/3` -/
theorem G21_minDeg_le (x : Σ w, Fin (m21 w)) : Fintype.card (Σ w, Fin (m21 w)) ≤ 3 * G21.degree x := by
  have h := intAdmissible_of C.m21_adm x.1
  have e : (∑ u : Fin (C.L2_g6.headD 63 - 63), lst m21L u.val) = 21 :=
    (sumB_fin_nat _ _).trans C.m21_sum
  beta_reduce at h
  rw [wdeg_bgraph_nat, e] at h
  rw [G21_card, G21_degree x]
  exact h

theorem G21_minDegree : G21.minDegree = 7 := by
  have hne : Nonempty (Σ w, Fin (m21 w)) := ⟨⟨⟨0, by decide⟩, ⟨0, m21_pos _⟩⟩⟩
  apply le_antisymm
  · have := G21.minDegree_le_degree ⟨⟨0, by decide⟩, ⟨0, m21_pos _⟩⟩
    rw [G21_degree] at this
    exact this.trans_eq C.m21_deg7
  · have := card_le_three_minDegree G21 G21_minDeg_le
    rw [G21_card] at this
    omega

/-- a vertex of degree `8 > n/3` -/
theorem G21_deg8 : G21.degree ⟨⟨7, by decide⟩, ⟨0, m21_pos _⟩⟩ = 8 := by
  rw [G21_degree]; exact C.m21_deg8

theorem G21_chromaticNumber : G21.chromaticNumber = 4 := by
  rw [chromaticNumber_blowup _ _ m21_pos]
  obtain ⟨e⟩ := L2_iso_g6
  exact (chromaticNumber_iso e.symm).trans L2_boundary4.chi

/-! ### Types of the names of `Υ_i` -/

/-- the type of a name: outer `a v c u b w x y` ↦ `0..7`, inner of class R/G/B ↦ `8/9/10` -/
def tyOf (i p : ℕ) : ℕ :=
  if p < 3 * i - 1 then (if p < i then 8 else if p < 2 * i then 9 else 10) else p - (3 * i - 1)

/-- inner class `k ∈ {8,9,10}` is adjacent to the outer vertex `o` -/
def onB (k o : ℕ) : Bool :=
  (k == 8 && (o == 0 || o == 3)) || (k == 9 && (o == 4 || o == 1)) || (k == 10 && (o == 2 || o == 5))

/-- the pairwise condition on types `t, s` of two distinct vertices with adjacency `adj` -/
def tyOK (t s : ℕ) (adj : Bool) : Bool :=
  if t < 8 then (if s < 8 then t != s && adj == topAdj t s else adj == onB s t)
  else if s < 8 then adj == onB t s else (t != s || !adj)

theorem tyOf_lt {i p : ℕ} (hp : p < 3 * i - 1 + 8) : tyOf i p < 11 := by
  unfold tyOf; split_ifs <;> omega

theorem tyOf_cls {i x : ℕ} (hx : x < 3 * i - 1) :
    (tyOf i x = 8 ∧ x < i) ∨ (tyOf i x = 9 ∧ i ≤ x ∧ x < 2 * i) ∨ (tyOf i x = 10 ∧ 2 * i ≤ x) := by
  unfold tyOf; simp only [hx, if_true]; split_ifs <;> omega

theorem tyOf_top {i h : ℕ} : tyOf i (3 * i - 1 + h) = h := by
  unfold tyOf; rw [if_neg (by omega)]; omega

theorem lt8_cases {h : ℕ} (hh : h < 8) :
    h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega

set_option maxHeartbeats 2000000 in
theorem tyOK_VA {i p q : ℕ} (hi : 1 ≤ i) (hp : p < 3 * i - 1 + 8) (hq : q < 3 * i - 1 + 8)
    (hpq : p ≠ q) : tyOK (tyOf i p) (tyOf i q) (decide (VA i p q)) = true := by
  by_cases hP : p < 3 * i - 1 <;> by_cases hQ : q < 3 * i - 1
  · simp only [VA_GG hP hQ]
    rcases tyOf_cls hP with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;>
    rcases tyOf_cls hQ with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;>
    · rw [e1, e2]; simp [tyOK] <;> omega
  · obtain ⟨h, hh, rfl⟩ : ∃ h, h < 8 ∧ q = 3 * i - 1 + h := ⟨q - (3 * i - 1), by omega, by omega⟩
    simp only [VA_GT hP h]
    rw [tyOf_top]
    rcases tyOf_cls hP with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> rw [e1] <;>
    rcases lt8_cases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp [tyOK, onB] <;> omega
  · obtain ⟨h, hh, rfl⟩ : ∃ h, h < 8 ∧ p = 3 * i - 1 + h := ⟨p - (3 * i - 1), by omega, by omega⟩
    simp only [VA_TG hQ h]
    rw [tyOf_top]
    rcases tyOf_cls hQ with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> rw [e1] <;>
    rcases lt8_cases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp [tyOK, onB] <;> omega
  · obtain ⟨a, ha, rfl⟩ : ∃ a, a < 8 ∧ p = 3 * i - 1 + a := ⟨p - (3 * i - 1), by omega, by omega⟩
    obtain ⟨b, hb, rfl⟩ : ∃ b, b < 8 ∧ q = 3 * i - 1 + b := ⟨q - (3 * i - 1), by omega, by omega⟩
    simp only [VA_TT (i := i) a b ha hb, Bool.decide_eq_true]
    rw [tyOf_top, tyOf_top]
    have hab : a ≠ b := fun e => hpq (by rw [e])
    simp [tyOK, ha, hb, hab]

/-! ### The certificate: `L2` has no type map -/

namespace C
/-- rows of the type constraint: `(Pa[t], Pn[t])`, bit `s` set iff `tyOK t s true/false` -/
def tyRows : List (ℕ × ℕ) :=
  [(354, 1692), (645, 1400), (1098, 945), (404, 1635), (616, 1415), (1169, 846), (149, 1834),
   (106, 1813), (1545, 2038), (1298, 2029), (804, 2011)]
/-- rows of `L2G` -/
def L2rows : List ℕ := [62, 961, 1921, 3585, 4417, 14337, 11282, 14342, 10262, 12302, 4172, 488, 1712, 992]

theorem tyRows_ok : (List.range 11).all (fun t => (List.range 11).all fun s =>
    ((tyRows.getD t (0, 0)).1.testBit s == tyOK t s true) &&
    ((tyRows.getD t (0, 0)).2.testBit s == tyOK t s false)) = true := by decide +kernel
theorem tyRows_len : tyRows.length = 11 := rfl
theorem L2rows_ok : (List.range 14).all (fun v => (List.range 14).all fun u =>
    (L2rows.getD v 0).testBit u == symB (g6B L2_g6) v u) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **the search**: no type map for `L2` -/
theorem L2_noType : P4.noSol tyRows L2rows (L2_g6.headD 63 - 63) = true := by decide +kernel
end C

theorem tyRows_bit (t s : ℕ) (ht : t < 11) (hs : s < 11) :
    (C.tyRows.getD t (0, 0)).1.testBit s = tyOK t s true ∧
    (C.tyRows.getD t (0, 0)).2.testBit s = tyOK t s false := by
  have h := C.tyRows_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact h t ht s hs

theorem L2rows_bit (v u : ℕ) (hv : v < 14) (hu : u < 14) :
    (C.L2rows.getD v 0).testBit u = symB (g6B C.L2_g6) v u := by
  have h := C.L2rows_ok
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h v hv u hu

/-- A map `τ` on the vertices of `L2G` satisfying `tyOK` pairwise does not exist. -/
theorem L2G_noType (τ : ℕ → ℕ) (hτ : ∀ u, u < 14 → τ u < 11)
    (h : ∀ u v, u < 14 → v < 14 → u ≠ v → tyOK (τ v) (τ u) (symB (g6B C.L2_g6) v u) = true) :
    False := by
  refine P4.noSol_sound C.tyRows C.L2rows (C.L2_g6.headD 63 - 63) τ
    (fun u hu => by rw [C.tyRows_len]; exact hτ u (L2G_n ▸ hu)) (fun u v hu hv huv => ?_) C.L2_noType
  rw [L2G_n] at hu hv
  rw [L2rows_bit v u hv hu]
  have key := h u v hu hv huv
  obtain ⟨h1, h2⟩ := tyRows_bit (τ v) (τ u) (hτ v hv) (hτ u hu)
  cases hb : symB (g6B C.L2_g6) v u
  · rw [hb] at key; simp only [Bool.false_eq_true, if_false]; rw [h2]; exact key
  · rw [hb] at key; simp only [if_true]; rw [h1]; exact key

/-! ### `G21` is not a blow-up of a Vega or Andrásfai graph, even with empty classes -/

/-- One vertex per class of `G21`, mapped through `e`: adjacency is preserved and reflected, and
the map is injective (`L2G` is twin-free). -/
theorem G21_pullback {W : Type} [Fintype W] {H : SimpleGraph W} {m : W → ℕ} (e : G21 ≃g blowup H m) :
    ∃ g : Fin (C.L2_g6.headD 63 - 63) → W, Function.Injective g ∧
      ∀ u v, L2G.Adj u v ↔ H.Adj (g u) (g v) := by
  let x : Fin (C.L2_g6.headD 63 - 63) → Σ w, Fin (m21 w) := fun w => ⟨w, ⟨0, m21_pos w⟩⟩
  let g := fun w => (e (x w)).1
  have hadj : ∀ u v, L2G.Adj u v ↔ H.Adj (g u) (g v) := fun u v =>
    (e.map_rel_iff (a := x u) (b := x v)).symm
  refine ⟨g, fun u v huv => L2G_twinFree u v fun z => ?_, hadj⟩
  rw [hadj, hadj, huv]

theorem G21_not_vega (i : ℕ) (μ ν : Bool) (m : Fin (vegaKeep i μ ν).length → ℕ) :
    IsEmpty (G21 ≃g blowup (vega i μ ν) m) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨g, hinj, hadj⟩ := G21_pullback e
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hc := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_fin, Fintype.card_fin, L2G_n] at hc
    have : (vegaKeep 0 μ ν).length ≤ 8 := by cases μ <;> cases ν <;> decide
    omega
  · let nm : ℕ → ℕ := fun u => if h : u < C.L2_g6.headD 63 - 63 then lst (vegaKeep i μ ν) (g ⟨u, h⟩) else 0
    have hnm : ∀ u (h : u < C.L2_g6.headD 63 - 63), nm u = lst (vegaKeep i μ ν) (g ⟨u, h⟩) :=
      fun u h => dif_pos h
    have hval : ∀ w : Fin (vegaKeep i μ ν).length, lst (vegaKeep i μ ν) w < 3 * i - 1 + 8 :=
      fun w => ((mem_vegaKeep i μ ν _).mp (lnm_mem _ w)).1
    refine L2G_noType (fun u => tyOf i (nm u)) (fun u hu => ?_) (fun u v hu hv huv => ?_)
    · rw [← L2G_n] at hu; rw [hnm u hu]; exact tyOf_lt (hval _)
    · rw [← L2G_n] at hu hv
      rw [hnm u hu, hnm v hv]
      have hne : lst (vegaKeep i μ ν) (g ⟨v, hv⟩) ≠ lst (vegaKeep i μ ν) (g ⟨u, hu⟩) := by
        intro h
        exact huv (congrArg Fin.val (hinj (lnm_inj (vegaKeep_nodup i μ ν) h))).symm
      have hb : symB (g6B C.L2_g6) v u =
          decide (VA i (lst (vegaKeep i μ ν) (g ⟨v, hv⟩)) (lst (vegaKeep i μ ν) (g ⟨u, hu⟩))) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, ← BA_vega hi, ← LG_adj _ (vegaKeep_nodup i μ ν)]
        exact hadj ⟨v, hv⟩ ⟨u, hu⟩
      rw [hb]
      exact tyOK_VA hi (hval _) (hval _) hne

theorem G21_not_andrasfai (k : ℕ) (m : Fin (3 * k - 1) → ℕ) :
    IsEmpty (G21 ≃g blowup (andrasfai k) m) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨g, -, hadj⟩ := G21_pullback e
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (g ⟨0, by decide⟩).elim0
  · exact L2G_not_colorable3 (SimpleGraph.Colorable.of_hom ⟨g, fun h => (hadj _ _).mp h⟩
      (andrasfai_colorable k hk))

/-- **Problem 4 of Li–Li, literal reading: the answer is no** (`G21`). -/
theorem not_LiLi_Problem4 : ¬ LiLi_Problem4 := by
  intro h
  have hne : Nonempty (Σ w, Fin (m21 w)) := ⟨⟨⟨0, by decide⟩, ⟨0, m21_pos _⟩⟩⟩
  have h8 : Fintype.card (Σ w, Fin (m21 w)) < 3 * G21.degree ⟨⟨7, by decide⟩, ⟨0, m21_pos _⟩⟩ := by
    rw [G21_deg8, G21_card]; norm_num
  obtain ⟨i, μ, ν, m, ⟨e⟩⟩ := h _ G21 G21_cliqueFree (card_le_three_minDegree G21 G21_minDeg_le) ⟨_, h8⟩
  exact (G21_not_vega i μ ν m).false e

/-- `G21` in one statement: 21 vertices, MTF, `δ = 7 = n/3`, a vertex of degree 8, `χ = 4`, and
not a blow-up (empty classes allowed) of any Vega or Andrásfai graph. -/
theorem G21_counterexample :
    Fintype.card (Σ w, Fin (m21 w)) = 21 ∧ IsMTF G21 ∧ G21.minDegree = 7 ∧
      (∃ x, G21.degree x = 8) ∧ G21.chromaticNumber = 4 ∧
      (∀ i μ ν (m : Fin (vegaKeep i μ ν).length → ℕ), IsEmpty (G21 ≃g blowup (vega i μ ν) m)) ∧
      (∀ k (m : Fin (3 * k - 1) → ℕ), IsEmpty (G21 ≃g blowup (andrasfai k) m)) :=
  ⟨G21_card, G21_isMTF, G21_minDegree, ⟨_, G21_deg8⟩, G21_chromaticNumber, G21_not_vega,
    G21_not_andrasfai⟩

/-! ### Corollary D for the LPR reading: the complete list of counterexamples -/

theorem isBlowupOf_of_iso {V W W' : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {H' : SimpleGraph W'} {m : W → ℕ} (hm : ∀ w, 0 < m w) (e : G ≃g blowup H m) (φ : H ≃g H') :
    IsBlowupOf G H' :=
  isBlowupOf_of_map G H' (fun x => φ (e x).1)
    (fun w' => ⟨e.symm ⟨φ.symm w', ⟨0, hm _⟩⟩, by simp⟩)
    (fun x y => by rw [φ.map_rel_iff]; exact e.map_rel_iff.symm)

/-- **The counterexamples to LPR's reading of Problem 4** (`n ≥ 2`): an MTF graph with
`δ ≥ n/3` and a vertex of degree `> n/3` that is not a blow-up of an Andrásfai or a Vega graph is
exactly a blow-up `H[m]` (`m ≥ 1` admissible) with `H` in class (T), (S), (F) or (X), having a
vertex of degree `> n/3`. -/
theorem LPR_Problem4_counterexamples (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    (IsMTF G ∧ Fintype.card V ≤ 3 * G.minDegree ∧ (∃ v, Fintype.card V < 3 * G.degree v) ∧
      ¬ ((∃ k, 1 ≤ k ∧ IsBlowupOf G (andrasfai k)) ∨ (∃ i μ ν, 2 ≤ i ∧ IsBlowupOf G (vega i μ ν)))) ↔
    ((∃ v, Fintype.card V < 3 * G.degree v) ∧
      ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (m : W → ℕ),
        (ClsT H ∨ ClsS H ∨ ClsF H ∨ ClsX H) ∧ (∀ v, 0 < m v) ∧ IntAdmissible H m ∧
        Nonempty (G ≃g blowup H m)) := by
  have hne : Nonempty V := ⟨(Fintype.card_pos_iff.mp (by omega)).some⟩
  have hI : CondI G ↔ IsMTF G ∧ Fintype.card V ≤ 3 * G.minDegree := by
    unfold CondI
    simp only [wdeg_one_eq_degree]
    exact and_congr_right fun _ => ⟨card_le_three_minDegree G,
      fun h v => h.trans (Nat.mul_le_mul_left 3 (G.minDegree_le_degree v))⟩
  have hmain := theoremA_full.1 V G hV
  constructor
  · rintro ⟨hM, hδ, hv, hnot⟩
    obtain ⟨W, _, H, m, hl, hm, hadm, ⟨e⟩⟩ := hmain.mp (hI.mpr ⟨hM, hδ⟩)
    refine ⟨hv, W, inferInstance, H, m, ?_, hm, hadm, ⟨e⟩⟩
    rcases hl with ⟨k, hk, ⟨φ⟩⟩ | ⟨i, μ, ν, hi, ⟨φ⟩⟩ | h | h | h | h
    · exact (hnot (Or.inl ⟨k, hk, isBlowupOf_of_iso hm e φ⟩)).elim
    · exact (hnot (Or.inr ⟨i, μ, ν, hi, isBlowupOf_of_iso hm e φ⟩)).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro ⟨hv, W, _, H, m, hc, hm, hadm, ⟨e⟩⟩
    have hl : IsListed H := Or.inr (Or.inr hc)
    obtain ⟨hM, hδ⟩ := hI.mp (hmain.mpr ⟨W, inferInstance, H, m, hl, hm, hadm, ⟨e⟩⟩)
    refine ⟨hM, hδ, hv, ?_⟩
    obtain ⟨htf, hpw⟩ := theoremA_a_proof W H
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil] at hpw
    obtain ⟨q⟩ := twinQuotient_unique G H (htf hl) ⟨m, hm, ⟨e⟩⟩
    rintro (⟨k, hk, hb⟩ | ⟨i, μ, ν, hi, hb⟩)
    · obtain ⟨q'⟩ := twinQuotient_unique G _ (andrasfai_twinFree k hk) hb
      have hA : ClsA H := ⟨k, hk, ⟨q.symm.trans q'⟩⟩
      rcases hc with h | h | h | h
      · exact hpw.1.2.1 ⟨hA, h⟩
      · exact hpw.1.2.2.1 ⟨hA, h⟩
      · exact hpw.1.2.2.2.1 ⟨hA, h⟩
      · exact hpw.1.2.2.2.2 ⟨hA, h⟩
    · obtain ⟨q'⟩ := twinQuotient_unique G _ (vega_twinFree i μ ν hi) hb
      have hVg : ClsV H := ⟨i, μ, ν, hi, ⟨q.symm.trans q'⟩⟩
      rcases hc with h | h | h | h
      · exact hpw.2.1.1 ⟨hVg, h⟩
      · exact hpw.2.1.2.1 ⟨hVg, h⟩
      · exact hpw.2.1.2.2.1 ⟨hVg, h⟩
      · exact hpw.2.1.2.2.2 ⟨hVg, h⟩

end ZoomN3
