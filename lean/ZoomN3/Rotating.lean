/-
Lemma 4.3 of the paper ("S2"): in a triangle-free graph with a proper 3-colouring and a positive
point of `P_H`, an induced *rotating* hexagon is a hexagon frame with `d_w = 1/3` on it, and if the
graph is twin-free it is a strict hexagon frame.  Consequently (with `StrictFrame.lean`) the graph
is a strict tower: this is Theorem B (2) modulo the existence of a rotating hexagon (Lemma 4.2).
-/
import ZoomN3.StrictFrame

set_option linter.deprecated false

namespace ZoomN3

open Finset

universe u

/-- An induced 6-cycle `h 0 … h 5` whose colours rotate: `c(h_{i+1}) = c(h_i) + 1` for all `i`,
or `c(h_{i+1}) = c(h_i) − 1` for all `i`  (§4). -/
structure IsRotatingHex {V : Type u} (H : SimpleGraph V) (c : V → Fin 3) (h : Fin 6 → V) :
    Prop where
  adj : ∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j
  rot : (∀ i : Fin 6, c (h (i + 1)) = c (h i) + 1) ∨ (∀ i : Fin 6, c (h (i + 1)) = c (h i) - 1)

/-! Finite facts about the 6-cycle. -/

theorem hex_indep3 : ∀ a b d : Fin 6, a ≠ b → a ≠ d → b ≠ d →
    ¬ hexAdj a b → ¬ hexAdj a d → ¬ hexAdj b d →
    a.val % 3 ≠ b.val % 3 ∧ a.val % 3 ≠ d.val % 3 ∧ b.val % 3 ≠ d.val % 3 := by decide

theorem hex_pair : ∀ a b : Fin 6, a ≠ b → ¬ hexAdj a b →
    (∃ i : Fin 6, ∀ j, (j = a ∨ j = b) ↔ hexAdj i j) ∨
    (∃ k : Fin 3, ∀ j : Fin 6, (j = a ∨ j = b) ↔ k.val = j.val % 3) := by decide

theorem rot_aux2 : ∀ g f ra rb rd : Fin 3, ra.val ≠ rb.val → ra.val ≠ rd.val → rb.val ≠ rd.val →
    f.val ≠ (g.val + 2 * ra.val) % 3 → f.val ≠ (g.val + 2 * rb.val) % 3 →
    f.val ≠ (g.val + 2 * rd.val) % 3 → False := by decide

theorem fin3_third : ∀ x z : Fin 3, z ≠ x + 1 → z ≠ x - 1 → z = x := by decide
theorem fin6_pred : ∀ i : Fin 6, i + 5 + 1 = i := by decide
theorem hexAdj_succ : ∀ i : Fin 6, hexAdj i (i + 1) := by decide
theorem hexAdj_pred : ∀ i : Fin 6, hexAdj i (i + 5) := by decide

section
variable {V : Type u} {H : SimpleGraph V} {c : V → Fin 3} {h : Fin 6 → V}

theorem IsRotatingHex.inj (hr : IsRotatingHex H c h) : Function.Injective h := by
  intro i j e
  exact hex_twin i j (fun k => by rw [← hr.adj, ← hr.adj, e])

/-- colours along a rotating hexagon, as residues -/
theorem IsRotatingHex.colour (hr : IsRotatingHex H c h) :
    (∀ j : Fin 6, (c (h j)).val = ((c (h 0)).val + j.val) % 3) ∨
    (∀ j : Fin 6, (c (h j)).val = ((c (h 0)).val + 2 * j.val) % 3) := by
  have b0 := (c (h 0)).2
  rcases hr.rot with hrot | hrot
  · left
    have s0 := congrArg Fin.val (hrot 0)
    have s1 := congrArg Fin.val (hrot 1)
    have s2 := congrArg Fin.val (hrot 2)
    have s3 := congrArg Fin.val (hrot 3)
    have s4 := congrArg Fin.val (hrot 4)
    simp only [Fin.val_add, Fin.isValue, Fin.reduceAdd, Fin.val_one, zero_add] at s0 s1 s2 s3 s4
    intro j
    fin_cases j <;> simp <;> omega
  · right
    have s0 := congrArg Fin.val (hrot 0)
    have s1 := congrArg Fin.val (hrot 1)
    have s2 := congrArg Fin.val (hrot 2)
    have s3 := congrArg Fin.val (hrot 3)
    have s4 := congrArg Fin.val (hrot 4)
    simp only [Fin.coe_sub, Fin.isValue, Fin.reduceAdd, Fin.val_one, zero_add] at s0 s1 s2 s3 s4
    intro j
    fin_cases j <;> simp <;> omega

variable [Fintype V]

/-- pushforward of the counting measure on `Fin 6` -/
def cnt {ι : Type*} [Fintype ι] [DecidableEq V] (h : ι → V) (v : V) : ℕ :=
  ∑ i, if h i = v then 1 else 0

open Classical in
theorem sum_cnt {ι : Type*} [Fintype ι] (h : ι → V) : ∑ v, cnt h v = Fintype.card ι := by
  unfold cnt
  rw [Finset.sum_comm]
  simp

open Classical in
theorem wdeg_cnt {ι : Type*} [Fintype ι] (H : SimpleGraph V) (h : ι → V) (y : V) :
    wdeg H (cnt h) y = (univ.filter fun i => H.Adj y (h i)).card := by
  unfold wdeg cnt
  rw [Finset.card_filter]
  have : ∀ v, (if H.Adj y v then ∑ i, if h i = v then (1 : ℕ) else 0 else 0) =
      ∑ i, if h i = v then (if H.Adj y (h i) then 1 else 0) else 0 := by
    intro v
    split_ifs with hv
    · refine sum_congr rfl fun i _ => ?_
      by_cases e : h i = v
      · rw [if_pos e, if_pos e, if_pos (e ▸ hv)]
      · rw [if_neg e, if_neg e]
    · symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases e : h i = v
      · rw [if_pos e, if_neg (e ▸ hv)]
      · rw [if_neg e]
  simp only [this]
  rw [Finset.sum_comm]
  simp

omit [Fintype V] in
open Classical in
/-- Lemma 4.3, first step: every vertex has at most two neighbours on a rotating hexagon. -/
theorem IsRotatingHex.card_le_two (hr : IsRotatingHex H c h) (htf : TriFree H)
    (hc : ∀ x y, H.Adj x y → c x ≠ c y) (y : V) :
    (univ.filter fun i => H.Adj y (h i)).card ≤ 2 := by
  by_contra hcon
  have hlt : 2 < (univ.filter fun i => H.Adj y (h i)).card := by omega
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.mp hlt
  simp only [mem_filter, mem_univ, true_and] at ha hb hd
  have nab : ¬ hexAdj a b := fun e => htf y (h a) (h b) ha ((hr.adj a b).mpr e) hb
  have nad : ¬ hexAdj a d := fun e => htf y (h a) (h d) ha ((hr.adj a d).mpr e) hd
  have nbd : ¬ hexAdj b d := fun e => htf y (h b) (h d) hb ((hr.adj b d).mpr e) hd
  obtain ⟨m1, m2, m3⟩ := hex_indep3 a b d hab had hbd nab nad nbd
  have ca := Fin.val_ne_of_ne (hc _ _ ha)
  have cb := Fin.val_ne_of_ne (hc _ _ hb)
  have cd := Fin.val_ne_of_ne (hc _ _ hd)
  have by3 := (c y).2
  have b0 := (c (h 0)).2
  rcases hr.colour with hcol | hcol
  · rw [hcol a] at ca; rw [hcol b] at cb; rw [hcol d] at cd
    omega
  · rw [hcol a] at ca; rw [hcol b] at cb; rw [hcol d] at cd
    have ea : ((c (h 0)).val + 2 * a.val) % 3 = ((c (h 0)).val + 2 * (a.val % 3)) % 3 := by omega
    have eb : ((c (h 0)).val + 2 * b.val) % 3 = ((c (h 0)).val + 2 * (b.val % 3)) % 3 := by omega
    have ed : ((c (h 0)).val + 2 * d.val) % 3 = ((c (h 0)).val + 2 * (d.val % 3)) % 3 := by omega
    rw [ea] at ca; rw [eb] at cb; rw [ed] at cd
    have la := Nat.mod_lt a.val (show 3 > 0 by norm_num)
    have lb := Nat.mod_lt b.val (show 3 > 0 by norm_num)
    have ld := Nat.mod_lt d.val (show 3 > 0 by norm_num)
    exact rot_aux2 (c (h 0)) (c y) ⟨a.val % 3, la⟩ ⟨b.val % 3, lb⟩ ⟨d.val % 3, ld⟩ m1 m2 m3 ca cb cd

open Classical in
/-- Lemma 4.3: a rotating hexagon is a hexagon frame (frame of order 2) as soon as `P_H` has a
positive point. -/
theorem IsRotatingHex.isFrame {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hr : IsRotatingHex H c h) (htf : TriFree H) (hc : ∀ x y, H.Adj x y → c x ≠ c y)
    {w : V → K} (hw : PosPoint H w) : IsFrame H 2 (cnt h) := by
  have hnf : IsNearFrame H 2 (cnt h) := by
    refine ⟨by rw [sum_cnt]; rfl, fun y => ?_⟩
    rw [wdeg_cnt]
    exact hr.card_le_two htf hc y
  exact hnf.isFrame H hw

open Classical in
/-- Lemma 4.3: `d_w = 1/3` on a rotating hexagon. -/
theorem IsRotatingHex.wdeg_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hr : IsRotatingHex H c h) (htf : TriFree H) (hc : ∀ x y, H.Adj x y → c x ≠ c y)
    {w : V → K} (hw : PosPoint H w) (i : Fin 6) : wdeg H w (h i) = 1 / 3 := by
  have hnf := (hr.isFrame htf hc hw).isNearFrame
  refine (counting H hnf ⟨fun v => (hw.1 v).le, hw.2.1⟩ (fun x _ => hw.2.2 x)).1 (h i) ?_
  unfold cnt
  intro h0
  have := (Finset.sum_eq_zero_iff.mp h0) i (mem_univ i)
  simp at this

open Classical in
theorem IsRotatingHex.card_eq_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hr : IsRotatingHex H c h) (htf : TriFree H) (hc : ∀ x y, H.Adj x y → c x ≠ c y)
    {w : V → K} (hw : PosPoint H w) (y : V) :
    (univ.filter fun i => H.Adj y (h i)).card = 2 := by
  rw [← wdeg_cnt]
  exact (hr.isFrame htf hc hw).2 y

open Classical in
/-- **Lemma 4.3 ("S2").**  In a twin-free triangle-free graph with a proper 3-colouring and a
positive point of `P_H`, every induced rotating hexagon is a strict hexagon frame. -/
theorem IsRotatingHex.isStrictHexFrame {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (hr : IsRotatingHex H c h) (htf : TriFree H) (htw : TwinFree H)
    (hc : ∀ x y, H.Adj x y → c x ≠ c y) {w : V → K} (hw : PosPoint H w) :
    IsStrictHexFrame H h := by
  refine ⟨hr.inj, hr.adj, fun y hy => ?_⟩
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp (hr.card_eq_two htf hc hw y)
  have hP : ∀ j, H.Adj y (h j) ↔ (j = a ∨ j = b) := by
    intro j
    have : j ∈ (univ.filter fun i => H.Adj y (h i)) ↔ j ∈ ({a, b} : Finset (Fin 6)) := by rw [hS]
    simpa using this
  have nab : ¬ hexAdj a b := fun e =>
    htf y (h a) (h b) ((hP a).mpr (Or.inl rfl)) ((hr.adj a b).mpr e) ((hP b).mpr (Or.inr rfl))
  rcases hex_pair a b hab nab with ⟨i, hi⟩ | ⟨k, hk⟩
  · -- the two neighbours are at distance 2: replace `h i` by `y`
    exfalso
    have hPi : ∀ j, H.Adj y (h j) ↔ hexAdj i j := fun j => (hP j).trans (hi j)
    have hcy : c y = c (h i) := by
      have n1 : c y ≠ c (h (i + 1)) := hc _ _ ((hPi _).mpr (hexAdj_succ i))
      have n2 : c y ≠ c (h (i + 5)) := hc _ _ ((hPi _).mpr (hexAdj_pred i))
      rcases hr.rot with hrot | hrot
      · have r1 := hrot i
        have r2 := hrot (i + 5)
        rw [fin6_pred] at r2
        rw [r1] at n1
        have : c (h (i + 5)) = c (h i) - 1 := eq_sub_of_add_eq r2.symm
        rw [this] at n2
        exact fin3_third _ _ n1 n2
      · have r1 := hrot i
        have r2 := hrot (i + 5)
        rw [fin6_pred] at r2
        rw [r1] at n1
        have : c (h (i + 5)) = c (h i) + 1 := eq_add_of_sub_eq r2.symm
        rw [this] at n2
        exact fin3_third _ _ n2 n1
    let h' : Fin 6 → V := Function.update h i y
    have hi' : h' i = y := Function.update_self i y h
    have hne' : ∀ j, j ≠ i → h' j = h j := fun j hj => Function.update_of_ne hj y h
    have hcol' : ∀ j, c (h' j) = c (h j) := by
      intro j
      by_cases e : j = i
      · rw [e, hi', hcy]
      · rw [hne' j e]
    have hr' : IsRotatingHex H c h' := by
      refine ⟨fun a' b' => ?_, ?_⟩
      · by_cases ea : a' = i <;> by_cases eb : b' = i
        · rw [ea, eb, hi']
          exact ⟨fun e => absurd e (H.loopless.irrefl _), fun e => absurd e (hexAdj_irrefl i)⟩
        · rw [ea, hi', hne' b' eb]
          exact hPi b'
        · rw [eb, hi', hne' a' ea, H.adj_comm, hPi a']
          exact ⟨hexAdj_symm _ _, hexAdj_symm _ _⟩
        · rw [hne' a' ea, hne' b' eb]
          exact hr.adj a' b'
      · rcases hr.rot with hrot | hrot
        · exact Or.inl fun j => by rw [hcol', hcol', hrot]
        · exact Or.inr fun j => by rw [hcol', hcol', hrot]
    have key : ∀ z, H.Adj z y ↔ H.Adj z (h i) := by
      intro z
      have c1 := hr.card_eq_two htf hc hw z
      have c2 := hr'.card_eq_two htf hc hw z
      rw [Finset.card_filter] at c1 c2
      rw [← Finset.add_sum_erase univ _ (mem_univ i)] at c1 c2
      have e : ∑ x ∈ univ.erase i, (if H.Adj z (h' x) then 1 else 0) =
          ∑ x ∈ univ.erase i, (if H.Adj z (h x) then 1 else 0) := by
        refine sum_congr rfl fun x hx => ?_
        rw [hne' x (Finset.ne_of_mem_erase hx)]
      rw [e, hi'] at c2
      have : (if H.Adj z y then 1 else 0) = (if H.Adj z (h i) then 1 else 0) := by omega
      by_cases h1 : H.Adj z y <;> by_cases h2 : H.Adj z (h i) <;> simp_all
    have : y = h i := htw y (h i) fun z => by
      rw [H.adj_comm y z, H.adj_comm (h i) z]
      exact key z
    exact hy i this
  · exact ⟨k, fun j => (hP j).trans (hk j)⟩

/-- **Theorem B (2), modulo the existence of a rotating hexagon.**  A twin-free MTF graph with a
proper 3-colouring, an induced rotating hexagon and a positive rational point in `P_H` is a strict
tower.  (By Lemma 4.2, `RunWords.lean`, a rotating hexagon exists unless `H` is an Andrásfai
graph.) -/
theorem strictTower_of_rotatingHex (htw : TwinFree H) (hm : IsMTF H) {c : V → Fin 3}
    (hc : ∀ x y, H.Adj x y → c x ≠ c y) {h : Fin 6 → V} (hr : IsRotatingHex H c h)
    {w : V → ℚ} (hw : PosPoint H w) : IsStrictTower H :=
  strictFrame_isStrictTower H htw hm hw (hr.isStrictHexFrame hm.1 htw hc hw)

end

end ZoomN3
