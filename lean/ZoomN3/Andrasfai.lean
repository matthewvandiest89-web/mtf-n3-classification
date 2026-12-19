/-
Andrásfai graphs `Γ_k` for ALL `k ≥ 1`:
twin-free, MTF, 3-colourable, `χ = 3` for `k ≥ 2` (`χ = 2` for `k = 1`), `k`-regular, a positive
integer weighting with all degrees strictly above a third and one with equality somewhere,
and Lemma 4.4 of the paper (no induced 6-cycle).  Consequences: Theorem B (1) with "not both",
Theorem B (2) exactly as stated.
-/
import ZoomN3.RunWords

namespace ZoomN3

/-- Adjacency of `Γ_k` on representatives in `[0, 3k−2]`: `k ≤ |a − b| ≤ 2k − 1`. -/
def AAdj (k a b : ℤ) : Prop := (k ≤ b - a ∧ b - a ≤ 2 * k - 1) ∨ (k ≤ a - b ∧ a - b ≤ 2 * k - 1)

theorem not_AAdj {k a b : ℤ} (h : ¬ AAdj k a b) :
    (b - a < k ∧ a - b < k) ∨ 2 * k ≤ b - a ∨ 2 * k ≤ a - b := by
  unfold AAdj at h; omega

theorem andrasfai_adj' {k : ℕ} (hk : 1 ≤ k) (i j : Fin (3 * k - 1)) :
    (andrasfai k).Adj i j ↔ AAdj k i.val j.val := by
  rw [andrasfai_adj hk]
  have hi := i.2
  have hj := j.2
  unfold AAdj
  rcases lt_trichotomy i.val j.val with h | h | h
  · have : (j.val + (3 * k - 1) - i.val) = (j.val - i.val) + (3 * k - 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : (j.val + (3 * k - 1) - i.val) = 3 * k - 1 := by omega
    rw [this, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Natural-number form of the adjacency. -/
theorem andrasfai_adj_nat {k : ℕ} (hk : 1 ≤ k) (i j : Fin (3 * k - 1)) :
    (andrasfai k).Adj i j ↔
      (i.val + k ≤ j.val ∧ j.val + 1 ≤ i.val + 2 * k) ∨
        (j.val + k ≤ i.val ∧ i.val + 1 ≤ j.val + 2 * k) := by
  rw [andrasfai_adj' hk]; unfold AAdj; omega

set_option maxHeartbeats 4000000 in
/-- The arithmetic core of Lemma 4.4: no six integers in `[0, 3k−2]` form an induced 6-cycle. -/
theorem hex_arith (k a b c d e f : ℤ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) (hf0 : 0 ≤ f)
    (ha : a < 3 * k - 1) (hb : b < 3 * k - 1) (hc : c < 3 * k - 1) (hd : d < 3 * k - 1)
    (he : e < 3 * k - 1) (hf : f < 3 * k - 1)
    (h01 : AAdj k a b) (h12 : AAdj k b c) (h23 : AAdj k c d) (h34 : AAdj k d e)
    (h45 : AAdj k e f) (h50 : AAdj k f a)
    (h02 : ¬ AAdj k a c) (h13 : ¬ AAdj k b d) (h24 : ¬ AAdj k c e) (h35 : ¬ AAdj k d f)
    (h40 : ¬ AAdj k e a) (h51 : ¬ AAdj k f b)
    (h03 : ¬ AAdj k a d) (h14 : ¬ AAdj k b e) (h25 : ¬ AAdj k c f) : False := by
  replace h02 := not_AAdj h02
  replace h13 := not_AAdj h13
  replace h24 := not_AAdj h24
  replace h35 := not_AAdj h35
  replace h40 := not_AAdj h40
  replace h51 := not_AAdj h51
  replace h03 := not_AAdj h03
  replace h14 := not_AAdj h14
  replace h25 := not_AAdj h25
  unfold AAdj at *
  rcases h01 with h01 | h01 <;> rcases h12 with h12 | h12 <;> rcases h23 with h23 | h23 <;>
  rcases h34 with h34 | h34 <;> rcases h45 with h45 | h45 <;> rcases h50 with h50 | h50 <;>
  omega

/-- **Lemma 4.4**: an Andrásfai graph has no induced 6-cycle. -/
theorem andrasfai_no_induced_hexagon (k : ℕ) (hk : 1 ≤ k) : ¬ HasInducedHexagon (andrasfai k) := by
  rintro ⟨h, hh⟩
  have H : ∀ i j, AAdj k (h i).val (h j).val ↔ hexAdj i j := fun i j => by
    rw [← andrasfai_adj' hk, hh]
  have b := fun i => (h i).2
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5
  refine hex_arith k (h 0).val (h 1).val (h 2).val (h 3).val (h 4).val (h 5).val
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((H 0 1).mpr (by decide)) ((H 1 2).mpr (by decide)) ((H 2 3).mpr (by decide))
    ((H 3 4).mpr (by decide)) ((H 4 5).mpr (by decide)) ((H 5 0).mpr (by decide))
    (fun x => absurd ((H 0 2).mp x) (by decide)) (fun x => absurd ((H 1 3).mp x) (by decide))
    (fun x => absurd ((H 2 4).mp x) (by decide)) (fun x => absurd ((H 3 5).mp x) (by decide))
    (fun x => absurd ((H 4 0).mp x) (by decide)) (fun x => absurd ((H 5 1).mp x) (by decide))
    (fun x => absurd ((H 0 3).mp x) (by decide)) (fun x => absurd ((H 1 4).mp x) (by decide))
    (fun x => absurd ((H 2 5).mp x) (by decide))

theorem hasInducedHexagon_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : HasInducedHexagon G) : HasInducedHexagon H := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun i => e (f i), fun i j => by rw [← hf i j]; exact e.map_rel_iff⟩

/-- **Theorem B (1)** with "not both". -/
theorem theoremB1_xor (V : Type) [Fintype V] (H : SimpleGraph V) (hV : 2 ≤ Fintype.card V)
    (htw : TwinFree H) (hm : IsMTF H) (hcol : H.Colorable 3) :
    (HasInducedHexagon H ∨ ∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k)) ∧
      ¬ (HasInducedHexagon H ∧ ∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k)) :=
  ⟨theoremB1 V H hV htw hm hcol, fun ⟨hh, k, hk, ⟨e⟩⟩ =>
    andrasfai_no_induced_hexagon k hk (hasInducedHexagon_iso e hh)⟩

/-- **Theorem B (2)** with the hypothesis exactly as printed ("`P_H` has a positive point and `H`
contains an induced 6-cycle").  The weight description is `strictHexFrame_wdeg` /
`tower_hex_forced`; `t* = 1/3` is `IsStrictTower.tight`. -/
theorem theoremB2 (V : Type) [Fintype V] (H : SimpleGraph V) (hV : 2 ≤ Fintype.card V)
    (htw : TwinFree H) (hm : IsMTF H) (hcol : H.Colorable 3) {w : V → ℚ} (hw : PosPoint H w)
    (hhex : HasInducedHexagon H) : IsStrictTower H := by
  rcases theoremB_forward V H hV htw hm hcol hw with ⟨k, hk, ⟨e⟩⟩ | h
  · exact absurd (hasInducedHexagon_iso e hhex) (andrasfai_no_induced_hexagon k hk)
  · exact h

/-! ### Structure of `Γ_k` for all `k` -/

theorem andrasfai_triFree (k : ℕ) (hk : 1 ≤ k) : TriFree (andrasfai k) := by
  intro a b c
  simp only [andrasfai_adj_nat hk]
  have := a.2; have := b.2; have := c.2
  omega

theorem andrasfai_commonNbr (k : ℕ) (hk : 1 ≤ k) : CommonNbr (andrasfai k) := by
  -- for a < b
  have key : ∀ a b : Fin (3 * k - 1), a.val < b.val → ¬ (andrasfai k).Adj a b →
      ∃ c, (andrasfai k).Adj a c ∧ (andrasfai k).Adj b c := by
    intro a b hab hna
    have ha := a.2
    have hb := b.2
    rw [andrasfai_adj_nat hk] at hna
    by_cases h1 : b.val + 1 ≤ a.val + k
    · by_cases h2 : b.val + k < 3 * k - 1
      · refine ⟨⟨b.val + k, h2⟩, ?_, ?_⟩ <;> rw [andrasfai_adj_nat hk] <;> simp only <;> omega
      · refine ⟨⟨a.val - k, by omega⟩, ?_, ?_⟩ <;> rw [andrasfai_adj_nat hk] <;> simp only <;> omega
    · refine ⟨⟨a.val + k, by omega⟩, ?_, ?_⟩ <;> rw [andrasfai_adj_nat hk] <;> simp only <;> omega
  intro a b hne hna
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact key a b h hna
  · exact absurd (Fin.ext h) hne
  · obtain ⟨c, h1, h2⟩ := key b a h (fun h' => hna h'.symm)
    exact ⟨c, h2, h1⟩

theorem andrasfai_isMTF (k : ℕ) (hk : 1 ≤ k) : IsMTF (andrasfai k) :=
  ⟨andrasfai_triFree k hk, andrasfai_commonNbr k hk⟩

theorem andrasfai_twinFree (k : ℕ) (hk : 1 ≤ k) : TwinFree (andrasfai k) := by
  have key : ∀ a b : Fin (3 * k - 1), a.val < b.val → ¬ Twins (andrasfai k) a b := by
    intro a b hab ht
    have ha := a.2
    have hb := b.2
    by_cases h1 : a.val + 2 * k ≤ b.val
    · have := ht ⟨a.val + 2 * k - 1, by omega⟩
      simp only [andrasfai_adj_nat hk] at this
      omega
    · by_cases h2 : k ≤ b.val
      · have := ht ⟨b.val - k, by omega⟩
        simp only [andrasfai_adj_nat hk] at this
        omega
      · have := ht ⟨b.val + 2 * k - 1, by omega⟩
        simp only [andrasfai_adj_nat hk] at this
        omega
  intro a b ht
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact absurd ht (key a b h)
  · exact Fin.ext h
  · exact absurd (fun z => (ht z).symm) (key b a h)

theorem andrasfai_colorable (k : ℕ) (hk : 1 ≤ k) : (andrasfai k).Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun i => if i.val < k then (0 : Fin 3) else if i.val < 2 * k then 1 else 2) ?_⟩
  intro a b hab
  rw [andrasfai_adj_nat hk] at hab
  have := a.2; have := b.2
  split_ifs <;> omega

theorem andrasfai_not_colorable_two (k : ℕ) (hk : 2 ≤ k) : ¬ (andrasfai k).Colorable 2 := by
  rintro ⟨C⟩
  have hk1 : 1 ≤ k := by omega
  let v0 : Fin (3 * k - 1) := ⟨0, by omega⟩
  let v1 : Fin (3 * k - 1) := ⟨2 * k - 1, by omega⟩
  let v2 : Fin (3 * k - 1) := ⟨k - 1, by omega⟩
  let v3 : Fin (3 * k - 1) := ⟨3 * k - 2, by omega⟩
  let v4 : Fin (3 * k - 1) := ⟨k, by omega⟩
  have a01 := Fin.val_ne_of_ne (C.valid (show (andrasfai k).Adj v0 v1 by
    rw [andrasfai_adj_nat hk1]; simp only [v0, v1]; omega))
  have a12 := Fin.val_ne_of_ne (C.valid (show (andrasfai k).Adj v1 v2 by
    rw [andrasfai_adj_nat hk1]; simp only [v2, v1]; omega))
  have a23 := Fin.val_ne_of_ne (C.valid (show (andrasfai k).Adj v2 v3 by
    rw [andrasfai_adj_nat hk1]; simp only [v2, v3]; omega))
  have a34 := Fin.val_ne_of_ne (C.valid (show (andrasfai k).Adj v3 v4 by
    rw [andrasfai_adj_nat hk1]; simp only [v4, v3]; omega))
  have a40 := Fin.val_ne_of_ne (C.valid (show (andrasfai k).Adj v4 v0 by
    rw [andrasfai_adj_nat hk1]; simp only [v0, v4]; omega))
  have b0 := (C v0).2
  have b1 := (C v1).2
  have b2 := (C v2).2
  have b3 := (C v3).2
  have b4 := (C v4).2
  omega

theorem andrasfai_chromaticNumber (k : ℕ) (hk : 2 ≤ k) : (andrasfai k).chromaticNumber = 3 := by
  have := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := andrasfai k)
    (n := 2)).mpr ⟨andrasfai_colorable k (by omega), andrasfai_not_colorable_two k hk⟩
  exact this.trans (by norm_num)

open Classical in
/-- `Γ_k` is `k`-regular. -/
theorem andrasfai_card_nbrs (k : ℕ) (hk : 1 ≤ k) (v : Fin (3 * k - 1)) :
    (Finset.univ.filter fun u => (andrasfai k).Adj v u).card = k := by
  have hv := v.2
  have hf : ∀ t, t < k →
      (if v.val + k + t < 3 * k - 1 then v.val + k + t else v.val + k + t - (3 * k - 1)) <
        3 * k - 1 := by
    intro t ht; split_ifs <;> omega
  symm
  conv_lhs => rw [← Finset.card_range k]
  refine Finset.card_bij (fun t ht => ⟨_, hf t (Finset.mem_range.mp ht)⟩) ?_ ?_ ?_
  · intro t ht
    have ht := Finset.mem_range.mp ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, andrasfai_adj_nat hk]
    split_ifs <;> omega
  · intro t ht t' ht' h
    have ht := Finset.mem_range.mp ht
    have ht' := Finset.mem_range.mp ht'
    have h := congrArg Fin.val h
    simp only at h
    split_ifs at h <;> omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, andrasfai_adj_nat hk] at hu
    have hu2 := u.2
    by_cases h : v.val < u.val
    · refine ⟨u.val - v.val - k, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
      simp only
      split_ifs <;> omega
    · refine ⟨u.val + (3 * k - 1) - v.val - k, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
      simp only
      split_ifs <;> omega

open Classical in
theorem andrasfai_wdeg_one (k : ℕ) (hk : 1 ≤ k) (v : Fin (3 * k - 1)) :
    wdeg (andrasfai k) (fun _ => (1 : ℕ)) v = k := by
  have h := andrasfai_card_nbrs k hk v
  rw [Finset.card_filter] at h
  refine Eq.trans ?_ h
  unfold wdeg
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl

/-- `t*(Γ_k) > 1/3`: the uniform weighting has `3·k > 3k − 1`. -/
theorem andrasfai_isAbove (k : ℕ) (hk : 1 ≤ k) : IsAbove (andrasfai k) := by
  refine ⟨fun _ => 1, fun _ => Nat.one_pos, fun v => ?_⟩
  rw [andrasfai_wdeg_one k hk]
  simp
  omega

open Classical in
/-- A positive integer weighting of `Γ_k` with `δ = n/3` exactly: weight 2 on one vertex. -/
theorem andrasfai_tight (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : Fin (3 * k - 1) → ℕ, (∀ v, 0 < m v) ∧ IntAdmissible (andrasfai k) m ∧
      ∃ v, ∑ u, m u = 3 * wdeg (andrasfai k) m v := by
  let v0 : Fin (3 * k - 1) := ⟨0, by omega⟩
  let m : Fin (3 * k - 1) → ℕ := fun u => if u = v0 then 2 else 1
  have hm : ∀ u, m u = 1 + if u = v0 then 1 else 0 := fun u => by simp only [m]; split_ifs <;> rfl
  have hsum : ∑ u, m u = 3 * k := by
    simp only [hm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hdeg : ∀ v, wdeg (andrasfai k) m v = k + if (andrasfai k).Adj v v0 then 1 else 0 := by
    intro v
    have h := andrasfai_wdeg_one k hk v
    refine Eq.trans ?_ (congrArg (· + if (andrasfai k).Adj v v0 then 1 else 0) h)
    unfold wdeg
    have e : (if (andrasfai k).Adj v v0 then 1 else 0) =
        ∑ u, if u = v0 then (if (andrasfai k).Adj v u then 1 else 0) else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ v0 (fun u => if (andrasfai k).Adj v u then 1 else 0)]
      simp
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hm]
    by_cases h2 : u = v0
    · subst h2; by_cases h1 : (andrasfai k).Adj v v0 <;> simp [h1]
    · by_cases h1 : (andrasfai k).Adj v u <;> simp [h1, h2]
  refine ⟨m, fun u => by simp only [m]; split_ifs <;> omega, fun v => ?_, v0, ?_⟩
  · rw [hsum, hdeg]; omega
  · rw [hsum, hdeg]; simp

/-- `Γ_1 = K_2` has chromatic number 2. -/
theorem andrasfai_one_chromaticNumber : (andrasfai 1).chromaticNumber = 2 := by
  have h1 : (andrasfai 1).Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk (fun i : Fin 2 => i) ?_⟩
    intro a b hab
    exact fun h => (andrasfai 1).loopless.irrefl a (h ▸ hab)
  have h2 : ¬ (andrasfai 1).Colorable 1 := by
    rintro ⟨C⟩
    have := C.valid (show (andrasfai 1).Adj (0 : Fin 2) 1 by
      rw [andrasfai_adj_nat le_rfl]; decide)
    exact this (Subsingleton.elim _ _)
  have := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := andrasfai 1)
    (n := 1)).mpr ⟨h1, h2⟩
  exact this.trans (by norm_num)

end ZoomN3
