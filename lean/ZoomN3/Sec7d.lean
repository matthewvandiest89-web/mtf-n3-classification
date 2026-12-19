/-
Paper §5.3: Lemma 7.7 (at most two groups in a fat staircase class).
-/
import ZoomN3.Sec7c

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ZoomN3


/-- The count of Lemma 7.7 as a finite statement.  Positions: `0 v, 1 x, 2 z₁, 3 z₂, 4 z₃, 5 c,
6 d, 7 c', 8 d'`.  Hypotheses: the neighbourhood is independent with respect to the ten edges
`vx, z₁c, z₁c', z₂c', dz₂, dz₃, d'z₃, cd, cd', c'd'`; it does not contain `x, z₁, z₂, z₃` nor
`v, z₁, z₂, z₃`; and it avoids the positions excluded by the class of the vertex. -/
theorem bool9' : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    ¬ (b0 = true ∧ b1 = true) → ¬ (b2 = true ∧ b5 = true) → ¬ (b2 = true ∧ b7 = true) →
    ¬ (b3 = true ∧ b7 = true) → ¬ (b6 = true ∧ b3 = true) → ¬ (b6 = true ∧ b4 = true) →
    ¬ (b8 = true ∧ b4 = true) → ¬ (b5 = true ∧ b6 = true) → ¬ (b5 = true ∧ b8 = true) →
    ¬ (b7 = true ∧ b8 = true) →
    ¬ (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true) →
    ¬ (b0 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true) →
    ((b0 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b6 = false ∧ b8 = false) ∨
     (b0 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b7 = false) ∨
     (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b6 = false ∧ b8 = false) ∨
     (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b7 = false) ∨
     (b0 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
     (b1 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
     (b2 = false ∧ b3 = false ∧ b4 = false) ∨
     (b0 = false ∧ b1 = false ∧ b5 = false ∧ b7 = false) ∨
     (b0 = false ∧ b1 = false ∧ b6 = false ∧ b8 = false)) →
    (if b0 = true then 1 else 0) + (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) +
      (if b3 = true then 1 else 0) + (if b4 = true then 1 else 0) + (if b5 = true then 1 else 0) +
      (if b6 = true then 1 else 0) + (if b7 = true then 1 else 0) + (if b8 = true then 1 else 0) ≤ 3 := by
  intro b0 b1 b2 b3 b4 b5 b6 b7 b8
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    cases b7 <;> cases b8 <;> simp

theorem bool9 : ∀ b : Fin 9 → Bool,
    ¬ (b 0 = true ∧ b 1 = true) → ¬ (b 2 = true ∧ b 5 = true) → ¬ (b 2 = true ∧ b 7 = true) →
    ¬ (b 3 = true ∧ b 7 = true) → ¬ (b 6 = true ∧ b 3 = true) → ¬ (b 6 = true ∧ b 4 = true) →
    ¬ (b 8 = true ∧ b 4 = true) → ¬ (b 5 = true ∧ b 6 = true) → ¬ (b 5 = true ∧ b 8 = true) →
    ¬ (b 7 = true ∧ b 8 = true) →
    ¬ (b 1 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = true) →
    ¬ (b 0 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = true) →
    ((b 0 = false ∧ b 2 = false ∧ b 3 = false ∧ b 4 = false ∧ b 6 = false ∧ b 8 = false) ∨
     (b 0 = false ∧ b 2 = false ∧ b 3 = false ∧ b 4 = false ∧ b 5 = false ∧ b 7 = false) ∨
     (b 1 = false ∧ b 2 = false ∧ b 3 = false ∧ b 4 = false ∧ b 6 = false ∧ b 8 = false) ∨
     (b 1 = false ∧ b 2 = false ∧ b 3 = false ∧ b 4 = false ∧ b 5 = false ∧ b 7 = false) ∨
     (b 0 = false ∧ b 5 = false ∧ b 6 = false ∧ b 7 = false ∧ b 8 = false) ∨
     (b 1 = false ∧ b 5 = false ∧ b 6 = false ∧ b 7 = false ∧ b 8 = false) ∨
     (b 2 = false ∧ b 3 = false ∧ b 4 = false) ∨
     (b 0 = false ∧ b 1 = false ∧ b 5 = false ∧ b 7 = false) ∨
     (b 0 = false ∧ b 1 = false ∧ b 6 = false ∧ b 8 = false)) →
    (Finset.univ.filter fun i => b i = true).card ≤ 3 := by
  intro b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  exact bool9' (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    h11 h12 h13

open Classical Finset

variable {V : Type} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

namespace S7

variable {f grp : V → ℕ} {N : ℕ} {c0 : Fin 3} (S : S7 H a u f grp N c0)
include S

/-- Lemma 7.7 for three ports in increasing groups. -/
theorem lemma_7_7_sorted {k : Fin 3} {r : ℕ} {iv ix lab : V → ℕ}
    (hst : Staircase H a u k r iv ix lab) (hr : 1 ≤ r) {z1 z2 z3 : V}
    (hz1 : PCl H a u k z1) (hz2 : PCl H a u k z2) (hz3 : PCl H a u k z3)
    (h12 : grp z1 < grp z2) (h23 : grp z2 < grp z3)
    (hl0 : lab z1 = 0 ∨ lab z2 = 0 ∨ lab z3 = 0)
    (hl1 : 1 ≤ lab z1 ∨ 1 ≤ lab z2 ∨ 1 ≤ lab z3) : False := by
  obtain ⟨htw, ⟨htf, hc⟩, w, hw⟩ := S.hn
  obtain ⟨v1, hv1, ev1⟩ := hst.iv_surj 1 hr
  obtain ⟨x1, hx1, ex1⟩ := hst.ix_surj 1 le_rfl (by omega)
  have v1x1 : H.Adj v1 x1 := (hst.adj_vx v1 x1 hv1 hx1).mpr (by omega)
  obtain ⟨c, d, hc1, hd1, ec, ed⟩ := S.between hz1 hz2 h12
  obtain ⟨c', d', hc2, hd2, ec', ed'⟩ := S.between hz2 hz3 h23
  have m12 := S.mod3 hz1 hz2 h12
  have m23 := S.mod3 hz2 hz3 h23
  have vz : ∀ z, PCl H a u k z → 1 ≤ lab z → H.Adj v1 z :=
    fun z hz hl => (hst.adj_vz v1 z hv1 hz).mpr (by omega)
  have xz : ∀ z, PCl H a u k z → lab z = 0 → H.Adj x1 z :=
    fun z hz hl => (hst.adj_xz x1 z hx1 hz).mpr (by omega)
  let h : Fin 9 → V := ![v1, x1, z1, z2, z3, c, d, c', d']
  have hle : ∀ y, (univ.filter fun i => H.Adj y (h i)).card ≤ 3 := by
    intro y
    have nb : ∀ {p : Prop}, ¬ p → decide p = false := fun hp => decide_eq_false hp
    have key := bool9 (fun i => decide (H.Adj y (h i)))
      (fun ⟨e1, e2⟩ => htf y v1 x1 (of_decide_eq_true e1) v1x1 (of_decide_eq_true e2))
      (fun ⟨e1, e2⟩ => htf y z1 c (of_decide_eq_true e1) ((S.adjP hz1 hc1).mpr (by omega))
        (of_decide_eq_true e2))
      (fun ⟨e1, e2⟩ => htf y z1 c' (of_decide_eq_true e1) ((S.adjP hz1 hc2).mpr (by omega))
        (of_decide_eq_true e2))
      (fun ⟨e1, e2⟩ => htf y z2 c' (of_decide_eq_true e1) ((S.adjP hz2 hc2).mpr (by omega))
        (of_decide_eq_true e2))
      (fun ⟨e1, e2⟩ => htf y d z2 (of_decide_eq_true e1) ((S.adjP' hd1 hz2).mpr (by omega))
        (of_decide_eq_true e2))
      (fun ⟨e1, e2⟩ => htf y d z3 (of_decide_eq_true e1) ((S.adjP' hd1 hz3).mpr (by omega))
        (of_decide_eq_true e2))
      (fun ⟨e1, e2⟩ => htf y d' z3 (of_decide_eq_true e1) ((S.adjP' hd2 hz3).mpr (by omega))
        (of_decide_eq_true e2))
      (fun ⟨e1, e2⟩ => htf y c d (of_decide_eq_true e1) ((S.adjP hc1 hd1).mpr (by omega))
        (of_decide_eq_true e2))
      (fun ⟨e1, e2⟩ => htf y c d' (of_decide_eq_true e1) ((S.adjP hc1 hd2).mpr (by omega))
        (of_decide_eq_true e2))
      (fun ⟨e1, e2⟩ => htf y c' d' (of_decide_eq_true e1) ((S.adjP hc2 hd2).mpr (by omega))
        (of_decide_eq_true e2))
      (fun ⟨e1, e2, e3, e4⟩ => by
        rcases hl0 with hl | hl | hl
        · exact htf y x1 z1 (of_decide_eq_true e1) (xz z1 hz1 hl) (of_decide_eq_true e2)
        · exact htf y x1 z2 (of_decide_eq_true e1) (xz z2 hz2 hl) (of_decide_eq_true e3)
        · exact htf y x1 z3 (of_decide_eq_true e1) (xz z3 hz3 hl) (of_decide_eq_true e4))
      (fun ⟨e1, e2, e3, e4⟩ => by
        rcases hl1 with hl | hl | hl
        · exact htf y v1 z1 (of_decide_eq_true e1) (vz z1 hz1 hl) (of_decide_eq_true e2)
        · exact htf y v1 z2 (of_decide_eq_true e1) (vz z2 hz2 hl) (of_decide_eq_true e3)
        · exact htf y v1 z3 (of_decide_eq_true e1) (vz z3 hz3 hl) (of_decide_eq_true e4))
      (by
        rcases S.hQ.cls y with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · by_cases hjk : j = k
          · subst hjk
            right; right; right; right; left
            exact ⟨nb (S.hQ.AA hj hv1), nb fun e => S.hQ.PA hc1 hj (fin3_s1 j).symm e.symm,
              nb fun e => S.hQ.PA hd1 hj (fin3_ss j).symm e.symm,
              nb fun e => S.hQ.PA hc2 hj (fin3_s1 j).symm e.symm,
              nb fun e => S.hQ.PA hd2 hj (fin3_ss j).symm e.symm⟩
          · rcases fin3_two j k hjk with rfl | rfl
            · left
              exact ⟨nb (S.hQ.AA hj hv1), nb fun e => S.hQ.PA hz1 hj hjk e.symm,
                nb fun e => S.hQ.PA hz2 hj hjk e.symm, nb fun e => S.hQ.PA hz3 hj hjk e.symm,
                nb fun e => S.hQ.PA hd1 hj (fin3_s_ss k) e.symm,
                nb fun e => S.hQ.PA hd2 hj (fin3_s_ss k) e.symm⟩
            · right; left
              exact ⟨nb (S.hQ.AA hj hv1), nb fun e => S.hQ.PA hz1 hj hjk e.symm,
                nb fun e => S.hQ.PA hz2 hj hjk e.symm, nb fun e => S.hQ.PA hz3 hj hjk e.symm,
                nb fun e => S.hQ.PA hc1 hj (fin3_s_ss k).symm e.symm,
                nb fun e => S.hQ.PA hc2 hj (fin3_s_ss k).symm e.symm⟩
        · by_cases hjk : j = k
          · subst hjk
            right; right; right; right; right; left
            exact ⟨nb (S.hQ.UU hj hx1), nb fun e => S.hQ.PU hc1 hj (fin3_s1 j).symm e.symm,
              nb fun e => S.hQ.PU hd1 hj (fin3_ss j).symm e.symm,
              nb fun e => S.hQ.PU hc2 hj (fin3_s1 j).symm e.symm,
              nb fun e => S.hQ.PU hd2 hj (fin3_ss j).symm e.symm⟩
          · rcases fin3_two j k hjk with rfl | rfl
            · right; right; left
              exact ⟨nb (S.hQ.UU hj hx1), nb fun e => S.hQ.PU hz1 hj hjk e.symm,
                nb fun e => S.hQ.PU hz2 hj hjk e.symm, nb fun e => S.hQ.PU hz3 hj hjk e.symm,
                nb fun e => S.hQ.PU hd1 hj (fin3_s_ss k) e.symm,
                nb fun e => S.hQ.PU hd2 hj (fin3_s_ss k) e.symm⟩
            · right; right; right; left
              exact ⟨nb (S.hQ.UU hj hx1), nb fun e => S.hQ.PU hz1 hj hjk e.symm,
                nb fun e => S.hQ.PU hz2 hj hjk e.symm, nb fun e => S.hQ.PU hz3 hj hjk e.symm,
                nb fun e => S.hQ.PU hc1 hj (fin3_s_ss k).symm e.symm,
                nb fun e => S.hQ.PU hc2 hj (fin3_s_ss k).symm e.symm⟩
        · by_cases hjk : j = k
          · subst hjk
            right; right; right; right; right; right; left
            exact ⟨nb (S.hQ.PP hj hz1), nb (S.hQ.PP hj hz2), nb (S.hQ.PP hj hz3)⟩
          · rcases fin3_two j k hjk with rfl | rfl
            · right; right; right; right; right; right; right; left
              exact ⟨nb (S.not_AU hj (Or.inl hv1) hjk), nb (S.not_AU hj (Or.inr hx1) hjk),
                nb (S.hQ.PP hj hc1), nb (S.hQ.PP hj hc2)⟩
            · right; right; right; right; right; right; right; right
              exact ⟨nb (S.not_AU hj (Or.inl hv1) hjk), nb (S.not_AU hj (Or.inr hx1) hjk),
                nb (S.hQ.PP hj hd1), nb (S.hQ.PP hj hd2)⟩)
    simpa using key
  have hnf : IsNearFrame H 3 (cnt h) := by
    refine ⟨by rw [sum_cnt']; simp, fun y => ?_⟩
    rw [wdeg_cnt']
    convert hle y
  have hf := hnf.isFrame H hw
  have := hf.even
  exact absurd this (by decide)

/-- **Lemma 7.7**, for a staircase position of any size `r ≥ 1` (no hypothesis on the other
positions is needed): the ports of class `k` lie in at most two groups. -/
theorem lemma_7_7 {k : Fin 3} {r : ℕ} {iv ix lab : V → ℕ}
    (hst : Staircase H a u k r iv ix lab) (hr : 1 ≤ r) {p1 p2 p3 : V}
    (hp1 : PCl H a u k p1) (hp2 : PCl H a u k p2) (hp3 : PCl H a u k p3)
    (n12 : grp p1 ≠ grp p2) (n13 : grp p1 ≠ grp p3) (n23 : grp p2 ≠ grp p3) : False := by
  -- unsorted version of the core
  have core : ∀ t1 t2 t3, PCl H a u k t1 → PCl H a u k t2 → PCl H a u k t3 →
      grp t1 ≠ grp t2 → grp t1 ≠ grp t3 → grp t2 ≠ grp t3 →
      (lab t1 = 0 ∨ lab t2 = 0 ∨ lab t3 = 0) → (1 ≤ lab t1 ∨ 1 ≤ lab t2 ∨ 1 ≤ lab t3) → False := by
    intro t1 t2 t3 h1 h2 h3 m12 m13 m23 l0 l1
    by_cases c12 : grp t1 < grp t2 <;> by_cases c13 : grp t1 < grp t3 <;>
      by_cases c23 : grp t2 < grp t3
    · exact S.lemma_7_7_sorted hst hr h1 h2 h3 (by omega) (by omega) (by omega) (by omega)
    · exact S.lemma_7_7_sorted hst hr h1 h3 h2 (by omega) (by omega) (by omega) (by omega)
    · omega
    · exact S.lemma_7_7_sorted hst hr h3 h1 h2 (by omega) (by omega) (by omega) (by omega)
    · exact S.lemma_7_7_sorted hst hr h2 h1 h3 (by omega) (by omega) (by omega) (by omega)
    · omega
    · exact S.lemma_7_7_sorted hst hr h2 h3 h1 (by omega) (by omega) (by omega) (by omega)
    · exact S.lemma_7_7_sorted hst hr h3 h2 h1 (by omega) (by omega) (by omega) (by omega)
  have pick : ∀ g1 g2 : ℕ, ∃ y, PCl H a u k y ∧ grp y ≠ g1 ∧ grp y ≠ g2 := by
    intro g1 g2
    by_cases h1 : grp p1 ≠ g1 ∧ grp p1 ≠ g2
    · exact ⟨p1, hp1, h1⟩
    · by_cases h2 : grp p2 ≠ g1 ∧ grp p2 ≠ g2
      · exact ⟨p2, hp2, h2⟩
      · exact ⟨p3, hp3, by omega, by omega⟩
  obtain ⟨b0, hb0, eb0⟩ := hst.lab_surj 0 (by omega)
  obtain ⟨b1, hb1, eb1⟩ := hst.lab_surj 1 hr
  by_cases h : grp b0 = grp b1
  · obtain ⟨y, hy, y1, -⟩ := pick (grp b0) (grp b0)
    obtain ⟨t, ht, t1, t2⟩ := pick (grp y) (grp b0)
    by_cases hl : lab y = 0
    · exact core y b1 t hy hb1 ht (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact core y b0 t hy hb0 ht (by omega) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨t, ht, t1, t2⟩ := pick (grp b0) (grp b1)
    exact core b0 b1 t hb0 hb1 ht h (by omega) (by omega) (by omega) (by omega)

end S7

end ZoomN3
