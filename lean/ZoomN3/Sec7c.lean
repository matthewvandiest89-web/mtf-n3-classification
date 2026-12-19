/-
Paper §5.3: the bundled setting `S7`, Lemma 7.2 (c), Lemma 7.4, Lemma 7.5, Lemma 7.7.
"Groups" are handled through the group index `grp` (ports of one class lie in the same group iff
they have the same index; consecutive groups have indices `g, g+1` and classes `k, k+1`).
-/
import ZoomN3.Sec7b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ZoomN3

open Classical Finset

variable {V : Type} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

/-- Setting of §7 after Lemma 7.1: normal form, hexagon frame, port order `f`, group index `grp`,
number of groups `N`, class `c0` of the first group. -/
structure S7 (H : SimpleGraph V) (a u : Fin 3 → V) (f grp : V → ℕ) (N : ℕ) (c0 : Fin 3) :
    Prop where
  hQ : HexFr H a u
  hn : NormalForm H
  ord : PortOrd H a u f
  g_lt : ∀ k k' z z', PCl H a u k z → PCl H a u k' z' → k ≠ k' → (f z < f z' ↔ grp z < grp z')
  g_cls : ∀ k z, PCl H a u k z → k = c0 + c3 (grp z)
  g_N : ∀ g, g < N ↔ ∃ k z, PCl H a u k z ∧ grp z = g

noncomputable def portCls (H : SimpleGraph V) (a u : Fin 3 → V) (y : V) : Fin 3 :=
  if h : ∃ k, PCl H a u k y then h.choose else 0

theorem portCls_eq {k : Fin 3} {y : V} (h : PCl H a u k y) : portCls H a u y = k := by
  have h' : ∃ k, PCl H a u k y := ⟨k, h⟩
  unfold portCls
  rw [dif_pos h']
  exact h'.choose_spec.idx h

theorem exists_S7 (hQ : HexFr H a u) (hn : NormalForm H) (hfat : FatFr H a u) :
    ∃ f grp N c0, S7 H a u f grp N c0 := by
  obtain ⟨f, finj, fadj⟩ := hQ.lemma_7_1 hn hfat
  have hf : PortOrd H a u f := ⟨finj, fadj⟩
  obtain ⟨grp, N, c0, g1, g2, g3, g4⟩ := exists_grp (P := fun y => ∃ k, PCl H a u k y) (f := f)
    (cls := portCls H a u)
    (fun z z' ⟨k, hz⟩ ⟨k', hz'⟩ e => finj k k' z z' hz hz' e)
    (fun z z' ⟨k, hz⟩ ⟨k', hz'⟩ e hlt => by
      rw [portCls_eq hz, portCls_eq hz'] at e
      subst e
      obtain ⟨y, hy, y1, y2⟩ := hf.run hQ hn.2.1.2 hz hz' hlt
      exact ⟨y, ⟨_, hy⟩, y1, y2⟩)
  refine ⟨f, grp, N, c0, hQ, hn, hf, ?_, ?_, ?_⟩
  · intro k k' z z' hz hz' hne
    exact g1 z z' ⟨k, hz⟩ ⟨k', hz'⟩ (by rw [portCls_eq hz, portCls_eq hz']; exact hne)
  · intro k z hz
    rw [← portCls_eq hz]
    exact g3 z ⟨k, hz⟩
  · intro g
    rw [g4]
    constructor
    · rintro ⟨z, ⟨k, hz⟩, e⟩; exact ⟨k, z, hz, e⟩
    · rintro ⟨k, z, hz, e⟩; exact ⟨z, ⟨k, hz⟩, e⟩

theorem fin3_ss : ∀ k : Fin 3, k + 1 + 1 ≠ k := by decide
theorem fin3_s_ss : ∀ k : Fin 3, k + 1 ≠ k + 1 + 1 := by decide
theorem fin3_two : ∀ j k : Fin 3, j ≠ k → j = k + 1 ∨ j = k + 1 + 1 := by decide

/-- a vertex adjacent to exactly the frame vertices at two positions -/
theorem IsHexFrame.two {h : Fin 6 → V} (hh : IsHexFrame H h) (y : V) (i j : Fin 6) (hij : i ≠ j)
    (hno : ∀ t, t ≠ i → t ≠ j → ¬ H.Adj y (h t)) : H.Adj y (h i) ∧ H.Adj y (h j) := by
  have hsub : (univ.filter fun t => H.Adj y (h t)) ⊆ {i, j} := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    simp only [mem_insert, mem_singleton]
    by_contra hcon
    push Not at hcon
    exact hno t hcon.1 hcon.2 ht
  have h2 : (univ.filter fun t => H.Adj y (h t)).card = 2 := by convert hh.2 y
  have heq := eq_of_subset_of_card_le hsub (by rw [h2, card_pair hij])
  have hi : i ∈ univ.filter fun t => H.Adj y (h t) := by rw [heq]; simp
  have hj : j ∈ univ.filter fun t => H.Adj y (h t) := by rw [heq]; simp
  simp only [mem_filter, mem_univ, true_and] at hi hj
  exact ⟨hi, hj⟩

namespace S7

variable {f grp : V → ℕ} {N : ℕ} {c0 : Fin 3} (S : S7 H a u f grp N c0)
include S

theorem adjP {k : Fin 3} {z z' : V} (hz : PCl H a u k z) (hz' : PCl H a u (k + 1) z') :
    H.Adj z z' ↔ grp z < grp z' :=
  (S.ord.adj k z z' hz hz').trans (S.g_lt _ _ z z' hz hz' (fin3_s1 k).symm)

theorem adjP' {k : Fin 3} {z z' : V} (hz : PCl H a u (k + 1 + 1) z) (hz' : PCl H a u k z') :
    H.Adj z z' ↔ grp z < grp z' := by
  have h : PCl H a u (k + 1 + 1 + 1) z' := by rw [fin3_add3]; exact hz'
  exact S.adjP hz h

theorem mod3 {k : Fin 3} {z z' : V} (hz : PCl H a u k z) (hz' : PCl H a u k z')
    (h : grp z < grp z') : grp z + 3 ≤ grp z' := by
  have e1 := S.g_cls k z hz
  have e2 := S.g_cls k z' hz'
  have e3 : c3 (grp z) = c3 (grp z') := add_left_cancel (e1.symm.trans e2)
  have := congrArg Fin.val e3
  simp only [c3] at this
  omega

theorem cls_succ {k j : Fin 3} {z y : V} (hz : PCl H a u k z) (hy : PCl H a u j y)
    (e : grp y = grp z + 1) : j = k + 1 := by
  rw [S.g_cls j y hy, e, c3_succ, ← S.g_cls k z hz]

theorem grp_lt_N {k : Fin 3} {z : V} (hz : PCl H a u k z) : grp z < N :=
  (S.g_N _).mpr ⟨k, z, hz, rfl⟩

/-- between two groups of class `k` there are groups of classes `k+1`, `k+2` right after the
first one -/
theorem between {k : Fin 3} {z z' : V} (hz : PCl H a u k z) (hz' : PCl H a u k z')
    (h : grp z < grp z') :
    ∃ c d, PCl H a u (k + 1) c ∧ PCl H a u (k + 1 + 1) d ∧ grp c = grp z + 1 ∧
      grp d = grp z + 2 := by
  have h3 := S.mod3 hz hz' h
  have hN := S.grp_lt_N hz'
  obtain ⟨j, c, hc, ec⟩ := (S.g_N (grp z + 1)).mp (by omega)
  obtain ⟨j', d, hd, ed⟩ := (S.g_N (grp z + 2)).mp (by omega)
  have e1 := S.cls_succ hz hc ec
  subst e1
  have e2 := S.cls_succ hc hd (by omega)
  subst e2
  exact ⟨c, d, hc, hd, ec, ed⟩

theorem not_AU {i k : Fin 3} {y s : V} (hy : PCl H a u i y)
    (hs : ACl H a u k s ∨ UCl H a u k s) (hik : i ≠ k) : ¬ H.Adj y s := by
  rcases hs with h | h
  · exact S.hQ.PA hy h (Ne.symm hik)
  · exact S.hQ.PU hy h (Ne.symm hik)

/-- **Lemma 7.2 (c)**: two ports of one group with the same label are equal. -/
theorem port_unique {k : Fin 3} {r : ℕ} {iv ix lab : V → ℕ}
    (hst : Staircase H a u k r iv ix lab) {z z' : V} (hz : PCl H a u k z)
    (hz' : PCl H a u k z') (hg : grp z = grp z') (hl : lab z = lab z') : z = z' := by
  have key : ∀ z z', PCl H a u k z → PCl H a u k z' → grp z = grp z' → lab z = lab z' →
      ∀ y, H.Adj z y → H.Adj z' y := by
    intro z z' hz hz' hg hl y e
    rcases S.hQ.nbrP hz e with hA | hU | ⟨j, hj, hP⟩
    · have := (hst.adj_vz y z hA hz).mp e.symm
      exact ((hst.adj_vz y z' hA hz').mpr (by omega)).symm
    · have := (hst.adj_xz y z hU hz).mp e.symm
      exact ((hst.adj_xz y z' hU hz').mpr (by omega)).symm
    · rcases fin3_two j k hj with rfl | rfl
      · have := (S.adjP hz hP).mp e
        exact (S.adjP hz' hP).mpr (by omega)
      · have := (S.adjP' hP hz).mp e.symm
        exact ((S.adjP' hP hz').mpr (by omega)).symm
  exact S.hn.1 z z' fun y => ⟨key z z' hz hz' hg hl y, key z' z hz' hz hg.symm hl.symm y⟩

/-- **Lemma 7.4 (a)** in a slightly more general form: for adjacent `s, t ∈ Ā_k ∪ Ū_k` and ports
`z₋ ≺ c ≺ d ≺ z₊` of classes `k, k+1, k+2, k` with `s ∼ z₋`, `t ∼ z₊`, the closed walk
`s z₋ c d z₊ t` is a hexagon frame.  (The groups need not be neighbouring.) -/
theorem frame_7_4 {k : Fin 3} {s t zm zp c d : V}
    (hs : ACl H a u k s ∨ UCl H a u k s) (ht : ACl H a u k t ∨ UCl H a u k t) (st : H.Adj s t)
    (hzm : PCl H a u k zm) (hzp : PCl H a u k zp) (hc : PCl H a u (k + 1) c)
    (hd : PCl H a u (k + 1 + 1) d) (szm : H.Adj s zm) (tzp : H.Adj t zp)
    (g1 : grp zm < grp c) (g2 : grp c < grp d) (g3 : grp d < grp zp) :
    IsHexFrame H ![s, zm, c, d, zp, t] := by
  apply isHexFrame_of_walk S.hn
  · intro i
    fin_cases i
    · exact szm
    · exact (S.adjP hzm hc).mpr g1
    · exact (S.adjP hc hd).mpr g2
    · exact (S.adjP' hd hzp).mpr g3
    · exact tzp.symm
    · exact st.symm
  · rintro y ⟨e1, e2, e3⟩
    obtain ⟨i, -, hi, hy⟩ := S.hQ.P_common hc hzp (fin3_s1 k) e2.symm e3.symm
    exact S.not_AU hy hs hi e1
  · rintro y ⟨e1, e2, e3⟩
    obtain ⟨i, hi, -, hy⟩ := S.hQ.P_common hzm hd (fin3_ss k).symm e1.symm e2.symm
    exact S.not_AU hy ht hi e3

/-- **Lemma 7.4 (b)**: in the situation of Lemma 7.4 (a) no other position has an extra. -/
theorem one_fat {k : Fin 3} {s t zm zp c d : V} (hh : IsHexFrame H ![s, zm, c, d, zp, t])
    (hst : (ACl H a u k s ∧ UCl H a u k t) ∨ (UCl H a u k s ∧ ACl H a u k t))
    (hzm : PCl H a u k zm) (hzp : PCl H a u k zp) (hc : PCl H a u (k + 1) c)
    (hd : PCl H a u (k + 1 + 1) d) {j : Fin 3} (hj : j ≠ k) {v0 : V} (hv0 : ACl H a u j v0)
    (hne : v0 ≠ a j) : False := by
  obtain ⟨⟨x0, hx0, vx0⟩, -⟩ := S.hQ.E0 S.hn.2.1.2 S.hn.1 hv0 hne
  have n1 : ¬ H.Adj v0 zm := fun e => S.hQ.PA hzm hv0 hj e.symm
  have n2 : ¬ H.Adj v0 zp := fun e => S.hQ.PA hzp hv0 hj e.symm
  have m1 : ¬ H.Adj x0 zm := fun e => S.hQ.PU hzm hx0 hj e.symm
  have m2 : ¬ H.Adj x0 zp := fun e => S.hQ.PU hzp hx0 hj e.symm
  rcases fin3_two j k hj with rfl | rfl
  · have n3 : ¬ H.Adj v0 d := fun e => S.hQ.PA hd hv0 (fin3_s_ss k) e.symm
    have m3 : ¬ H.Adj x0 d := fun e => S.hQ.PU hd hx0 (fin3_s_ss k) e.symm
    rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have n4 : ¬ H.Adj v0 s := S.hQ.AA hv0 hs
      have m4 : ¬ H.Adj x0 t := S.hQ.UU hx0 ht
      have h1 := (hh.two v0 2 5 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact n1 | exact n2 | exact n3 | exact n4)).1
      have h2 := (hh.two x0 2 0 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact m1 | exact m2 | exact m3 | exact m4)).1
      exact S.hQ.tf v0 x0 c vx0 h2 h1
    · have n4 : ¬ H.Adj v0 t := S.hQ.AA hv0 ht
      have m4 : ¬ H.Adj x0 s := S.hQ.UU hx0 hs
      have h1 := (hh.two v0 2 0 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact n1 | exact n2 | exact n3 | exact n4)).1
      have h2 := (hh.two x0 2 5 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact m1 | exact m2 | exact m3 | exact m4)).1
      exact S.hQ.tf v0 x0 c vx0 h2 h1
  · have n3 : ¬ H.Adj v0 c := fun e => S.hQ.PA hc hv0 (fin3_s_ss k).symm e.symm
    have m3 : ¬ H.Adj x0 c := fun e => S.hQ.PU hc hx0 (fin3_s_ss k).symm e.symm
    rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have n4 : ¬ H.Adj v0 s := S.hQ.AA hv0 hs
      have m4 : ¬ H.Adj x0 t := S.hQ.UU hx0 ht
      have h1 := (hh.two v0 3 5 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact n1 | exact n2 | exact n3 | exact n4)).1
      have h2 := (hh.two x0 3 0 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact m1 | exact m2 | exact m3 | exact m4)).1
      exact S.hQ.tf v0 x0 d vx0 h2 h1
    · have n4 : ¬ H.Adj v0 t := S.hQ.AA hv0 ht
      have m4 : ¬ H.Adj x0 s := S.hQ.UU hx0 hs
      have h1 := (hh.two v0 3 0 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact n1 | exact n2 | exact n3 | exact n4)).1
      have h2 := (hh.two x0 3 5 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact m1 | exact m2 | exact m3 | exact m4)).1
      exact S.hQ.tf v0 x0 d vx0 h2 h1

/-- **Lemma 7.5 (one group).** If position `k` is a staircase of size `r ≥ 1` and `r ≥ 2` or
another position has an extra, then all ports of class `k` lie in one group. -/
theorem lemma_7_5 {k : Fin 3} {r : ℕ} {iv ix lab : V → ℕ}
    (hst : Staircase H a u k r iv ix lab) (hr : 1 ≤ r)
    (h2 : 2 ≤ r ∨ ∃ j v0, j ≠ k ∧ ACl H a u j v0 ∧ v0 ≠ a j) :
    ∀ z z', PCl H a u k z → PCl H a u k z' → grp z = grp z' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, q, hp, hq, hpq⟩ := hcon
  obtain ⟨v1, hv1, ev1⟩ := hst.iv_surj 1 hr
  obtain ⟨x1, hx1, ex1⟩ := hst.ix_surj 1 le_rfl (by omega)
  have v1x1 : H.Adj v1 x1 := (hst.adj_vx v1 x1 hv1 hx1).mpr (by omega)
  obtain ⟨b0, hb0, eb0⟩ := hst.lab_surj 0 (by omega)
  obtain ⟨b1, hb1, eb1⟩ := hst.lab_surj 1 hr
  have hsel : ∃ z z', PCl H a u k z ∧ PCl H a u k z' ∧ 1 ≤ lab z ∧ lab z' = 0 ∧
      grp z ≠ grp z' := by
    by_cases h : grp b1 = grp b0
    · have hex : ∃ y, PCl H a u k y ∧ grp y ≠ grp b0 := by
        by_cases h' : grp p = grp b0
        · exact ⟨q, hq, by omega⟩
        · exact ⟨p, hp, h'⟩
      obtain ⟨y, hy, ey⟩ := hex
      by_cases hl : lab y = 0
      · exact ⟨b1, y, hb1, hy, by omega, hl, by omega⟩
      · exact ⟨y, b0, hy, hb0, by omega, eb0, ey⟩
    · exact ⟨b1, b0, hb1, hb0, by omega, eb0, h⟩
  obtain ⟨z, z', hz, hz', lz, lz', hg⟩ := hsel
  have v1z : H.Adj v1 z := (hst.adj_vz v1 z hv1 hz).mpr (by omega)
  have x1z' : H.Adj x1 z' := (hst.adj_xz x1 z' hx1 hz').mpr (by omega)
  rcases Nat.lt_or_gt_of_ne hg with hlt | hlt
  · obtain ⟨c, d, hcc, hdd, ec, ed⟩ := S.between hz hz' hlt
    have h3 := S.mod3 hz hz' hlt
    have hh := S.frame_7_4 (Or.inl hv1) (Or.inr hx1) v1x1 hz hz' hcc hdd v1z x1z'
      (by omega) (by omega) (by omega)
    rcases h2 with h2 | ⟨j, v0, hj, hv0, hne⟩
    · obtain ⟨x2, hx2, ex2⟩ := hst.ix_surj 2 (by omega) (by omega)
      obtain ⟨vr, hvr, evr⟩ := hst.iv_surj r le_rfl
      have a1 : ¬ H.Adj x2 v1 := fun e => by
        have := (hst.adj_vx v1 x2 hv1 hx2).mp e.symm; omega
      have a2 : ¬ H.Adj x2 x1 := S.hQ.UU hx2 hx1
      have a3 : ¬ H.Adj x2 c := fun e => S.hQ.PU hcc hx2 (fin3_s1 k).symm e.symm
      have a4 : ¬ H.Adj x2 d := fun e => S.hQ.PU hdd hx2 (fin3_ss k).symm e.symm
      have hx2z := (hh.two x2 1 4 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact a1 | exact a2 | exact a3 | exact a4)).1
      have b1' : ¬ H.Adj vr v1 := S.hQ.AA hvr hv1
      have b2 : ¬ H.Adj vr c := fun e => S.hQ.PA hcc hvr (fin3_s1 k).symm e.symm
      have b3 : ¬ H.Adj vr d := fun e => S.hQ.PA hdd hvr (fin3_ss k).symm e.symm
      have b4 : ¬ H.Adj vr z' := fun e => by
        have := (hst.adj_vz vr z' hvr hz').mp e; omega
      have hvrz := (hh.two vr 1 5 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact b1' | exact b2 | exact b3 | exact b4)).1
      have := (hst.adj_xz x2 z hx2 hz).mp hx2z
      have := (hst.adj_vz vr z hvr hz).mp hvrz
      omega
    · exact S.one_fat hh (Or.inl ⟨hv1, hx1⟩) hz hz' hcc hdd hj hv0 hne
  · obtain ⟨c, d, hcc, hdd, ec, ed⟩ := S.between hz' hz hlt
    have h3 := S.mod3 hz' hz hlt
    have hh := S.frame_7_4 (Or.inr hx1) (Or.inl hv1) v1x1.symm hz' hz hcc hdd x1z' v1z
      (by omega) (by omega) (by omega)
    rcases h2 with h2 | ⟨j, v0, hj, hv0, hne⟩
    · obtain ⟨x2, hx2, ex2⟩ := hst.ix_surj 2 (by omega) (by omega)
      obtain ⟨vr, hvr, evr⟩ := hst.iv_surj r le_rfl
      have a1 : ¬ H.Adj x2 v1 := fun e => by
        have := (hst.adj_vx v1 x2 hv1 hx2).mp e.symm; omega
      have a2 : ¬ H.Adj x2 x1 := S.hQ.UU hx2 hx1
      have a3 : ¬ H.Adj x2 c := fun e => S.hQ.PU hcc hx2 (fin3_s1 k).symm e.symm
      have a4 : ¬ H.Adj x2 d := fun e => S.hQ.PU hdd hx2 (fin3_ss k).symm e.symm
      have hx2z := (hh.two x2 1 4 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact a1 | exact a2 | exact a3 | exact a4)).2
      have b1' : ¬ H.Adj vr v1 := S.hQ.AA hvr hv1
      have b2 : ¬ H.Adj vr c := fun e => S.hQ.PA hcc hvr (fin3_s1 k).symm e.symm
      have b3 : ¬ H.Adj vr d := fun e => S.hQ.PA hdd hvr (fin3_ss k).symm e.symm
      have b4 : ¬ H.Adj vr z' := fun e => by
        have := (hst.adj_vz vr z' hvr hz').mp e; omega
      have hvrz := (hh.two vr 0 4 (by decide) (by
        intro i h1 h2
        fin_cases i <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact b1' | exact b2 | exact b3 | exact b4)).2
      have := (hst.adj_xz x2 z hx2 hz).mp hx2z
      have := (hst.adj_vz vr z hvr hz).mp hvrz
      omega
    · exact S.one_fat hh (Or.inr ⟨hx1, hv1⟩) hz' hz hcc hdd hj hv0 hne

end S7

end ZoomN3
