/-
Lemma 4.1 of the paper (order lemma, "S1"), proved in full: `lemma_4_1 : Lemma_4_1`.
Steps 1 and 2 (rotating hexagons from two configurations), Step 3 (the 3-partite tournament is
acyclic), and the linear extension.

Step 3 is organised differently from the text (no "shortest directed cycle"): by strong induction
on the length `n` of a directed walk `p 0 → … → p n` we show
  `c (p 0) ≠ c (p n) → p 0 → p n`   and   `c (p 0) = c (p n) → p 0 ≠ p n`,
using only: no directed 3-cycle (Step 2 / triangle-freeness) and no directed 4-cycle on two
colours (Step 1).
-/
import ZoomN3.TheoremB

set_option linter.deprecated false
set_option synthInstance.maxSize 2000

namespace ZoomN3

open Finset

universe u

theorem hexAdj_iff : ∀ i j : Fin 6, hexAdj i j ↔ (j = i + 1 ∨ i = j + 1) := by decide
theorem hex_nonadj_cases : ∀ i j : Fin 6, ¬ hexAdj i j →
    j = i ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 ∨ i = j + 1 + 1 := by decide
theorem fin3_add3 : ∀ x : Fin 3, x + 1 + 1 + 1 = x := by decide
theorem fin3_sub3 : ∀ x : Fin 3, x - 1 - 1 - 1 = x := by decide
theorem fin3_cyc : ∀ a b t : Fin 3, a ≠ b → a ≠ t → b ≠ t →
    (b = a + 1 ∧ t = b + 1 ∧ a = t + 1) ∨ (a = b + 1 ∧ b = t + 1 ∧ t = a + 1) := by decide
theorem fin3_uniq : ∀ a b s t : Fin 3, a ≠ b → a ≠ s → b ≠ s → a ≠ t → b ≠ t → t = s := by decide
theorem fin3_succ_ne : ∀ a : Fin 3, a + 1 ≠ a := by decide
theorem fin3_no2 : ∀ a b : Fin 3, b = a + 1 → a = b + 1 → False := by decide
theorem fin3_total : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide

section
variable {V : Type u} {H : SimpleGraph V} {c : V → Fin 3}

/-- A closed 6-walk with rotating colours in a properly 3-coloured triangle-free graph is an
induced (rotating) hexagon. -/
theorem rotating_of_cycle (htf : TriFree H) (hc : ∀ x y, H.Adj x y → c x ≠ c y) (h : Fin 6 → V)
    (hcyc : ∀ i, H.Adj (h i) (h (i + 1)))
    (rot : (∀ i : Fin 6, c (h (i + 1)) = c (h i) + 1) ∨
      (∀ i : Fin 6, c (h (i + 1)) = c (h i) - 1)) : IsRotatingHex H c h := by
  refine ⟨fun i j => ⟨fun hadj => ?_, fun hh => ?_⟩, rot⟩
  · by_contra hn
    rcases hex_nonadj_cases i j hn with rfl | rfl | rfl | rfl
    · exact H.loopless.irrefl _ hadj
    · exact htf _ _ _ (hcyc i) (hcyc (i + 1)) hadj
    · have : c (h (i + 1 + 1 + 1)) = c (h i) := by
        rcases rot with r | r
        · rw [r, r, r, fin3_add3]
        · rw [r, r, r, fin3_sub3]
      exact hc _ _ hadj this.symm
    · exact htf _ _ _ (hcyc j) (hcyc (j + 1)) hadj.symm
  · rcases (hexAdj_iff i j).mp hh with rfl | rfl
    · exact hcyc i
    · exact (hcyc j).symm

theorem rotating_of_six (htf : TriFree H) (hc : ∀ x y, H.Adj x y → c x ≠ c y)
    (v0 v1 v2 v3 v4 v5 : V) (e0 : H.Adj v0 v1) (e1 : H.Adj v1 v2) (e2 : H.Adj v2 v3)
    (e3 : H.Adj v3 v4) (e4 : H.Adj v4 v5) (e5 : H.Adj v5 v0)
    (c3 : c v3 = c v0) (c4 : c v4 = c v1) (c5 : c v5 = c v2) : ∃ h, IsRotatingHex H c h := by
  refine ⟨![v0, v1, v2, v3, v4, v5], rotating_of_cycle htf hc _ ?_ ?_⟩
  · intro i
    fin_cases i
    exacts [e0, e1, e2, e3, e4, e5]
  · have h01 := hc _ _ e0
    have h12 := hc _ _ e1
    have h02 : c v0 ≠ c v2 := by rw [← c3]; exact (hc _ _ e2).symm
    rcases fin3_cyc (c v0) (c v1) (c v2) h01 h02 h12 with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
    · left
      intro i
      fin_cases i
      · exact r1
      · exact r2
      · show c v3 = c v2 + 1
        rw [c3]; exact r3
      · show c v4 = c v3 + 1
        rw [c4, c3]; exact r1
      · show c v5 = c v4 + 1
        rw [c5, c4]; exact r2
      · show c v0 = c v5 + 1
        rw [c5]; exact r3
    · right
      intro i
      fin_cases i
      · show c v1 = c v0 - 1
        exact eq_sub_of_add_eq r1.symm
      · show c v2 = c v1 - 1
        exact eq_sub_of_add_eq r2.symm
      · show c v3 = c v2 - 1
        rw [c3]; exact eq_sub_of_add_eq r3.symm
      · show c v4 = c v3 - 1
        rw [c4, c3]; exact eq_sub_of_add_eq r1.symm
      · show c v5 = c v4 - 1
        rw [c5, c4]; exact eq_sub_of_add_eq r2.symm
      · show c v0 = c v5 - 1
        rw [c5]; exact eq_sub_of_add_eq r3.symm

/-- Lemma 4.1, Step 1. -/
theorem step1 (hm : IsCMaximal H c) {x y x' y' : V} (hxy : H.Adj x y) (hxy' : H.Adj x' y')
    (n1 : ¬ H.Adj x y') (n2 : ¬ H.Adj x' y) (cx : c x' = c x) (cy : c y' = c y) :
    ∃ h, IsRotatingHex H c h := by
  have hne := hm.proper _ _ hxy
  obtain ⟨z, hz1, hz2⟩ := hm.common x' y n2 (by rw [cx]; exact hne)
  obtain ⟨z', hz1', hz2'⟩ := hm.common x y' n1 (by rw [cy]; exact hne)
  refine rotating_of_six hm.triFree hm.proper x y z x' y' z' hxy hz2 hz1.symm hxy' hz2' hz1'.symm
    cx cy ?_
  have a1 := hm.proper _ _ hz1
  have a2 := hm.proper _ _ hz2
  have b1 := hm.proper _ _ hz1'
  have b2 := hm.proper _ _ hz2'
  rw [cx] at a1
  rw [cy] at b2
  exact fin3_uniq (c x) (c y) (c z) (c z') hne a1 a2 b1 b2

/-- Lemma 4.1, Step 2. -/
theorem step2 (hm : IsCMaximal H c) {x y z : V} (cxy : c x ≠ c y) (cyz : c y ≠ c z)
    (cxz : c x ≠ c z) (n1 : ¬ H.Adj x y) (n2 : ¬ H.Adj y z) (n3 : ¬ H.Adj x z) :
    ∃ h, IsRotatingHex H c h := by
  obtain ⟨z1, a1, a2⟩ := hm.common x y n1 cxy
  obtain ⟨x1, b1, b2⟩ := hm.common y z n2 cyz
  obtain ⟨y1, d1, d2⟩ := hm.common x z n3 cxz
  refine rotating_of_six hm.triFree hm.proper x z1 y x1 z y1 a1 a2.symm b1 b2.symm d2 d1.symm
    ?_ ?_ ?_
  · exact fin3_uniq (c y) (c z) (c x) (c x1) cyz cxy.symm cxz.symm (hm.proper _ _ b1)
      (hm.proper _ _ b2)
  · exact fin3_uniq (c x) (c y) (c z1) (c z) cxy (hm.proper _ _ a1) (hm.proper _ _ a2) cxz cyz
  · exact fin3_uniq (c x) (c z) (c y) (c y1) cxz cxy cyz.symm (hm.proper _ _ d1)
      (hm.proper _ _ d2)

/-- The 3-partite tournament `D` of Step 3: for `c v = c u + 1`, `u → v` if `u ∼ v` and `v → u`
otherwise. -/
def arc (H : SimpleGraph V) (c : V → Fin 3) (u v : V) : Prop :=
  (c v = c u + 1 ∧ H.Adj u v) ∨ (c u = c v + 1 ∧ ¬ H.Adj u v)

theorem arc_ne_col {u v : V} (h : arc H c u v) : c u ≠ c v := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · intro e; rw [e] at h; exact fin3_succ_ne _ h.symm
  · intro e; rw [e] at h; exact fin3_succ_ne _ h.symm

theorem arc_total {u v : V} (h : c u ≠ c v) : arc H c u v ∨ arc H c v u := by
  rcases fin3_total _ _ h with e | e
  · by_cases ha : H.Adj u v
    · exact Or.inl (Or.inl ⟨e, ha⟩)
    · exact Or.inr (Or.inr ⟨e, fun h' => ha h'.symm⟩)
  · by_cases ha : H.Adj u v
    · exact Or.inr (Or.inl ⟨e, ha.symm⟩)
    · exact Or.inl (Or.inr ⟨e, ha⟩)

theorem arc_up {u v : V} (h : arc H c u v) (e : c v = c u + 1) : H.Adj u v := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (fun h => fin3_no2 _ _ e h)

theorem arc_down {u v : V} (h : arc H c u v) (e : c u = c v + 1) : ¬ H.Adj u v := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (fun h => fin3_no2 _ _ e h)
  · exact h

theorem arc_asymm {u v : V} (h1 : arc H c u v) (h2 : arc H c v u) : False := by
  rcases fin3_total _ _ (arc_ne_col h1) with e | e
  · exact arc_down h2 e (arc_up h1 e).symm
  · exact arc_down h1 e (arc_up h2 e).symm

/-- no directed triangle -/
theorem arc_no3 (hm : IsCMaximal H c) (hno : ¬ ∃ h, IsRotatingHex H c h) {u v w : V}
    (h1 : arc H c u v) (h2 : arc H c v w) (h3 : arc H c w u) : False := by
  rcases fin3_cyc (c u) (c v) (c w) (arc_ne_col h1) (arc_ne_col h3).symm (arc_ne_col h2) with
    ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
  · exact hm.triFree u v w (arc_up h1 r1) (arc_up h2 r2) (arc_up h3 r3).symm
  · exact hno (step2 hm (arc_ne_col h1) (arc_ne_col h2) (arc_ne_col h3).symm (arc_down h1 r1)
      (arc_down h2 r2) (fun h' => arc_down h3 r3 h'.symm))

theorem arc_trans3 (hm : IsCMaximal H c) (hno : ¬ ∃ h, IsRotatingHex H c h) {u v w : V}
    (h1 : arc H c u v) (h2 : arc H c v w) (hne : c u ≠ c w) : arc H c u w :=
  (arc_total hne).resolve_right (fun h3 => arc_no3 hm hno h1 h2 h3)

/-- no directed 4-cycle on two alternating colours -/
theorem arc_quad (hm : IsCMaximal H c) (hno : ¬ ∃ h, IsRotatingHex H c h) {v1 v2 v3 v4 : V}
    (h1 : arc H c v1 v2) (h2 : arc H c v2 v3) (h3 : arc H c v3 v4) (e13 : c v1 = c v3)
    (e24 : c v2 = c v4) : arc H c v1 v4 := by
  have hne : c v1 ≠ c v4 := by rw [← e24]; exact arc_ne_col h1
  refine (arc_total hne).resolve_right (fun h4 => ?_)
  rcases fin3_total _ _ (arc_ne_col h1) with e | e
  · -- c v2 = c v1 + 1
    have a12 := arc_up h1 e
    have n23 := arc_down h2 (by rw [← e13]; exact e)
    have a34 := arc_up h3 (by rw [← e24, ← e13]; exact e)
    have n41 := arc_down h4 (by rw [← e24]; exact e)
    exact hno (step1 hm a12 a34 (fun h' => n41 h'.symm) (fun h' => n23 h'.symm) e13.symm e24.symm)
  · -- c v1 = c v2 + 1
    have n12 := arc_down h1 e
    have a23 := arc_up h2 (by rw [← e13]; exact e)
    have n34 := arc_down h3 (by rw [← e24, ← e13]; exact e)
    have a41 := arc_up h4 (by rw [← e24]; exact e)
    exact hno (step1 hm a23 a41 (fun h' => n12 h'.symm) (fun h' => n34 h'.symm) e24.symm e13)

/-- Step 3 (acyclicity), in the strengthened form suitable for induction on the length. -/
theorem arc_walk (hm : IsCMaximal H c) (hno : ¬ ∃ h, IsRotatingHex H c h) :
    ∀ n, 1 ≤ n → ∀ p : ℕ → V, (∀ i, i < n → arc H c (p i) (p (i + 1))) →
      (c (p 0) ≠ c (p n) → arc H c (p 0) (p n)) ∧ (c (p 0) = c (p n) → p 0 ≠ p n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn p hp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h01 : arc H c (p 0) (p 1) := hp 0 (by omega)
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact ⟨fun _ => h01, fun e => absurd e (arc_ne_col h01)⟩
    have hl : arc H c (p m) (p (m + 1)) := hp m (by omega)
    have A : (c (p 0) ≠ c (p m) → arc H c (p 0) (p m)) ∧ (c (p 0) = c (p m) → p 0 ≠ p m) :=
      ih m (by omega) (by omega) p (fun i hi => hp i (by omega))
    by_cases h0 : c (p 0) = c (p m)
    · have hne : c (p 0) ≠ c (p (m + 1)) := by rw [h0]; exact arc_ne_col hl
      refine ⟨fun _ => ?_, fun e => absurd e hne⟩
      have B : (c (p 1) ≠ c (p (m + 1)) → arc H c (p 1) (p (m + 1))) ∧
          (c (p 1) = c (p (m + 1)) → p 1 ≠ p (m + 1)) :=
        ih m (by omega) (by omega) (fun i => p (i + 1)) (fun i hi => hp (i + 1) (by omega))
      by_cases h1 : c (p 1) = c (p (m + 1))
      · have hm2 : 2 ≤ m := by
          by_contra hlt
          have : m = 1 := by omega
          subst this
          exact arc_ne_col h01 h0
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have C : (c (p 1) ≠ c (p (k + 1)) → arc H c (p 1) (p (k + 1))) ∧
            (c (p 1) = c (p (k + 1)) → p 1 ≠ p (k + 1)) :=
          ih k (by omega) (by omega) (fun i => p (i + 1)) (fun i hi => hp (i + 1) (by omega))
        have a1m : arc H c (p 1) (p (k + 1)) :=
          C.1 (by rw [← h0]; exact (arc_ne_col h01).symm)
        exact arc_quad hm hno h01 a1m hl h0 h1
      · exact arc_trans3 hm hno h01 (B.1 h1) hne
    · have a0m := A.1 h0
      refine ⟨fun hne => arc_trans3 hm hno a0m hl hne, fun _ hpe => ?_⟩
      rw [← hpe] at hl
      exact arc_asymm a0m hl

theorem walk_of_transGen {u v : V} (h : Relation.TransGen (arc H c) u v) :
    ∃ n, 1 ≤ n ∧ ∃ p : ℕ → V, p 0 = u ∧ p n = v ∧ ∀ i, i < n → arc H c (p i) (p (i + 1)) := by
  induction h with
  | @single b h =>
    refine ⟨1, le_rfl, fun i => if i = 0 then u else b, by simp, by simp, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this
    simpa using h
  | @tail b d _ hbd ih =>
    obtain ⟨n, hn, p, p0, pn, hp⟩ := ih
    refine ⟨n + 1, by omega, fun i => if i ≤ n then p i else d, by simp [p0], by simp, fun i hi => ?_⟩
    by_cases hin : i < n
    · have h1 : i ≤ n := by omega
      have h2 : i + 1 ≤ n := by omega
      simp only [h1, h2, if_true]
      exact hp i hin
    · have : i = n := by omega
      subst this
      simp only [le_refl, if_true, Nat.add_one_le_iff, lt_irrefl, if_false]
      rw [pn]
      exact hbd

theorem arc_acyclic (hm : IsCMaximal H c) (hno : ¬ ∃ h, IsRotatingHex H c h) (u : V) :
    ¬ Relation.TransGen (arc H c) u u := by
  intro h
  obtain ⟨n, hn, p, p0, pn, hp⟩ := walk_of_transGen h
  exact (arc_walk hm hno n hn p hp).2 (by rw [p0, pn]) (by rw [p0, pn])

end

/-- **Lemma 4.1 (order lemma, "S1").** -/
theorem lemma_4_1 : Lemma_4_1 := by
  intro V _ H c hm hno
  classical
  let f0 : V → ℕ := fun u => (univ.filter fun w => Relation.TransGen (arc H c) w u).card
  have hmono : ∀ u v, arc H c u v → f0 u < f0 v := by
    intro u v huv
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact Relation.TransGen.tail hw huv
    · have hu : u ∈ univ.filter fun w => Relation.TransGen (arc H c) w v := by
        simp only [mem_filter, mem_univ, true_and]
        exact Relation.TransGen.single huv
      have := hsub hu
      simp only [mem_filter, mem_univ, true_and] at this
      exact arc_acyclic hm hno u this
  let N := Fintype.card V + 1
  let e := Fintype.equivFin V
  let f : V → ℕ := fun u => f0 u * N + (e u).val
  have he : ∀ u, (e u).val < N := fun u => by have := (e u).2; omega
  have hlt : ∀ u v, f0 u < f0 v → f u < f v := by
    intro u v h
    have h1 : (f0 u + 1) * N ≤ f0 v * N := Nat.mul_le_mul_right N h
    have h2 := he u
    show f0 u * N + (e u).val < f0 v * N + (e v).val
    rw [Nat.add_mul, one_mul] at h1
    omega
  refine ⟨f, fun u v huv => ?_, fun u v hcol => ⟨fun hadj => ?_, fun hf => ?_⟩⟩
  · have h1 : (f u) % N = (f v) % N := by rw [huv]
    have h2 : f u % N = (e u).val := Nat.mul_add_mod_of_lt (he u)
    have h3 : f v % N = (e v).val := Nat.mul_add_mod_of_lt (he v)
    rw [h2, h3] at h1
    exact e.injective (Fin.ext h1)
  · exact hlt u v (hmono u v (Or.inl ⟨hcol, hadj⟩))
  · by_contra hna
    have : arc H c v u := Or.inr ⟨hcol, fun h' => hna h'.symm⟩
    have := hlt v u (hmono v u this)
    omega

end ZoomN3
