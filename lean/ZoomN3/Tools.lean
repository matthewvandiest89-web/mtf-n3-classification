/-
The label tools of paper Appendix A.4 ([LPR, Lemmas 4.2, 4.3, 4.4]), stated for arbitrary (not
necessarily injective) families of vertices: Lemma C (cube, paper Lemma A.3) and Lemma N (paper
Lemma A.4).  (Lemma B, paper Lemma A.5, is in `Grotzsch.lean`.)
-/
import ZoomN3.LemmaG

namespace ZoomN3

variable {V : Type} {H : SimpleGraph V}

theorem PropD.mono {k m : ℕ} (hD : PropD H k) (h : m ≤ k) : PropD H m :=
  fun m' h1 h2 => hD m' h1 (le_trans h2 h)

/-- `D_m` applied to a list of labels with known edges `E`. -/
theorem dm_list {k : ℕ} (m : ℕ) (hD : PropD H k) (hm : 1 ≤ m) (hmk : m ≤ k) (htf : TriFree H)
    (L : List V) (d : V) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, H.Adj (L.getD e.1 d) (L.getD e.2 d)) (Ts : List (List ℕ))
    (hc : labelCert (Kof E) (3 * m) m Ts = true) :
    ∃ v, ∃ T ∈ Ts, ∀ t ∈ T, H.Adj v (L.getD t d) :=
  dm_labels (hD.mono hmk) hm htf (fun p => L.getD p d) (Kof E)
    (fun _ _ h => Kof_sound (x := fun p => L.getD p d) hE h) Ts hc

/-- `D_m` refuted by a list of labels whose known-edge graph has no independent `(m+1)`-set. -/
theorem dm_none {k : ℕ} (m : ℕ) (hD : PropD H k) (hm : 1 ≤ m) (hmk : m ≤ k) (htf : TriFree H)
    (L : List V) (d : V) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, H.Adj (L.getD e.1 d) (L.getD e.2 d))
    (hc : labelCert (Kof E) (3 * m) m [] = true) : False := by
  obtain ⟨_, T, hT, _⟩ := dm_list m hD hm hmk htf L d E hE [] hc
  simp at hT

/-- unfold a label list in a goal / hypothesis -/
macro "lbl_simp" : tactic => `(tactic| simp only [List.mem_cons, List.mem_nil_iff, or_false,
  forall_eq_or_imp, forall_eq, List.getD_cons_succ, List.getD_cons_zero] )
macro "lbl_simp" " at " h:ident : tactic => `(tactic| simp only [List.mem_cons, List.mem_nil_iff,
  or_false, forall_eq_or_imp, forall_eq, List.getD_cons_succ, List.getD_cons_zero] at $h:ident)

/-- close a conjunction of adjacencies from hypotheses, their symmetric forms and a family `h` -/
macro "lbl_close" : tactic => `(tactic| ((repeat' apply And.intro) <;>
  first
  | assumption
  | (apply SimpleGraph.Adj.symm; assumption)))
macro "lbl_close" h:term : tactic => `(tactic| ((repeat' apply And.intro) <;>
  first
  | assumption
  | (apply SimpleGraph.Adj.symm; assumption)
  | (apply $h <;> decide)
  | (apply SimpleGraph.Adj.symm; apply $h <;> decide)))

/-- try the hypotheses, their symmetric forms and the families `hs` (side goals by `decide`) -/
syntax "lbl_one" "[" term,* "]" : tactic
macro_rules
  | `(tactic| lbl_one [ ]) => `(tactic| first
      | assumption
      | (apply SimpleGraph.Adj.symm; assumption))
  | `(tactic| lbl_one [$h:term]) => `(tactic| first
      | (apply $h <;> decide)
      | (apply SimpleGraph.Adj.symm; apply $h <;> decide)
      | lbl_one [ ])
  | `(tactic| lbl_one [$h:term, $hs:term,*]) => `(tactic| first
      | (apply $h <;> decide)
      | (apply SimpleGraph.Adj.symm; apply $h <;> decide)
      | lbl_one [$hs,*])
macro "lbl_close" "[" hs:term,* "]" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> lbl_one [$hs,*]))

theorem ne_of_adj_adj {a b c : V} (htf : TriFree H) (h1 : H.Adj a c) (h2 : H.Adj b c)
    (h3 : H.Adj a b) : a ≠ b := fun e => by subst e; exact H.loopless.irrefl _ h3

/-! ### Lemma C (cube) -/

section Cube
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hD

/-- the last step: a 4-cycle `c_0 s c_2 t` of attachment vertices -/
theorem cube_core2 {a b : ℕ → V} {c0 c2 s t : V}
    (hab : ∀ i j, i < 4 → j < 4 → i ≠ j → H.Adj (a i) (b j))
    (h0a : H.Adj c0 (a 0)) (h0b : H.Adj c0 (b 0)) (h2a : H.Adj c2 (a 2)) (h2b : H.Adj c2 (b 2))
    (hsa : H.Adj s (a 1)) (hsb : H.Adj s (b 1)) (hs0 : H.Adj s c0) (hs2 : H.Adj s c2)
    (hta : H.Adj t (a 3)) (htb : H.Adj t (b 3)) (ht0 : H.Adj t c0) (ht2 : H.Adj t c2) : False := by
  refine dm_none 4 hD (by norm_num) le_rfl htf
    [a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3, c0, s, c2, t] c0
    [(0, 5), (0, 6), (0, 7), (1, 4), (1, 6), (1, 7), (2, 4), (2, 5), (2, 7), (3, 4), (3, 5), (3, 6),
     (8, 0), (8, 4), (9, 1), (9, 5), (10, 2), (10, 6), (11, 3), (11, 7),
     (8, 9), (9, 10), (10, 11), (11, 8)] ?_ (by decide +kernel)
  lbl_simp
  lbl_close hab
theorem cube_core1 {a b c : ℕ → V} {t : V}
    (hab : ∀ i j, i < 4 → j < 4 → i ≠ j → H.Adj (a i) (b j))
    (hca : ∀ i, i < 3 → H.Adj (c i) (a i)) (hcb : ∀ i, i < 3 → H.Adj (c i) (b i))
    (hta : H.Adj t (a 3)) (htb : H.Adj t (b 3)) (ht0 : H.Adj t (c 0)) (ht1 : H.Adj t (c 1))
    (ht2 : H.Adj t (c 2)) : False := by
  have h0a := hca 0 (by norm_num); have h0b := hcb 0 (by norm_num)
  have h1a := hca 1 (by norm_num); have h1b := hcb 1 (by norm_num)
  have h2a := hca 2 (by norm_num); have h2b := hcb 2 (by norm_num)
  obtain ⟨s, T, hT, hs⟩ := dm_list 3 hD (by norm_num) (by norm_num) htf
    [a 0, a 1, a 2, b 0, b 1, b 2, c 0, c 1, c 2] t
    [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (6, 0), (6, 3), (7, 1), (7, 4), (8, 2), (8, 5)]
    (by lbl_simp; lbl_close hab) [[1, 4, 6, 8], [0, 3, 7, 8], [2, 5, 6, 7]] (by decide +kernel)
  lbl_simp at hT
  rcases hT with rfl | rfl | rfl <;> lbl_simp at hs
  · exact cube_core2 htf hD hab h0a h0b h2a h2b hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hta htb ht0 ht2
  · -- swap `0 ↔ 1`
    let σ : ℕ → ℕ := fun i => if i = 0 then 1 else if i = 1 then 0 else i
    have hσ : ∀ i, i < 4 → ∀ j, j < 4 → i ≠ j → σ i < 4 ∧ σ j < 4 ∧ σ i ≠ σ j := by decide
    exact cube_core2 htf hD (a := a ∘ σ) (b := b ∘ σ)
      (fun i j hi hj hij => hab _ _ (hσ i hi j hj hij).1 (hσ i hi j hj hij).2.1
        (hσ i hi j hj hij).2.2) h1a h1b h2a h2b hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hta htb ht1 ht2
  · -- swap `1 ↔ 2`
    let σ : ℕ → ℕ := fun i => if i = 1 then 2 else if i = 2 then 1 else i
    have hσ : ∀ i, i < 4 → ∀ j, j < 4 → i ≠ j → σ i < 4 ∧ σ j < 4 ∧ σ i ≠ σ j := by decide
    exact cube_core2 htf hD (a := a ∘ σ) (b := b ∘ σ)
      (fun i j hi hj hij => hab _ _ (hσ i hi j hj hij).1 (hσ i hi j hj hij).2.1
        (hσ i hi j hj hij).2.2) h0a h0b h1a h1b hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hta htb ht0 ht1

include hcn in
/-- **Lemma C** (cube; [LPR, Lemma 4.2]): no `a_i, b_i` (`i < 4`) with `a_i ∼ b_j ⇔ i ≠ j`. -/
theorem cube_free {a b : ℕ → V}
    (hab : ∀ i j, i < 4 → j < 4 → i ≠ j → H.Adj (a i) (b j))
    (hn : ∀ i, i < 4 → ¬ H.Adj (a i) (b i)) : False := by
  have hne : ∀ i, i < 4 → a i ≠ b i := by
    intro i hi e
    obtain ⟨j, hj, hji⟩ : ∃ j, j < 4 ∧ j ≠ i := ⟨if i = 0 then 1 else 0, by split_ifs <;> omega,
      by split_ifs <;> omega⟩
    obtain ⟨k, hk, hki, hkj⟩ : ∃ k, k < 4 ∧ k ≠ i ∧ k ≠ j :=
      ⟨if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2, by split_ifs <;> omega,
        by split_ifs <;> omega, by split_ifs <;> omega⟩
    -- `a_i = b_i`: `a_i ∼ a_j`?  use `b_k`: `a_i ∼ b_k`, `a_j ∼ b_k`, `a_j ∼ b_i = a_i`
    exact htf _ _ _ (hab i k hi hk hki.symm) (hab j k hj hk hkj.symm).symm
      (e ▸ (hab j i hj hi hji).symm)
  choose c hc using fun i (hi : i < 4) => hcn _ _ (hne i hi) (hn i hi)
  let c' : ℕ → V := fun i => if h : i < 4 then c i h else c 0 (by norm_num)
  have hca : ∀ i, i < 4 → H.Adj (c' i) (a i) := fun i hi => by
    simp only [c', dif_pos hi]; exact (hc i hi).1.symm
  have hcb : ∀ i, i < 4 → H.Adj (c' i) (b i) := fun i hi => by
    simp only [c', dif_pos hi]; exact (hc i hi).2.symm
  obtain ⟨t, T, hT, ht⟩ := dm_list 4 hD (by norm_num) le_rfl htf
    [a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3, c' 0, c' 1, c' 2, c' 3] (a 0)
    [(0, 5), (0, 6), (0, 7), (1, 4), (1, 6), (1, 7), (2, 4), (2, 5), (2, 7), (3, 4), (3, 5), (3, 6),
     (8, 0), (8, 4), (9, 1), (9, 5), (10, 2), (10, 6), (11, 3), (11, 7)]
    (by
      have := hca 0 (by norm_num); have := hca 1 (by norm_num); have := hca 2 (by norm_num)
      have := hca 3 (by norm_num); have := hcb 0 (by norm_num); have := hcb 1 (by norm_num)
      have := hcb 2 (by norm_num); have := hcb 3 (by norm_num)
      lbl_simp; lbl_close hab)
    [[0, 4, 9, 10, 11], [1, 5, 8, 10, 11], [2, 6, 8, 9, 11], [3, 7, 8, 9, 10]] (by decide +kernel)
  lbl_simp at hT
  -- in each case: permute so that the pair is `3`
  have key : ∀ σ : ℕ → ℕ, (∀ i, i < 4 → ∀ j, j < 4 → i ≠ j → σ i < 4 ∧ σ j < 4 ∧ σ i ≠ σ j) →
      σ 0 < 4 → σ 1 < 4 → σ 2 < 4 → σ 3 < 4 →
      H.Adj t (a (σ 3)) → H.Adj t (b (σ 3)) → H.Adj t (c' (σ 0)) → H.Adj t (c' (σ 1)) →
      H.Adj t (c' (σ 2)) → False := by
    intro σ hσ h0 h1 h2 h3 e1 e2 e3 e4 e5
    exact cube_core1 htf hD (a := a ∘ σ) (b := b ∘ σ) (c := c' ∘ σ)
      (fun i j hi hj hij => hab _ _ (hσ i hi j hj hij).1 (hσ i hi j hj hij).2.1
        (hσ i hi j hj hij).2.2)
      (fun i hi => hca _ (by interval_cases i <;> assumption))
      (fun i hi => hcb _ (by interval_cases i <;> assumption)) e1 e2 e3 e4 e5
  rcases hT with rfl | rfl | rfl | rfl <;> lbl_simp at ht
  · exact key (fun i => if i = 0 then 3 else if i = 3 then 0 else i) (by decide) (by decide)
      (by decide) (by decide) (by decide) ht.1 ht.2.1 ht.2.2.2.2 ht.2.2.1 ht.2.2.2.1
  · exact key (fun i => if i = 1 then 3 else if i = 3 then 1 else i) (by decide) (by decide)
      (by decide) (by decide) (by decide) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.2 ht.2.2.2.1
  · exact key (fun i => if i = 2 then 3 else if i = 3 then 2 else i) (by decide) (by decide)
      (by decide) (by decide) (by decide) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
  · exact key id (by decide) (by decide) (by decide) (by decide) (by decide) ht.1 ht.2.1
      ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2

include hcn in
/-- **Lemma C** in the form used: if `a_s ∼ b_t` for all `s ≠ t` and three of the pairs `a_s b_s`
(`s = 1, 2, 3`) are non-edges, then `a_0 ∼ b_0`. -/
theorem cube {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (e01 : H.Adj a0 b1) (e02 : H.Adj a0 b2) (e03 : H.Adj a0 b3)
    (e10 : H.Adj a1 b0) (e12 : H.Adj a1 b2) (e13 : H.Adj a1 b3)
    (e20 : H.Adj a2 b0) (e21 : H.Adj a2 b1) (e23 : H.Adj a2 b3)
    (e30 : H.Adj a3 b0) (e31 : H.Adj a3 b1) (e32 : H.Adj a3 b2)
    (n1 : ¬ H.Adj a1 b1) (n2 : ¬ H.Adj a2 b2) (n3 : ¬ H.Adj a3 b3) : H.Adj a0 b0 := by
  by_contra n0
  refine cube_free htf hcn hD (a := fun i => [a0, a1, a2, a3].getD i a0)
    (b := fun i => [b0, b1, b2, b3].getD i b0) ?_ ?_
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | assumption
  · intro i hi
    interval_cases i <;> assumption

end Cube

/-! ### Lemma N -/

/-- the configuration of Lemma N: `A_s ∼ B_t` (`s ≠ t`), `C_s ∼ A_s, B_s` (indices `< 3`) -/
def NConf (H : SimpleGraph V) (A B C : ℕ → V) : Prop :=
  (∀ s, s < 3 → ∀ t, t < 3 → s ≠ t → H.Adj (A s) (B t)) ∧ (∀ s, s < 3 → H.Adj (C s) (A s)) ∧
    (∀ s, s < 3 → H.Adj (C s) (B s))

theorem NConf.perm {A B C : ℕ → V} (h : NConf H A B C) (σ : ℕ → ℕ)
    (hσ : ∀ s, s < 3 → σ s < 3) (hinj : ∀ s, s < 3 → ∀ t, t < 3 → s ≠ t → σ s ≠ σ t) :
    NConf H (A ∘ σ) (B ∘ σ) (C ∘ σ) :=
  ⟨fun s hs t ht hst => h.1 _ (hσ s hs) _ (hσ t ht) (hinj s hs t ht hst),
    fun s hs => h.2.1 _ (hσ s hs), fun s hs => h.2.2 _ (hσ s hs)⟩

theorem NConf.swap {A B C : ℕ → V} (h : NConf H A B C) : NConf H B A C :=
  ⟨fun s hs t ht hst => (h.1 t ht s hs hst.symm).symm, h.2.2, h.2.1⟩

/-- `X_i`: common neighbours of `A_i, B_i, C_{i-1}, C_{i+1}` -/
def NX (H : SimpleGraph V) (A B C : ℕ → V) (i j k : ℕ) : Prop :=
  ∃ q, H.Adj q (A i) ∧ H.Adj q (B i) ∧ H.Adj q (C j) ∧ H.Adj q (C k)

section LemmaN
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hD

theorem lemmaN_core2 {A B C : ℕ → V} (hN : NConf H A B C) {x0 y z : V}
    (hx : H.Adj x0 (A 0) ∧ H.Adj x0 (B 0) ∧ H.Adj x0 (C 1) ∧ H.Adj x0 (C 2))
    (hy0 : H.Adj y (C 0)) (hy2 : H.Adj y (C 2))
    (hz : H.Adj z (A 0) ∧ H.Adj z (A 1) ∧ H.Adj z (A 2) ∧ H.Adj z y) : NX H A B C 1 0 2 := by
  obtain ⟨hAB, hCA, hCB⟩ := hN
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
  have := hCA 0 (by norm_num); have := hCA 1 (by norm_num); have := hCA 2 (by norm_num)
  have := hCB 0 (by norm_num); have := hCB 1 (by norm_num); have := hCB 2 (by norm_num)
  have := hAB 0 (by norm_num) 1 (by norm_num) (by norm_num)
  have := hAB 0 (by norm_num) 2 (by norm_num) (by norm_num)
  have := hAB 1 (by norm_num) 0 (by norm_num) (by norm_num)
  have := hAB 1 (by norm_num) 2 (by norm_num) (by norm_num)
  have := hAB 2 (by norm_num) 0 (by norm_num) (by norm_num)
  have := hAB 2 (by norm_num) 1 (by norm_num) (by norm_num)
  -- labels b2 a1 b0 a2 c2 y c0 c1 b1
  obtain ⟨q, T, hT, hq⟩ := dm_list 3 hD (by norm_num) (by norm_num) htf
    [B 2, A 1, B 0, A 2, C 2, y, C 0, C 1, B 1] y
    [(1, 0), (1, 2), (3, 2), (3, 8), (4, 3), (4, 0), (6, 2), (7, 1), (7, 8), (5, 6), (5, 4)]
    (by lbl_simp; lbl_close)
    [[1, 8, 6, 4], [3, 0, 7, 6], [3, 0, 7, 5], [2, 0, 5, 7], [2, 0, 5, 8]] (by decide +kernel)
  lbl_simp at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl <;> lbl_simp at hq
  · exact ⟨q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  · obtain ⟨q1, q2, q3, -⟩ := hq
    exfalso
    refine dm_none 4 hD (by norm_num) le_rfl htf
      [y, C 0, q, C 1, B 2, z, B 0, C 2, A 0, A 1, A 2, x0] y
      [(8, 4), (9, 6), (9, 4), (10, 6), (1, 8), (1, 6), (3, 9), (7, 10), (7, 4), (0, 1), (0, 7),
       (5, 8), (5, 9), (5, 10), (5, 0), (11, 8), (11, 6), (11, 3), (11, 7), (2, 10), (2, 4), (2, 3)]
      (by lbl_simp; lbl_close) (by decide +kernel)
  · obtain ⟨q1, q2, q3, -⟩ := hq
    exfalso
    refine dm_none 4 hD (by norm_num) le_rfl htf
      [y, C 0, q, C 1, B 2, z, B 0, C 2, A 0, A 1, A 2, x0] y
      [(8, 4), (9, 6), (9, 4), (10, 6), (1, 8), (1, 6), (3, 9), (7, 10), (7, 4), (0, 1), (0, 7),
       (5, 8), (5, 9), (5, 10), (5, 0), (11, 8), (11, 6), (11, 3), (11, 7), (2, 10), (2, 4), (2, 3)]
      (by lbl_simp; lbl_close) (by decide +kernel)
  all_goals
    obtain ⟨q1, q2, q3, -⟩ := hq
    exfalso
    -- labels a0 a1 a2 b0 b1 b2 c1 c2 y z x0 q
    refine dm_none 4 hD (by norm_num) le_rfl htf
      [A 0, A 1, A 2, B 0, B 1, B 2, C 1, C 2, y, z, x0, q] y
      [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (6, 1), (6, 4), (7, 2), (7, 5), (8, 7),
       (9, 0), (9, 1), (9, 2), (9, 8), (10, 0), (10, 3), (10, 6), (10, 7), (11, 3), (11, 5), (11, 8)]
      (by lbl_simp; lbl_close) (by decide +kernel)

include hcn in
theorem lemmaN_core {A B C : ℕ → V} (hN : NConf H A B C)
    (hx : NX H A B C 0 1 2) (hn : ¬ H.Adj (C 0) (C 2)) : NX H A B C 1 0 2 := by
  obtain ⟨x0, hx⟩ := hx
  have hx' : H.Adj x0 (A 0) ∧ H.Adj x0 (B 0) ∧ H.Adj x0 (C 1) ∧ H.Adj x0 (C 2) := hx
  obtain ⟨hAB, hCA, hCB⟩ := hN
  have := hCA 0 (by norm_num); have := hCA 1 (by norm_num); have := hCA 2 (by norm_num)
  have := hCB 0 (by norm_num); have := hCB 1 (by norm_num); have := hCB 2 (by norm_num)
  have := hAB 0 (by norm_num) 1 (by norm_num) (by norm_num)
  have := hAB 0 (by norm_num) 2 (by norm_num) (by norm_num)
  have := hAB 1 (by norm_num) 0 (by norm_num) (by norm_num)
  have := hAB 1 (by norm_num) 2 (by norm_num) (by norm_num)
  have := hAB 2 (by norm_num) 0 (by norm_num) (by norm_num)
  have := hAB 2 (by norm_num) 1 (by norm_num) (by norm_num)
  have hne : C 0 ≠ C 2 := fun e => htf _ _ _ (hCA 0 (by norm_num))
    (hAB 0 (by norm_num) 2 (by norm_num) (by norm_num)) (e ▸ hCB 2 (by norm_num))
  obtain ⟨y, hy0, hy2⟩ := hcn _ _ hne hn
  -- labels a0 a1 a2 b0 b1 b2 c0 c2 y
  obtain ⟨z, T, hT, hz⟩ := dm_list 3 hD (by norm_num) (by norm_num) htf
    [A 0, A 1, A 2, B 0, B 1, B 2, C 0, C 2, y] y
    [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (6, 0), (6, 3), (7, 2), (7, 5), (8, 6), (8, 7)]
    (by lbl_simp; lbl_close) [[1, 4, 6, 7], [0, 1, 2, 8], [3, 4, 5, 8]] (by decide +kernel)
  lbl_simp at hT
  rcases hT with rfl | rfl | rfl <;> lbl_simp at hz
  · exact ⟨z, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
  · exact lemmaN_core2 htf hD ⟨hAB, hCA, hCB⟩ hx' hy0.symm hy2.symm
      ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
  · obtain ⟨q, h1, h2, h3, h4⟩ := lemmaN_core2 htf hD (NConf.swap ⟨hAB, hCA, hCB⟩)
      ⟨hx'.2.1, hx'.1, hx'.2.2⟩ hy0.symm hy2.symm ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
    exact ⟨q, h2, h1, h3, h4⟩

include hcn in
/-- **Lemma N** ([LPR, Lemma 4.3]): `C_1 ∼ C_2`, or `A_0, B_0, C_1, C_2` have a common
neighbour. -/
theorem lemmaN_fun {A B C : ℕ → V} (hN : NConf H A B C) :
    H.Adj (C 1) (C 2) ∨ NX H A B C 0 1 2 := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hn12, hX0⟩ := hcon
  obtain ⟨hAB, hCA, hCB⟩ := hN
  have := hCA 0 (by norm_num); have := hCA 1 (by norm_num); have := hCA 2 (by norm_num)
  have := hCB 0 (by norm_num); have := hCB 1 (by norm_num); have := hCB 2 (by norm_num)
  have := hAB 0 (by norm_num) 1 (by norm_num) (by norm_num)
  have := hAB 0 (by norm_num) 2 (by norm_num) (by norm_num)
  have := hAB 1 (by norm_num) 0 (by norm_num) (by norm_num)
  have := hAB 1 (by norm_num) 2 (by norm_num) (by norm_num)
  have := hAB 2 (by norm_num) 0 (by norm_num) (by norm_num)
  have := hAB 2 (by norm_num) 1 (by norm_num) (by norm_num)
  obtain ⟨t, T, hT, ht⟩ := dm_list 3 hD (by norm_num) (by norm_num) htf
    [A 0, A 1, A 2, B 0, B 1, B 2, C 0, C 1, C 2] (A 0)
    [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (6, 0), (6, 3), (7, 1), (7, 4), (8, 2), (8, 5)]
    (by lbl_simp; lbl_close) [[0, 3, 7, 8], [1, 4, 8, 6], [2, 5, 6, 7]] (by decide +kernel)
  lbl_simp at hT
  rcases hT with rfl | rfl | rfl <;> lbl_simp at ht
  · exact hX0 ⟨t, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩
  · -- `X_1 ≠ ∅`: rotate by 1, then swap
    let ρ : ℕ → ℕ := fun s => if s = 0 then 1 else if s = 1 then 2 else 0
    have hN' := NConf.perm ⟨hAB, hCA, hCB⟩ ρ (by decide) (by decide)
    -- in the rotated configuration `X'_0 = X_1`; claim `i = 2` of it is our claim
    let τ : ℕ → ℕ := fun s => if s = 1 then 2 else if s = 2 then 1 else s
    have hN'' := NConf.perm hN' τ (by decide) (by decide)
    obtain ⟨q, h1, h2, h3, h4⟩ := lemmaN_core htf hcn hD hN''
      ⟨t, ht.1, ht.2.1, ht.2.2.2, ht.2.2.1⟩ hn12
    exact hX0 ⟨q, h1, h2, h3, h4⟩
  · let ρ : ℕ → ℕ := fun s => if s = 0 then 2 else if s = 1 then 0 else 1
    have hN' := NConf.perm ⟨hAB, hCA, hCB⟩ ρ (by decide) (by decide)
    obtain ⟨q, h1, h2, h3, h4⟩ := lemmaN_core htf hcn hD hN'
      ⟨t, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩ (fun h => hn12 h.symm)
    exact hX0 ⟨q, h1, h2, h4, h3⟩

include hcn in
/-- **Lemma N** for explicit vertices `(A_0, A_1, A_2 | B_0, B_1, B_2 | C_0, C_1, C_2)`. -/
theorem lemmaN {A0 A1 A2 B0 B1 B2 C0 C1 C2 : V}
    (e01 : H.Adj A0 B1) (e02 : H.Adj A0 B2) (e10 : H.Adj A1 B0) (e12 : H.Adj A1 B2)
    (e20 : H.Adj A2 B0) (e21 : H.Adj A2 B1)
    (c0a : H.Adj C0 A0) (c0b : H.Adj C0 B0) (c1a : H.Adj C1 A1) (c1b : H.Adj C1 B1)
    (c2a : H.Adj C2 A2) (c2b : H.Adj C2 B2) :
    H.Adj C1 C2 ∨ ∃ q, H.Adj q A0 ∧ H.Adj q B0 ∧ H.Adj q C1 ∧ H.Adj q C2 := by
  have := lemmaN_fun htf hcn hD (A := fun s => [A0, A1, A2].getD s A0)
    (B := fun s => [B0, B1, B2].getD s B0) (C := fun s => [C0, C1, C2].getD s C0) ⟨?_, ?_, ?_⟩
  · simpa [NX] using this
  · intro s hs t ht hst
    interval_cases s <;> interval_cases t <;> first | exact absurd rfl hst | assumption
  · intro s hs; interval_cases s <;> assumption
  · intro s hs; interval_cases s <;> assumption

end LemmaN

/-! ### Lemma I (insertion), for every `k ≥ 1`

Lemma I (paper Lemma A.28): the new index `t` of `Γ_{k+1}` is first rotated by `j`
(`σ = −j`), then mapped by `dec` (the inverse of `θ`), then rotated by `s`.  The three new indices
are those `t` with `rt j t ∈ {1, k+1, 2k+2}`. -/

namespace V1

/-- old index of the new index `t` -/
def insOld (k s j t : ℕ) : ℕ := rt (3 * k - 1) s (dec k (rt (3 * (k + 1) - 1) j t))

theorem insOld_lt {k s j t : ℕ} (hk : 1 ≤ k) (hs : s < 3 * k - 1) (hj : j < 3 * (k + 1) - 1)
    (ht : t < 3 * (k + 1) - 1) (ho : Old k (rt (3 * (k + 1) - 1) j t)) :
    insOld k s j t < 3 * k - 1 :=
  rt_lt hs (dec_lt hk (rt_lt hj ht) ho)

/-- **Lemma I**: edges of `Γ_{k+1}` between old indices come from edges of `Γ_k`. -/
theorem lemmaI_adj {k s j t t' : ℕ} (hk : 1 ≤ k) (hs : s < 3 * k - 1) (hj : j < 3 * (k + 1) - 1)
    (ht : t < 3 * (k + 1) - 1) (ht' : t' < 3 * (k + 1) - 1)
    (ho : Old k (rt (3 * (k + 1) - 1) j t)) (ho' : Old k (rt (3 * (k + 1) - 1) j t'))
    (h : AN (k + 1) t t') : AN k (insOld k s j t) (insOld k s j t') := by
  rw [← AN_rt (k := k + 1) hj ht ht'] at h
  have := dec_AN hk (rt_lt hj ht) (rt_lt hj ht') ho ho' h
  unfold insOld
  rw [AN_rt hs (dec_lt hk (rt_lt hj ht) ho) (dec_lt hk (rt_lt hj ht') ho')]
  exact this

/-- the new index at position `1` sees (old) neighbours of `s` -/
theorem lemmaI_1 {k s j t t' : ℕ} (hk : 1 ≤ k) (hs : s < 3 * k - 1) (hj : j < 3 * (k + 1) - 1)
    (ht : t < 3 * (k + 1) - 1) (ht' : t' < 3 * (k + 1) - 1) (h1 : rt (3 * (k + 1) - 1) j t = 1)
    (ho' : Old k (rt (3 * (k + 1) - 1) j t')) (h : AN (k + 1) t t') :
    AN k (rt (3 * k - 1) s 0) (insOld k s j t') := by
  rw [← AN_rt (k := k + 1) hj ht ht', h1] at h
  have := dec_x hk (rt_lt hj ht') ho' h
  unfold insOld
  rw [AN_rt hs (by omega) (dec_lt hk (rt_lt hj ht') ho')]
  exact this

/-- the new index at position `k + 1` sees (old) neighbours of `s + k` -/
theorem lemmaI_k1 {k s j t t' : ℕ} (hk : 1 ≤ k) (hs : s < 3 * k - 1) (hj : j < 3 * (k + 1) - 1)
    (ht : t < 3 * (k + 1) - 1) (ht' : t' < 3 * (k + 1) - 1)
    (h1 : rt (3 * (k + 1) - 1) j t = k + 1)
    (ho' : Old k (rt (3 * (k + 1) - 1) j t')) (h : AN (k + 1) t t') :
    AN k (rt (3 * k - 1) s k) (insOld k s j t') := by
  rw [← AN_rt (k := k + 1) hj ht ht', h1] at h
  have := dec_y hk (rt_lt hj ht') ho' h
  unfold insOld
  rw [AN_rt hs (by omega) (dec_lt hk (rt_lt hj ht') ho')]
  exact this

/-- the new index at position `2k + 2` sees (old) vertices `s + d`, `1 ≤ d ≤ k − 1` -/
theorem lemmaI_r {k s j t t' : ℕ} (hk : 1 ≤ k) (hj : j < 3 * (k + 1) - 1)
    (ht : t < 3 * (k + 1) - 1) (ht' : t' < 3 * (k + 1) - 1)
    (h1 : rt (3 * (k + 1) - 1) j t = 2 * k + 2)
    (ho' : Old k (rt (3 * (k + 1) - 1) j t')) (h : AN (k + 1) t t') :
    ∃ d, 1 ≤ d ∧ d + 1 ≤ k ∧ insOld k s j t' = rt (3 * k - 1) s d := by
  rw [← AN_rt (k := k + 1) hj ht ht', h1] at h
  exact ⟨_, (dec_r hk (rt_lt hj ht') ho' h).1, (dec_r hk (rt_lt hj ht') ho' h).2, rfl⟩

/-- the new indices are pairwise as in `Γ_{k+1}`: `1 ≁ k+1`; `1, k+1 ∼ 2k+2` -/
theorem lemmaI_new {k : ℕ} (hk : 1 ≤ k) :
    ¬ AN (k + 1) 1 (k + 1) ∧ AN (k + 1) 1 (2 * k + 2) ∧ AN (k + 1) (k + 1) (2 * k + 2) := by
  unfold AN; omega

end V1

end ZoomN3
