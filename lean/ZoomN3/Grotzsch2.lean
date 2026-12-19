/-
Grötzsch subgraphs: Lemmas G5–G14 (paper Lemmas A.6–A.15, Appendix A.5;
[LPR, Lemmas 4.5–4.14]).
Each lemma is proved for one index `k` (and sign `ε`); the other values are the same statement
for the copy `f ∘ g`, `g` a rotation/reflection of the names (`MHom.comp`, `MTw.comp`).
-/
import ZoomN3.Copies

namespace ZoomN3

theorem mA_lt {p q : ℕ} (h : mA p q = true) : p < 11 ∧ q < 11 := by
  simp only [mA, Kof, mE, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.or_false] at h
  omega

/-- the Grötzsch graph as a name graph -/
def mNG : NG where
  val p := p < 11
  adj p q := mA p q = true
  symm p q h := by rw [mA_symm]; exact h
  irrefl p h := by
    have := (mA_lt h).1
    rw [mA_irrefl p this] at h; exact Bool.false_ne_true h
  common p q hp hq hne hn := by
    obtain ⟨z, hz, h1, h2⟩ := mA_common p hp q hq hne (by simpa using hn)
    exact ⟨z, hz, h1, h2⟩
  twin p q hp hq hne := by
    obtain ⟨z, hz, h⟩ := mA_twin p hp q hq hne
    exact ⟨z, hz, fun e => h (by cases h1 : mA p z <;> cases h2 : mA q z <;> simp_all)⟩
  nbr p hp := by
    have : ∀ p, p < 11 → ∃ z, z < 11 ∧ mA p z = true := by decide
    exact this p hp

variable {V : Type} {H : SimpleGraph V}

theorem MHom.ng {f : ℕ → V} (hf : MHom H f) : mNG.Hom H f := fun _ _ _ _ h => hf.adj h

theorem NG.Hom.mhom {f : ℕ → V} (hf : mNG.Hom H f) : MHom H f := by
  intro e he
  have h : mA e.1 e.2 = true := by
    simp only [mA, Kof, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  exact hf _ _ (mA_lt h).1 (mA_lt h).2 h

/-- `x` is a twin of the name `z` w.r.t. the copy `f` of `M` -/
abbrev MTw (H : SimpleGraph V) (f : ℕ → V) (x : V) (z : ℕ) : Prop := mNG.Tw H f x z

theorem MTw.adj {f : ℕ → V} {x : V} {z : ℕ} (h : MTw H f x z) {p : ℕ} (hp : p < 11)
    (hz : mA z p = true) : H.Adj x (f p) := (h p hp).mpr hz

theorem MTw.nadj {f : ℕ → V} {x : V} {z : ℕ} (h : MTw H f x z) {p : ℕ} (hp : p < 11)
    (hz : mA z p = false) : ¬ H.Adj x (f p) := fun e => by
  have := (h p hp).mp e; simp_all [mNG]

/-- twins along a relabelling `g` of the names -/
theorem MTw.comp {f : ℕ → V} {x : V} {z : ℕ} (g : ℕ → ℕ) (hz : z < 11)
    (hga : ∀ p, p < 11 → ∀ q, q < 11 → g p < 11 ∧ mA (g p) (g q) = mA p q)
    (h : MTw H f x (g z)) : MTw H (f ∘ g) x z := by
  intro p hp
  have := h (g p) (hga p hp p hp).1
  simp only [Function.comp, this, mNG]
  rw [(hga z hz p hp).2]

theorem MTw.uncomp {f : ℕ → V} {x : V} {z : ℕ} (g : ℕ → ℕ) (hz : z < 11)
    (hga : ∀ p, p < 11 → ∀ q, q < 11 → g p < 11 ∧ mA (g p) (g q) = mA p q)
    (hs : ∀ p, p < 11 → ∃ q, q < 11 ∧ g q = p)
    (h : MTw H (f ∘ g) x z) : MTw H f x (g z) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := hs p hp
  have := h q hq
  simp only [Function.comp, mNG] at this ⊢
  rw [this, (hga z hz q hq).2]

theorem MTw.fam {f : ℕ → V} {x : V} {z : ℕ} (h : MTw H f x z) :
    ∀ p, p < 11 → mA z p = true → H.Adj x (f p) := fun p hp hz => (h p hp).mpr hz

theorem MHom.fam {f : ℕ → V} (hf : MHom H f) : ∀ p q, mA p q = true → H.Adj (f p) (f q) :=
  fun _ _ h => hf.adj h

theorem MHom.replTw {f : ℕ → V} (hf : MHom H f) {x : V} {z : ℕ} (ht : MTw H f x z) :
    MHom H (NG.repl f z x) := (hf.ng.repl ht).mhom

section G
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hcn hD

/-- **G5** ([LPR 4.5]), `k = 0`: twins of `a_0` and `c` are adjacent. -/
theorem G5 {f : ℕ → V} (hf : MHom H f) {a' c' : V} (ha : MTw H f a' 1) (hc : MTw H f c' 0) :
    H.Adj a' c' := by
  have h := lemmaB htf hcn hD (hf.replTw ha) 0 (q := c')
    (by rw [show ma (0 + 4) = 5 from rfl, NG.repl_ne _ (by decide)]; exact hc.adj (by decide) rfl)
    (by rw [show ma (0 + 1) = 2 from rfl, NG.repl_ne _ (by decide)]; exact hc.adj (by decide) rfl)
  rw [show ma 0 = 1 from rfl, NG.repl_eq] at h
  exact h.symm

/-- **G6** ([LPR 4.6]), `k = 0, ε = 1`. -/
theorem G6 {f : ℕ → V} (hf : MHom H f) {a' b' : V} (ha : MTw H f a' 1) (hb : MTw H f b' 8)
    (hn : ¬ H.Adj a' b') :
    ∃ r, H.Adj r a' ∧ H.Adj r b' ∧ H.Adj r (f 3) ∧ H.Adj r (f 7) := by
  have hne : a' ≠ b' := fun e => hb.nadj (p := 0) (by decide) rfl (e ▸ ha.adj (by decide) rfl)
  obtain ⟨r, h1, h2⟩ := hcn _ _ hne hn
  have hfa := hf.fam
  have hta := ha.fam
  have htb := hb.fam
  rcases lemmaN htf hcn hD (A0 := a') (A1 := f 6) (A2 := f 5) (B0 := b') (B1 := f 0) (B2 := f 9)
    (C0 := r) (C1 := f 3) (C2 := f 7) (by lbl_close [hta]) (by lbl_close [hta])
    (by lbl_close [htb]) (by lbl_close [hfa]) (by lbl_close [htb]) (by lbl_close [hfa])
    h1.symm h2.symm (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa])
    (by lbl_close [hfa]) with h | h
  · exact absurd h (hf.nadj htf (by decide) (by decide) (by decide) (by decide))
  · exact h

/-- **G7** ([LPR 4.7]), `k = 0`. -/
theorem G7 {f : ℕ → V} (hf : MHom H f) {b0' b2' : V} (ha : MTw H f b0' 6) (hb : MTw H f b2' 8)
    (hn : ¬ H.Adj b0' b2') :
    ∃ r, H.Adj r b0' ∧ H.Adj r b2' ∧ H.Adj r (f 7) ∧ H.Adj r (f 0) := by
  have hne : b0' ≠ b2' := fun e => hb.nadj (p := 8) (by decide) rfl (e ▸ ha.adj (by decide) rfl)
  obtain ⟨r, h1, h2⟩ := hcn _ _ hne hn
  have hfa := hf.fam
  have hta := ha.fam
  have htb := hb.fam
  rcases lemmaN htf hcn hD (A0 := b0') (A1 := f 10) (A2 := f 1) (B0 := b2') (B1 := f 9)
    (B2 := f 3) (C0 := r) (C1 := f 7) (C2 := f 0) (by lbl_close [hta]) (by lbl_close [hta])
    (by lbl_close [htb]) (by lbl_close [hfa]) (by lbl_close [htb]) (by lbl_close [hfa])
    h1.symm h2.symm (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa])
    (by lbl_close [hfa]) with h | h
  · exact absurd h (hf.nadj htf (by decide) (by decide) (by decide) (by decide))
  · exact h

/-- **G8** ([LPR 4.8]), `k = 0`. -/
theorem G8 {f : ℕ → V} (hf : MHom H f) {u v : V} (hu1 : H.Adj u (f 2)) (hu4 : H.Adj u (f 5))
    (hvu : H.Adj v u) (hv0 : H.Adj v (f 6)) :
    H.Adj v (f 7) ∨ H.Adj v (f 10) ∨
      ∃ b1' b4', MTw H f b1' 7 ∧ MTw H f b4' 10 ∧ H.Adj v b1' ∧ H.Adj v b4' := by
  have hu0 : H.Adj u (f 1) := lemmaB htf hcn hD hf 0 hu4 hu1
  by_cases h7 : H.Adj v (f 7)
  · exact Or.inl h7
  by_cases h10 : H.Adj v (f 10)
  · exact Or.inr (Or.inl h10)
  right; right
  have hfa := hf.fam
  obtain ⟨b1', hb1⟩ : ∃ b1', H.Adj b1' (f 5) ∧ H.Adj b1' (f 9) ∧ H.Adj b1' v ∧ H.Adj b1' (f 10) := by
    rcases lemmaN htf hcn hD (A0 := f 5) (A1 := f 6) (A2 := f 2) (B0 := f 9) (B1 := u) (B2 := f 8)
      (C0 := f 7) (C1 := v) (C2 := f 10) (by lbl_close [hfa]) (by lbl_close [hfa])
      (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa])
      (by lbl_close [hfa]) (by lbl_close [hfa]) hv0 hvu (by lbl_close [hfa]) (by lbl_close [hfa])
      with h | h
    · exact absurd h h10
    · exact h
  obtain ⟨b4', hb4⟩ : ∃ b4', H.Adj b4' (f 2) ∧ H.Adj b4' (f 8) ∧ H.Adj b4' v ∧ H.Adj b4' (f 7) := by
    rcases lemmaN htf hcn hD (A0 := f 2) (A1 := f 6) (A2 := f 5) (B0 := f 8) (B1 := u) (B2 := f 9)
      (C0 := f 10) (C1 := v) (C2 := f 7) (by lbl_close [hfa]) (by lbl_close [hfa])
      (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa])
      (by lbl_close [hfa]) (by lbl_close [hfa]) hv0 hvu (by lbl_close [hfa]) (by lbl_close [hfa])
      with h | h
    · exact absurd h h7
    · exact h
  obtain ⟨e1, e2, e3, e4⟩ := hb1
  obtain ⟨d1, d2, d3, d4⟩ := hb4
  -- the first map
  have g1 : MHom H (fun p => [f 9, f 7, b1', f 6, f 1, f 2, f 8, u, b4', f 5, v].getD p (f 0)) := by
    unfold MHom mE; lbl_simp; lbl_close [hfa]
  have k1 : H.Adj (f 4) b1' := lemmaB htf hcn hD g1 1 (q := f 4) (hf.adj (by decide))
    (hf.adj (by decide))
  have t1 : MTw H f b1' 7 := NG.tw_of_sup hf.ng htf (show (7 : ℕ) < 11 by decide) fun p hp h => by
    have : p = 4 ∨ p = 5 ∨ p = 9 ∨ p = 10 :=
      (by decide : ∀ p, p < 11 → mA 7 p = true → p = 4 ∨ p = 5 ∨ p = 9 ∨ p = 10) p hp h
    rcases this with rfl | rfl | rfl | rfl <;> first | exact k1.symm | assumption
  have g2 : MHom H (fun p => [f 8, f 10, b4', f 6, f 1, f 5, f 9, u, b1', f 2, v].getD p (f 0)) := by
    unfold MHom mE; lbl_simp; lbl_close [hfa]
  have k2 : H.Adj (f 3) b4' := lemmaB htf hcn hD g2 1 (q := f 3) (hf.adj (by decide))
    (hf.adj (by decide))
  have t2 : MTw H f b4' 10 := NG.tw_of_sup hf.ng htf (show (10 : ℕ) < 11 by decide) fun p hp h => by
    have : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 8 :=
      (by decide : ∀ p, p < 11 → mA 10 p = true → p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 8) p hp h
    rcases this with rfl | rfl | rfl | rfl <;> first | exact k2.symm | assumption
  exact ⟨b1', b4', t1, t2, e3.symm, d3.symm⟩

/-- **G9** ([LPR 4.9]), `k = 0`. -/
theorem G9 {f : ℕ → V} (hf : MHom H f) {q : V} (hq0 : H.Adj q (f 0)) (hq6 : H.Adj q (f 6)) :
    H.Adj q (f 7) ∨ H.Adj q (f 10) ∨
      ∃ b1' b4', MTw H f b1' 7 ∧ MTw H f b4' 10 ∧ H.Adj q b1' ∧ H.Adj q b4' :=
  G8 htf hcn hD hf (hf.adj (p := 0) (q := 2) (by decide)) (hf.adj (p := 0) (q := 5) (by decide))
    hq0 hq6

/-- G10, Case A -/
theorem G10A {f : ℕ → V} (hf : MHom H f) {q z : V} (h1 : H.Adj q (f 1)) (h2 : H.Adj q (f 2))
    (h5 : H.Adj q (f 5)) (hzq : H.Adj z q) (hz6 : H.Adj z (f 6)) (hz10 : H.Adj z (f 10)) :
    H.Adj q (f 3) ∧ H.Adj q (f 4) := by
  have hfa := hf.fam
  obtain ⟨c', T, hT, hc⟩ := dm_list 4 hD (by norm_num) le_rfl htf
    [f 0, f 1, f 2, f 4, f 5, f 6, f 7, f 8, f 9, f 10, q, z] q
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (1, 8), (2, 8), (2, 9), (3, 5), (3, 6), (4, 6), (4, 7),
     (5, 7), (5, 8), (6, 8), (6, 9), (7, 9), (10, 1), (10, 2), (10, 4), (11, 10), (11, 5), (11, 9)]
    (by lbl_simp; lbl_close [hfa]) [[1, 2, 3, 4, 11]] (by decide +kernel)
  lbl_simp at hT; subst hT; lbl_simp at hc
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  have g : MHom H (fun p => [c', f 1, f 2, z, f 4, f 5, f 6, f 7, f 8, f 9, f 10].getD p c') := by
    unfold MHom mE; lbl_simp; lbl_close [hfa]
  have k4 : H.Adj q (f 4) := lemmaB htf hcn hD g 3 (q := q) hzq.symm h5
  exact ⟨lemmaB htf hcn hD hf 2 (q := q) h2 k4, k4⟩

/-- **G10** ([LPR 4.10]), `k = 0`: if `q ∼ a_4, a_1` then `q ∼ a_0, …, a_4` or `q ∼ b_0`. -/
theorem G10 {f : ℕ → V} (hf : MHom H f) {q : V} (h5 : H.Adj q (f 5)) (h2 : H.Adj q (f 2)) :
    (H.Adj q (f 1) ∧ H.Adj q (f 2) ∧ H.Adj q (f 3) ∧ H.Adj q (f 4) ∧ H.Adj q (f 5)) ∨
      H.Adj q (f 6) := by
  have h1 : H.Adj q (f 1) := lemmaB htf hcn hD hf 0 h5 h2
  by_cases h6 : H.Adj q (f 6)
  · exact Or.inr h6
  left
  have hne : q ≠ f 6 := fun e => hf.nadj htf (p := 6) (q := 2) (by decide) (by decide) (by decide)
    (by decide) (e ▸ h2)
  obtain ⟨z, hzq, hz6⟩ := hcn _ _ hne h6
  rcases G8 htf hcn hD hf h2 h5 hzq.symm hz6.symm with hz | hz | ⟨b1', b4', -, t4, -, hz⟩
  · -- Case B: reflect
    have hr := hf.refl
    have := G10A htf hcn hD hr (q := q) (z := z) h1 h5 h2 hzq.symm hz6.symm hz
    exact ⟨h1, h2, this.2, this.1, h5⟩
  · have := G10A htf hcn hD hf h1 h2 h5 hzq.symm hz6.symm hz
    exact ⟨h1, h2, this.1, this.2, h5⟩
  · have hr := hf.replTw t4
    have := G10A htf hcn hD hr (q := q) (z := z)
      (by rw [NG.repl_ne _ (by decide)]; exact h1) (by rw [NG.repl_ne _ (by decide)]; exact h2)
      (by rw [NG.repl_ne _ (by decide)]; exact h5) hzq.symm
      (by rw [NG.repl_ne _ (by decide)]; exact hz6.symm) (by rw [NG.repl_eq]; exact hz)
    rw [NG.repl_ne _ (by decide), NG.repl_ne _ (by decide)] at this
    exact ⟨h1, h2, this.1, this.2, h5⟩

/-- **G11** ([LPR 4.11]), `k = 0, ε = 1`: if `q ∼ a_0, b_1` and `q ≁ a_1`, then `q ∼ b_0` and
`q` has a neighbour in `Ext(M, a_2)` (common neighbours of `a_1, a_3, b_2`). -/
theorem G11 {f : ℕ → V} (hf : MHom H f) {q : V} (h1 : H.Adj q (f 1)) (h7 : H.Adj q (f 7))
    (hn : ¬ H.Adj q (f 2)) :
    H.Adj q (f 6) ∧ ∃ t, H.Adj q t ∧ H.Adj t (f 2) ∧ H.Adj t (f 4) ∧ H.Adj t (f 8) := by
  have hfa := hf.fam
  have hne : q ≠ f 2 := fun e => hf.nadj htf (p := 2) (q := 1) (by decide) (by decide) (by decide)
    (by decide) (e ▸ h1)
  obtain ⟨z, hzq, hz2⟩ := hcn _ _ hne hn
  obtain ⟨t, ht⟩ : ∃ t, H.Adj t q ∧ H.Adj t (f 2) ∧ H.Adj t (f 8) ∧ H.Adj t (f 4) := by
    rcases lemmaN htf hcn hD (A0 := q) (A1 := f 10) (A2 := f 0) (B0 := f 2) (B1 := f 1)
      (B2 := f 7) (C0 := z) (C1 := f 8) (C2 := f 4) h1 h7 (by lbl_close [hfa])
      (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa]) hzq.symm hz2.symm
      (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa])
      with h | h
    · exact absurd h (hf.nadj htf (by decide) (by decide) (by decide) (by decide))
    · exact h
  obtain ⟨t1, t2, t3, t4⟩ := ht
  have g : MHom H (fun p => [f 8, f 1, f 6, t, f 10, f 5, f 2, f 7, f 0, f 9, f 4].getD p (f 0)) := by
    unfold MHom mE; lbl_simp; lbl_close [hfa]
  exact ⟨lemmaB htf hcn hD g 1 (q := q) h1 t1.symm, t, t1.symm, t2, t4, t3⟩

/-- **G12** ([LPR 4.12]), `k = 0, ε = 1`: if `q ∼ a_0, b_1`, then `q ∼ a_2`, or `q ∼ b_0`, or
`q` is adjacent to twins of `a_2` and of `b_0`. -/
theorem G12 {f : ℕ → V} (hf : MHom H f) {q : V} (h1 : H.Adj q (f 1)) (h7 : H.Adj q (f 7)) :
    H.Adj q (f 3) ∨ H.Adj q (f 6) ∨
      ∃ a2' b0', MTw H f a2' 3 ∧ MTw H f b0' 6 ∧ H.Adj q a2' ∧ H.Adj q b0' := by
  by_cases n3 : H.Adj q (f 3)
  · exact Or.inl n3
  by_cases n6 : H.Adj q (f 6)
  · exact Or.inr (Or.inl n6)
  right; right
  have hfa := hf.fam
  obtain ⟨b0', hb⟩ : ∃ b, H.Adj b (f 4) ∧ H.Adj b (f 8) ∧ H.Adj b q ∧ H.Adj b (f 3) := by
    rcases lemmaN htf hcn hD (A0 := f 4) (A1 := f 1) (A2 := f 10) (B0 := f 8) (B1 := f 7)
      (B2 := f 0) (C0 := f 6) (C1 := q) (C2 := f 3) (by lbl_close [hfa]) (by lbl_close [hfa])
      (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa])
      (by lbl_close [hfa]) (by lbl_close [hfa]) h1 h7 (by lbl_close [hfa]) (by lbl_close [hfa])
      with h | h
    · exact absurd h n3
    · exact h
  obtain ⟨a2', ha⟩ : ∃ a, H.Adj a (f 10) ∧ H.Adj a (f 0) ∧ H.Adj a q ∧ H.Adj a (f 6) := by
    rcases lemmaN htf hcn hD (A0 := f 10) (A1 := f 1) (A2 := f 4) (B0 := f 0) (B1 := f 7)
      (B2 := f 8) (C0 := f 2) (C1 := q) (C2 := f 6) (by lbl_close [hfa]) (by lbl_close [hfa])
      (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa])
      (by lbl_close [hfa]) (by lbl_close [hfa]) h1 h7 (by lbl_close [hfa]) (by lbl_close [hfa])
      with h | h
    · exact absurd h n6
    · exact h
  obtain ⟨b1, b2, b3, b4⟩ := hb
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have hc : H.Adj (f 9) b0' := cube htf hcn hD (a0 := f 9) (a1 := q) (a2 := f 8) (a3 := f 4)
    (b0 := b0') (b1 := f 6) (b2 := f 7) (b3 := f 1) (by lbl_close [hfa]) (by lbl_close [hfa])
    (by lbl_close [hfa]) b3.symm h7 h1 b2.symm (by lbl_close [hfa]) (by lbl_close [hfa])
    b1.symm (by lbl_close [hfa]) (by lbl_close [hfa]) n6
    (hf.nadj htf (by decide) (by decide) (by decide) (by decide))
    (hf.nadj htf (by decide) (by decide) (by decide) (by decide))
  have ta : MTw H f a2' 3 := NG.tw_of_sup hf.ng htf (show (3 : ℕ) < 11 by decide) fun p hp h => by
    have : p = 0 ∨ p = 6 ∨ p = 10 :=
      (by decide : ∀ p, p < 11 → mA 3 p = true → p = 0 ∨ p = 6 ∨ p = 10) p hp h
    rcases this with rfl | rfl | rfl <;> assumption
  have tb : MTw H f b0' 6 := NG.tw_of_sup hf.ng htf (show (6 : ℕ) < 11 by decide) fun p hp h => by
    have : p = 3 ∨ p = 4 ∨ p = 8 ∨ p = 9 :=
      (by decide : ∀ p, p < 11 → mA 6 p = true → p = 3 ∨ p = 4 ∨ p = 8 ∨ p = 9) p hp h
    rcases this with rfl | rfl | rfl | rfl <;> first | assumption | exact hc.symm
  exact ⟨a2', b0', ta, tb, a3.symm, b3.symm⟩

/-- **G13** ([LPR 4.13]), `k = 2`: `Ext(a_1)`, `Ext(a_2)`, `Ext(a_3)` are not all nonempty. -/
theorem G13 {f : ℕ → V} (hf : MHom H f) {t1 t2 t3 : V}
    (e1 : H.Adj t1 (f 1) ∧ H.Adj t1 (f 3) ∧ H.Adj t1 (f 7))
    (e2 : H.Adj t2 (f 2) ∧ H.Adj t2 (f 4) ∧ H.Adj t2 (f 8))
    (e3 : H.Adj t3 (f 3) ∧ H.Adj t3 (f 5) ∧ H.Adj t3 (f 9)) : False := by
  have hfa := hf.fam
  obtain ⟨p1, p2, p3⟩ := e1
  obtain ⟨q1, q2, q3⟩ := e2
  obtain ⟨r1, r2, r3⟩ := e3
  have k : H.Adj t2 (f 3) := lemmaB htf hcn hD hf 2 q1 q2
  have hn : ¬ H.Adj (f 7) t2 := fun h => htf _ _ _ h q2 (hf.adj (by decide))
  rcases lemmaN htf hcn hD (A0 := f 1) (A1 := f 5) (A2 := f 3) (B0 := t3) (B1 := t1) (B2 := f 8)
    (C0 := f 9) (C1 := f 7) (C2 := t2) (by lbl_close [hfa]) (by lbl_close [hfa])
    (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa])
    (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa]) (by lbl_close [hfa])
    (by lbl_close [hfa]) (by lbl_close [hfa]) with h | ⟨q, s1, s2, s3, s4⟩
  · exact hn h
  · exact dm_none 4 hD (by norm_num) le_rfl htf
      [f 0, f 1, f 2, f 3, f 5, f 7, f 8, f 9, f 10, q, t2, t3] q
      [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (4, 5), (4, 6),
       (5, 7), (5, 8), (6, 8), (10, 2), (10, 6), (10, 3), (11, 3), (11, 4), (11, 7), (9, 1), (9, 11),
       (9, 5), (9, 10)]
      (by lbl_simp; lbl_close [hfa]) (by decide +kernel)

/-- **G14** ([LPR 4.14]), `k = 1, ε = 1`: let `a_1'` be a twin of `a_1`, `t' ∼ a_1', a_3, b_2`.
If `a_1, b_1, t'` have a common neighbour, then no vertex is adjacent to `a_4, a_1, b_0`. -/
theorem G14 {f : ℕ → V} (hf : MHom H f) {a' t' q t0 : V} (ha : MTw H f a' 2)
    (ht : H.Adj t' a' ∧ H.Adj t' (f 4) ∧ H.Adj t' (f 8))
    (hq : H.Adj q (f 2) ∧ H.Adj q (f 7) ∧ H.Adj q t')
    (h0 : H.Adj t0 (f 2) ∧ H.Adj t0 (f 5) ∧ H.Adj t0 (f 6)) : False := by
  have hfa := hf.fam
  have hta := ha.fam
  obtain ⟨p1, p2, p3⟩ := ht
  obtain ⟨q1, q2, q3⟩ := hq
  obtain ⟨r1, r2, r3⟩ := h0
  obtain ⟨z, T, hT, hz⟩ := dm_list 4 hD (by norm_num) le_rfl htf
    [f 0, f 2, f 4, f 5, f 6, f 7, f 8, f 9, f 10, a', t0, t'] q
    [(0, 1), (0, 2), (0, 3), (1, 7), (1, 8), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7),
     (5, 8), (6, 8), (9, 0), (9, 7), (9, 8), (10, 1), (10, 3), (10, 4), (11, 9), (11, 2), (11, 6)]
    (by lbl_simp; lbl_close [hfa, hta]) [[0, 7, 8, 10, 11]] (by decide +kernel)
  lbl_simp at hT; subst hT; lbl_simp at hz
  obtain ⟨z1, z2, z3, z4, z5⟩ := hz
  exact dm_none 4 hD (by norm_num) le_rfl htf
    [f 0, f 2, f 4, f 5, f 6, f 7, f 8, f 10, t0, t', q, z] q
    [(0, 1), (0, 2), (0, 3), (1, 7), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6), (5, 7), (6, 7), (8, 1),
     (8, 3), (8, 4), (9, 2), (9, 6), (10, 1), (10, 5), (10, 9), (11, 7), (11, 0), (11, 8), (11, 9)]
    (by lbl_simp; lbl_close [hfa]) (by decide +kernel)

end G

end ZoomN3
