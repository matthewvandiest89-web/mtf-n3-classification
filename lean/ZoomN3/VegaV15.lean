/-
Independent sets of Vega graphs and weak attachment: V15, V25 ([LPR 4.15, 4.25]; paper
Lemmas A.18, A.26). Only "at least one type" is proved (as in the paper), and only
the part of each type that is used.

Proof of V15: (1) by hand, no independent set meets all three colours of `Γ`; (2) by hand, two
colours: the third-colour vertex `j` of the paper governs, or the set is small; (3) at most one
colour: the remaining case analysis is abstracted to sixteen Booleans (membership of the eight
outer names, which colours occur, membership of `0`, `i − 1`, `2i − 1`, and `μ, ν`) and checked by
`decide +kernel` (`v15fin`) against fifteen candidate governors (`zname`); the soundness of the
abstraction is `zout_sound`, `zgam_sound`, `zval_sound`.
-/
import ZoomN3.VegaSmall

namespace ZoomN3

/-! ### The finite part -/

/-- outer adjacency of the fifteen candidate governors (outer `0..7`; `0, i−1, i, 2i−1, 2i−2, 2i,
3i−2`) to the outer name `k` -/
def zout (z k : ℕ) : Bool :=
  if z < 8 then topAdj z k else
  if z < 10 then (k == 0 || k == 3) else if z < 13 then (k == 4 || k == 1) else (k == 2 || k == 5)

def zoutAll (z : ℕ) (a v c u b w x y : Bool) : Bool :=
  (!a || zout z 0) && (!v || zout z 1) && (!c || zout z 2) && (!u || zout z 3) &&
  (!b || zout z 4) && (!w || zout z 5) && (!x || zout z 6) && (!y || zout z 7)

def zgam (z : ℕ) (cR cG cB s0 s1 s2 : Bool) : Bool :=
  match z with
  | 0 | 3 => !cG && !cB
  | 1 | 4 => !cR && !cB
  | 2 | 5 => !cR && !cG
  | 6 | 7 => !cR && !cG && !cB
  | 8 => !cR && !cB
  | 9 | 10 => !cR && !cG
  | 11 => !cG && !cB
  | 12 => !cG && !cB && !s1
  | 13 => !cG && !cB && !s0
  | _ => !cR && !cB && !s2

def zval (z : ℕ) (μ ν : Bool) : Bool := if z = 7 then !μ else if z = 11 then !ν else true

def v15concl (a v c u b w x y cR cG cB s0 s1 s2 μ ν : Bool) : Bool :=
  (List.range 15).any (fun z => zval z μ ν && zoutAll z a v c u b w x y && zgam z cR cG cB s0 s1 s2) ||
  (μ && u && v && w) || (ν && b && v && s1) || (c && w && s0) || (!ν && c && w && s2)

def v15hyp (a v c u b w x y cR cG cB s0 s1 s2 μ ν : Bool) : Bool :=
  !(a && v) && !(v && c) && !(c && u) && !(u && b) && !(b && w) && !(w && a) && !(x && a) &&
  !(x && b) && !(x && c) && !(y && u) && !(y && v) && !(y && w) && !(x && y) && !(a && cR) &&
  !(u && cR) && !(b && cG) && !(v && cG) && !(c && cB) && !(w && cB) && !(cR && cG) &&
  !(cR && cB) && !(cG && cB) && !(s0 && !cR) && !(s1 && !cR) && !(s2 && !cG) && !(μ && y) &&
  !(ν && s2)

theorem v15fin : ∀ a v c u b w x y cR cG cB s0 s1 s2 μ ν : Bool,
    (!v15hyp a v c u b w x y cR cG cB s0 s1 s2 μ ν || v15concl a v c u b w x y cR cG cB s0 s1 s2 μ ν) = true := by
  decide +kernel

/-- the fifteen candidate governors -/
def zname (i z : ℕ) : ℕ :=
  match z with
  | 0 => 3 * i - 1 + 0 | 1 => 3 * i - 1 + 1 | 2 => 3 * i - 1 + 2 | 3 => 3 * i - 1 + 3
  | 4 => 3 * i - 1 + 4 | 5 => 3 * i - 1 + 5 | 6 => 3 * i - 1 + 6 | 7 => 3 * i - 1 + 7
  | 8 => 0 | 9 => i - 1 | 10 => i | 11 => 2 * i - 1 | 12 => 2 * i - 2 | 13 => 2 * i
  | _ => 3 * i - 2

theorem zval_sound {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} {z : ℕ} (hz : z < 15)
    (h : zval z μ ν = true) : VVal i μ ν (zname i z) := by
  interval_cases z <;> simp only [zval, zname] at h ⊢ <;> simp at h <;>
    first | vval | (apply VVal.mkν h <;> omega) | (apply VVal.mkμ h <;> omega)

theorem zout_sound {i : ℕ} (hi : 2 ≤ i) {z k : ℕ} (hz : z < 15) (hk : k < 8)
    (h : zout z k = true) : VA i (zname i z) (3 * i - 1 + k) := by
  interval_cases z <;> simp only [zout, zname] at h ⊢ <;> simp at h <;>
    first | exact (VA_TT _ _ (by omega) hk).mpr h | (rw [VA_GT (by omega)]; omega)

theorem zgam_sound {i : ℕ} (hi : 2 ≤ i) {z p : ℕ} (hz : z < 15) {cR cG cB s0 s1 s2 : Bool}
    (h : zgam z cR cG cB s0 s1 s2 = true) (hp : p < 3 * i - 1)
    (hR : p < i → cR = true) (hG : i ≤ p → p < 2 * i → cG = true) (hB : 2 * i ≤ p → cB = true)
    (h0 : p = 0 → s0 = true) (h1 : p = i - 1 → s1 = true) (h2 : p = 2 * i - 1 → s2 = true) :
    VA i (zname i z) p := by
  interval_cases z <;> simp only [zgam, zname, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢ <;>
    simp only [h, Bool.false_eq_true, imp_false] at hR hG hB h0 h1 h2 <;>
    first | (rw [VA_TG (by omega)]; omega) | (rw [VA_GG (by omega) hp]; omega)

theorem zoutAll_sound {z : ℕ} {o0 o1 o2 o3 o4 o5 o6 o7 : Bool}
    (h : zoutAll z o0 o1 o2 o3 o4 o5 o6 o7 = true) {k : ℕ} (hk : k < 8)
    (ho : [o0, o1, o2, o3, o4, o5, o6, o7].getD k false = true) : zout z k = true := by
  simp only [zoutAll, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  interval_cases k <;> simp only [List.getD_cons_succ, List.getD_cons_zero] at ho <;>
    simp only [ho] at h <;> simp_all

/-! ### V15 -/

/-- the conclusion of V15 (types (a)–(f), the parts that are used) -/
def V15concl (i : ℕ) (μ ν : Bool) (T : ℕ → Prop) : Prop :=
  (∃ z, VVal i μ ν z ∧ ∀ p, T p → VA i z p) ∨
  (μ = true ∧ T (3 * i - 1 + 3) ∧ T (3 * i - 1 + 1) ∧ T (3 * i - 1 + 5)) ∨
  (ν = true ∧ T (3 * i - 1 + 4) ∧ T (3 * i - 1 + 1) ∧ T (i - 1)) ∨
  (T (3 * i - 1 + 2) ∧ T (3 * i - 1 + 5) ∧ T 0) ∨
  (ν = false ∧ T (3 * i - 1 + 2) ∧ T (3 * i - 1 + 5) ∧ T (2 * i - 1)) ∨
  ((T (3 * i - 1 + 6) ∨ T (3 * i - 1 + 7)) ∧
    ∃ p p', T p ∧ T p' ∧ p < 3 * i - 1 ∧ p' < 3 * i - 1 ∧ vcol i p ≠ vcol i p')

theorem exists_max_of_bdd {P : ℕ → Prop} {N : ℕ} (h : ∃ k, P k) (hb : ∀ k, P k → k < N) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  classical
  obtain ⟨k, hk⟩ := h
  exact ⟨Nat.findGreatest P N, Nat.findGreatest_spec (m := k) (hb k hk).le hk,
    fun k' hk' => Nat.le_findGreatest (hb k' hk').le hk'⟩

theorem exists_min_of {P : ℕ → Prop} (h : ∃ k, P k) : ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun k hk => Nat.find_min' h hk⟩

set_option maxHeartbeats 1000000 in
/-- **V15** ([LPR 4.15], "at least one"): every independent set of `Υ_i^{μν}` is governed, or of
one of the types (b)–(f). -/
theorem V15 {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (T : ℕ → Prop) (hT : ∀ p, T p → VVal i μ ν p)
    (hind : ∀ p p', T p → T p' → ¬ VA i p p') : V15concl i μ ν T := by
  classical
  -- (1) not all three colours
  have hRG : ∀ r g, r < i → i ≤ g → g < 2 * i → T r → T g → g + 1 ≤ r + i := by
    intro r g h1 h2 h3 h4 h5
    have := hind r g h4 h5; rw [VA_GG (by omega) (by omega)] at this; omega
  have hGB : ∀ g β, i ≤ g → g < 2 * i → 2 * i ≤ β → β < 3 * i - 1 → T g → T β → β + 1 ≤ g + i := by
    intro g β h1 h2 h3 h4 h5 h6
    have := hind g β h5 h6; rw [VA_GG (by omega) (by omega)] at this; omega
  have hRB : ∀ r β, r < i → 2 * i ≤ β → β < 3 * i - 1 → T r → T β → r + 2 * i ≤ β := by
    intro r β h1 h2 h3 h4 h5
    have := hind r β h4 h5; rw [VA_GG (by omega) (by omega)] at this; omega
  have no3 : ∀ r g β, r < i → i ≤ g → g < 2 * i → 2 * i ≤ β → β < 3 * i - 1 → T r → T g →
      T β → False := by
    intro r g β h1 h2 h3 h4 h5 h6 h7 h8
    have := hRG r g h1 h2 h3 h6 h7; have := hGB g β h2 h3 h4 h5 h7 h8
    have := hRB r β h1 h4 h5 h6 h8; omega
  by_cases two : (∃ r g, r < i ∧ i ≤ g ∧ g < 2 * i ∧ T r ∧ T g) ∨
      (∃ g β, i ≤ g ∧ g < 2 * i ∧ 2 * i ≤ β ∧ β < 3 * i - 1 ∧ T g ∧ T β) ∨
      (∃ r β, r < i ∧ 2 * i ≤ β ∧ β < 3 * i - 1 ∧ T r ∧ T β)
  · -- (2) two colours
    by_cases hxy : T (3 * i - 1 + 6) ∨ T (3 * i - 1 + 7)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxy, ?_⟩))))
      rcases two with ⟨r, g, h1, h2, h3, h4, h5⟩ | ⟨r, g, h1, h2, h3, h4, h5, h6⟩ |
        ⟨r, g, h1, h2, h3, h4, h5⟩
      · exact ⟨r, g, h4, h5, by omega, by omega, by simp only [vcol]; split_ifs <;> omega⟩
      · exact ⟨r, g, h5, h6, by omega, by omega, by simp only [vcol]; split_ifs <;> omega⟩
      · exact ⟨r, g, h4, h5, by omega, by omega, by simp only [vcol]; split_ifs <;> omega⟩
    simp only [not_or] at hxy
    left
    rcases two with ⟨r0, g0, h1, h2, h3, hr0, hg0⟩ | ⟨g0, b0, h1, h2, h3, h4, hg0, hb0⟩ |
      ⟨r0, b0, h1, h2, h3, hr0, hb0⟩
    · -- red and green: `j = max g + i` (blue)
      obtain ⟨gm, ⟨g1, g2, g3⟩, gmax⟩ := exists_max_of_bdd (P := fun g => i ≤ g ∧ g < 2 * i ∧ T g)
        ⟨g0, h2, h3, hg0⟩ (fun k hk => hk.2.1)
      have := hRG r0 gm h1 g1 g2 hr0 g3
      refine ⟨gm + i, by vval, fun p hp => ?_⟩
      rcases VVal_cases (hT p hp) with hpn | ⟨k, hk, rfl⟩
      · rw [VA_GG (by omega) hpn]
        by_cases a1 : p < i
        · have := hRG p gm a1 g1 g2 hp g3; omega
        by_cases a2 : p < 2 * i
        · have := gmax p ⟨by omega, a2, hp⟩; omega
        · exact (no3 r0 g0 p h1 h2 h3 (by omega) hpn hr0 hg0 hp).elim
      · interval_cases k
        · exact (hind _ _ hp hr0 (by vadj)).elim
        · exact (hind _ _ hp hg0 (by vadj)).elim
        · vadj
        · exact (hind _ _ hp hr0 (by vadj)).elim
        · exact (hind _ _ hp hg0 (by vadj)).elim
        · vadj
        · exact (hxy.1 hp).elim
        · exact (hxy.2 hp).elim
    · -- green and blue: `j = min g − i` (red)
      obtain ⟨gm, ⟨g1, g2, g3⟩, gmin⟩ := exists_min_of (P := fun g => i ≤ g ∧ g < 2 * i ∧ T g)
        ⟨g0, h1, h2, hg0⟩
      refine ⟨gm - i, by vval, fun p hp => ?_⟩
      rcases VVal_cases (hT p hp) with hpn | ⟨k, hk, rfl⟩
      · rw [VA_GG (by omega) hpn]
        by_cases a1 : p < i
        · exact (no3 p g0 b0 a1 h1 h2 h3 h4 hp hg0 hb0).elim
        by_cases a2 : p < 2 * i
        · have := gmin p ⟨by omega, a2, hp⟩; omega
        · have := hGB gm p g1 g2 (by omega) hpn g3 hp; omega
      · interval_cases k
        · vadj
        · exact (hind _ _ hp hg0 (by vadj)).elim
        · exact (hind _ _ hp hb0 (by vadj)).elim
        · vadj
        · exact (hind _ _ hp hg0 (by vadj)).elim
        · exact (hind _ _ hp hb0 (by vadj)).elim
        · exact (hxy.1 hp).elim
        · exact (hxy.2 hp).elim
    · -- red and blue: `j = max r + i` (green, `≤ 2i − 2`)
      obtain ⟨rm, ⟨g1, g3⟩, rmax⟩ := exists_max_of_bdd (P := fun r => r < i ∧ T r)
        ⟨r0, h1, hr0⟩ (fun k hk => hk.1)
      have := hRB rm b0 g1 h2 h3 g3 hb0
      refine ⟨rm + i, by vval, fun p hp => ?_⟩
      rcases VVal_cases (hT p hp) with hpn | ⟨k, hk, rfl⟩
      · rw [VA_GG (by omega) hpn]
        by_cases a1 : p < i
        · have := rmax p ⟨a1, hp⟩; omega
        by_cases a2 : p < 2 * i
        · exact (no3 r0 p b0 h1 (by omega) a2 h2 h3 hr0 hp hb0).elim
        · have := hRB rm p g1 (by omega) hpn g3 hp; omega
      · interval_cases k
        · exact (hind _ _ hp hr0 (by vadj)).elim
        · vadj
        · exact (hind _ _ hp hb0 (by vadj)).elim
        · exact (hind _ _ hp hr0 (by vadj)).elim
        · vadj
        · exact (hind _ _ hp hb0 (by vadj)).elim
        · exact (hxy.1 hp).elim
        · exact (hxy.2 hp).elim
  · -- (3) at most one colour: the finite check
    simp only [not_or, not_exists, not_and] at two
    obtain ⟨nRG, nGB, nRB⟩ := two
    have F := v15fin (decide (T (3 * i - 1 + 0))) (decide (T (3 * i - 1 + 1)))
      (decide (T (3 * i - 1 + 2))) (decide (T (3 * i - 1 + 3))) (decide (T (3 * i - 1 + 4)))
      (decide (T (3 * i - 1 + 5))) (decide (T (3 * i - 1 + 6))) (decide (T (3 * i - 1 + 7)))
      (decide (∃ r, r < i ∧ T r)) (decide (∃ g, i ≤ g ∧ g < 2 * i ∧ T g))
      (decide (∃ β, 2 * i ≤ β ∧ β < 3 * i - 1 ∧ T β)) (decide (T 0)) (decide (T (i - 1)))
      (decide (T (2 * i - 1))) μ ν
    have Hy : v15hyp (decide (T (3 * i - 1 + 0))) (decide (T (3 * i - 1 + 1)))
      (decide (T (3 * i - 1 + 2))) (decide (T (3 * i - 1 + 3))) (decide (T (3 * i - 1 + 4)))
      (decide (T (3 * i - 1 + 5))) (decide (T (3 * i - 1 + 6))) (decide (T (3 * i - 1 + 7)))
      (decide (∃ r, r < i ∧ T r)) (decide (∃ g, i ≤ g ∧ g < 2 * i ∧ T g))
      (decide (∃ β, 2 * i ≤ β ∧ β < 3 * i - 1 ∧ T β)) (decide (T 0)) (decide (T (i - 1)))
      (decide (T (2 * i - 1))) μ ν = true := by
      simp only [v15hyp, Bool.and_eq_true, Bool.not_eq_true']
      repeat' apply And.intro
      all_goals
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hc
      all_goals first
        | exact hind _ _ hc.1 hc.2 (by vadj)
        | (obtain ⟨⟨r, hr, hTr⟩, ⟨g, hg, hg', hTg⟩⟩ := hc; exact nRG r g hr hg hg' hTr hTg)
        | (obtain ⟨⟨r, hr, hTr⟩, ⟨g, hg, hg', hTg⟩⟩ := hc; exact nRB r g hr hg hg' hTr hTg)
        | (obtain ⟨⟨r, hr, hr', hTr⟩, ⟨g, hg, hg', hTg⟩⟩ := hc; exact nGB r g hr hr' hg hg' hTr hTg)
        | (obtain ⟨h1, r, hr, hTr⟩ := hc; exact hind _ _ h1 hTr (by vadj))
        | (obtain ⟨h1, r, hr, hr', hTr⟩ := hc; exact hind _ _ h1 hTr (by vadj))
        | exact hc.2 ⟨0, by omega, hc.1⟩
        | exact hc.2 ⟨i - 1, by omega, hc.1⟩
        | exact hc.2 ⟨2 * i - 1, by omega, by omega, hc.1⟩
        | exact (hT _ hc.2).2.1 ⟨hc.1, rfl⟩
        | exact (hT _ hc.2).2.2 ⟨hc.1, rfl⟩
    rw [Hy, Bool.not_true, Bool.false_or] at F
    simp only [v15concl, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at F
    rcases F with (((⟨z, hz, ⟨hzv, hzo⟩, hzg⟩ | hb) | hc) | hd) | he
    · left
      refine ⟨zname i z, zval_sound hi hz hzv, fun p hp => ?_⟩
      rcases VVal_cases (hT p hp) with hpn | ⟨k, hk, rfl⟩
      · refine zgam_sound hi hz hzg hpn (fun h => ?_) (fun h h' => ?_) (fun h => ?_) (fun h => ?_)
          (fun h => ?_) (fun h => ?_) <;> simp only [decide_eq_true_eq]
        · exact ⟨p, h, hp⟩
        · exact ⟨p, h, h', hp⟩
        · exact ⟨p, h, hpn, hp⟩
        · exact h ▸ hp
        · exact h ▸ hp
        · exact h ▸ hp
      · refine zout_sound hi hz hk (zoutAll_sound hzo hk ?_)
        interval_cases k <;> simp only [List.getD_cons_succ, List.getD_cons_zero, hp,
          decide_true]
    · exact Or.inr (Or.inl (by simpa only [and_assoc] using hb))
    · exact Or.inr (Or.inr (Or.inl (by simpa only [and_assoc] using hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [and_assoc] using hd))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [and_assoc] using he)))))

/-! ### V25 -/

variable {V : Type} {H : SimpleGraph V}

/-- `μ = 1`, `q ∼ u, v, w, x`: `q` in the role of `y` gives a copy of `Υ_i^{0ν}`. -/
theorem VCopy.addY {i : ℕ} (hi : 2 ≤ i) {ν : Bool} {f : ℕ → V} (hf : VCopy H i true ν f) {q : V}
    (hu : H.Adj q (f (3 * i - 1 + 3))) (hv : H.Adj q (f (3 * i - 1 + 1)))
    (hw : H.Adj q (f (3 * i - 1 + 5))) (hx : H.Adj q (f (3 * i - 1 + 6))) :
    VCopy H i false ν (Function.update f (3 * i - 1 + 7) q) := by
  have key : ∀ r, VVal i false ν r → r ≠ 3 * i - 1 + 7 → VA i (3 * i - 1 + 7) r → H.Adj q (f r) := by
    intro r hrv hne h
    rcases VVal_cases hrv with hr | ⟨k, hk, rfl⟩
    · rw [VA_TG hr] at h; omega
    · rw [VA_TT _ _ (by omega) hk] at h
      interval_cases k <;> simp_all [topAdj, pairIn, vegaTop]
  have val : ∀ r, VVal i false ν r → r ≠ 3 * i - 1 + 7 → VVal i true ν r :=
    fun r h hne => ⟨h.1, fun h' => hne h'.2, h.2.2⟩
  intro p r hp hr hpr
  by_cases h1 : p = 3 * i - 1 + 7
  · subst h1
    have hne : r ≠ 3 * i - 1 + 7 := fun e => VA_irrefl i _ (e ▸ hpr)
    rw [Function.update_self, Function.update_of_ne hne]
    exact key r hr hne hpr
  by_cases h2 : r = 3 * i - 1 + 7
  · subst h2
    rw [Function.update_self, Function.update_of_ne h1]
    exact (key p hp h1 (VA_symm hpr)).symm
  rw [Function.update_of_ne h1, Function.update_of_ne h2]
  exact hf p r (val p hp h1) (val r hr h2) hpr

section V25
variable (htf : TriFree H) (hcn : CommonNbr H) (hD : PropD H 4)
include htf hcn hD

/-- **V25** (weak attachment; [LPR 4.25]): (Max); the trace of every vertex of `H` is governed by
a vertex of `Ω`. -/
theorem V25 {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} {f : ℕ → V} (hf : VCopy H i μ ν f)
    (hmax : VMax H i μ ν) (q : V) :
    ∃ z, VVal i μ ν z ∧ ∀ p, VVal i μ ν p → H.Adj q (f p) → VA i z p := by
  have hind : ∀ p p', (VVal i μ ν p ∧ H.Adj q (f p)) → (VVal i μ ν p' ∧ H.Adj q (f p')) →
      ¬ VA i p p' := fun p p' h h' hv => htf _ _ _ h.2 (hf p p' h.1 h'.1 hv) h'.2
  rcases V15 hi (fun p => VVal i μ ν p ∧ H.Adj q (f p)) (fun p h => h.1) hind with
    h | ⟨hμ, ⟨-, hu⟩, ⟨-, hv⟩, ⟨-, hw⟩⟩ | ⟨hν, ⟨-, hb⟩, ⟨-, hv⟩, ⟨-, hr⟩⟩ |
    ⟨⟨-, hc⟩, ⟨-, hw⟩, ⟨-, h0⟩⟩ | ⟨hν, ⟨-, hc⟩, ⟨-, hw⟩, ⟨-, h2⟩⟩ | ⟨hxy, p, p', hp, hp', hl, hl', hcol⟩
  · obtain ⟨z, hz, hz'⟩ := h
    exact ⟨z, hz, fun p hp hq => hz' p ⟨hp, hq⟩⟩
  · -- (b)
    subst hμ
    have hx := V16a htf hcn hD hi hf hu hv hw
    have := hmax _ _ _ _ hi (hf.addY hi hu hv hw hx)
    cases ν <;> simp [vsize] at this
  · -- (c)
    subst hν
    obtain ⟨f', hf'⟩ := V18 htf hcn hD hi hf (Or.inl ⟨hb, hv, hr⟩)
    have := hmax _ _ _ _ hi hf'
    cases μ <;> simp [vsize] at this
  · -- (d)
    cases ν
    · obtain ⟨f', hf'⟩ := V21 htf hcn hD hi hf hc hw (Or.inl h0)
      have := hmax _ _ _ _ (by omega) hf'
      cases μ <;> simp [vsize] at this <;> omega
    · obtain ⟨f', hf'⟩ := V18 htf hcn hD hi hf (Or.inr ⟨hc, hw, h0⟩)
      have := hmax _ _ _ _ hi hf'
      cases μ <;> simp [vsize] at this
  · -- (e)
    subst hν
    obtain ⟨f', hf'⟩ := V21 htf hcn hD hi hf hc hw (Or.inr h2)
    have := hmax _ _ _ _ (by omega) hf'
    cases μ <;> simp [vsize] at this <;> omega
  · -- (f): small
    refine (V23 htf hcn hD hi hf hmax ?_ hp.1 hp'.1 hl hl' hcol hp.2 hp'.2).elim
    rcases hxy with ⟨-, h⟩ | ⟨hy, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, h⟩
      cases μ
      · rfl
      · exact (hy.2.1 ⟨rfl, rfl⟩).elim

end V25

end ZoomN3
