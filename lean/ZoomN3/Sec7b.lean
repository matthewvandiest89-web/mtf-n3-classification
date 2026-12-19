/-
Paper §5.3: the port order as a structure, the run property (Lemma 7.2 (b)), Lemma 7.3 (path
triples), and the group index of a port (the "groups" of §7 as a function `grp`).
-/
import ZoomN3.Sec7a

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ZoomN3

open Classical Finset

/-! ### Group index: abstract construction -/

section Grp
variable {V : Type} [Fintype V] (P : V → Prop) (f : V → ℕ) (cls : V → Fin 3)

/-- `y` is the last port of its group: its immediate successor exists and has another class -/
def IsTop (y : V) : Prop :=
  P y ∧ ∃ y', P y' ∧ f y < f y' ∧ cls y' ≠ cls y ∧ ∀ y'', P y'' → f y < f y'' → f y' ≤ f y''

/-- the group index of a port: the number of groups before it -/
noncomputable def grpOf (z : V) : ℕ := (univ.filter fun y => IsTop P f cls y ∧ f y < f z).card

variable {P f cls}

theorem top_between (hinj : ∀ z z', P z → P z' → f z = f z' → z = z') {z z' : V} (hz : P z)
    (hz' : P z') (hlt : f z < f z') (hne : cls z ≠ cls z') :
    ∃ y, IsTop P f cls y ∧ f z ≤ f y ∧ f y < f z' := by
  let S := univ.filter fun y => P y ∧ f z ≤ f y ∧ f y < f z' ∧ cls y = cls z
  have hS : S.Nonempty := ⟨z, by simp [S, hz, hlt]⟩
  obtain ⟨y, hy, hymax⟩ := exists_max_image S f hS
  simp only [S, mem_filter, mem_univ, true_and] at hy hymax
  let T := univ.filter fun y'' => P y'' ∧ f y < f y''
  have hT : T.Nonempty := ⟨z', by simp [T, hz', hy.2.2.1]⟩
  obtain ⟨y', hy', hymin⟩ := exists_min_image T f hT
  simp only [T, mem_filter, mem_univ, true_and] at hy' hymin
  have h1 : f y' ≤ f z' := hymin z' ⟨hz', hy.2.2.1⟩
  have hcl : cls y' ≠ cls y := by
    intro e
    have hne' : y' ≠ z' := by
      rintro rfl
      exact hne (by rw [← hy.2.2.2, e])
    have : f y' ≠ f z' := fun e' => hne' (hinj _ _ hy'.1 hz' e')
    have := hymax y' ⟨hy'.1, by omega, by omega, by rw [e, hy.2.2.2]⟩
    omega
  exact ⟨y, ⟨hy.1, y', hy'.1, hy'.2, hcl, fun y'' h1 h2 => hymin y'' ⟨h1, h2⟩⟩, hy.2.1, hy.2.2.1⟩

theorem grp_mono {z z' : V} (h : f z ≤ f z') : grpOf P f cls z ≤ grpOf P f cls z' := by
  apply card_le_card
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  exact ⟨hy.1, by omega⟩

theorem grp_lt (hinj : ∀ z z', P z → P z' → f z = f z' → z = z') {z z' : V} (hz : P z)
    (hz' : P z') (hne : cls z ≠ cls z') : f z < f z' ↔ grpOf P f cls z < grpOf P f cls z' := by
  constructor
  · intro hlt
    obtain ⟨y, hy, h1, h2⟩ := top_between hinj hz hz' hlt hne
    apply card_lt_card
    refine ⟨fun t ht => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, by omega⟩
    · have : y ∈ univ.filter fun y => IsTop P f cls y ∧ f y < f z := hsub (by simp [hy, h2])
      simp only [mem_filter, mem_univ, true_and] at this
      omega
  · intro hlt
    by_contra hcon
    have := grp_mono (P := P) (cls := cls) (not_lt.mp hcon)
    omega

/-- residue of a natural number mod 3 -/
def c3 (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by omega)⟩

theorem c3_succ (c : Fin 3) (n : ℕ) : c + c3 (n + 1) = c + c3 n + 1 := by
  apply Fin.ext
  simp only [Fin.val_add, c3]
  omega

theorem c3_zero (c : Fin 3) : c + c3 0 = c := by
  apply Fin.ext
  simp [Fin.val_add, c3]

theorem fin3_step : ∀ x y : Fin 3, x ≠ y → x ≠ y + 1 → y = x + 1 := by decide

/-- every group but the first has a predecessor group, whose class is one less (run property) -/
theorem grp_pred (hinj : ∀ z z', P z → P z' → f z = f z' → z = z')
    (hrun : ∀ z z', P z → P z' → cls z = cls z' + 1 → f z < f z' →
      ∃ y, P y ∧ f z < f y ∧ f y < f z')
    {z : V} (hz : P z) (hpos : 0 < grpOf P f cls z) :
    ∃ y, P y ∧ grpOf P f cls y + 1 = grpOf P f cls z ∧ cls z = cls y + 1 := by
  have hne : (univ.filter fun y => IsTop P f cls y ∧ f y < f z).Nonempty := card_pos.mp hpos
  obtain ⟨y, hy, hymax⟩ := exists_max_image _ f hne
  simp only [mem_filter, mem_univ, true_and] at hy hymax
  obtain ⟨htop, hyz⟩ := hy
  refine ⟨y, htop.1, ?_, ?_⟩
  · have : (univ.filter fun t => IsTop P f cls t ∧ f t < f z) =
        insert y (univ.filter fun t => IsTop P f cls t ∧ f t < f y) := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        have := hymax t ⟨h1, h2⟩
        by_cases e : f t = f y
        · exact Or.inl (hinj _ _ h1.1 htop.1 e)
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨htop, hyz⟩
        · exact ⟨h1, by omega⟩
    unfold grpOf
    rw [this, card_insert_of_notMem (by simp)]
  · have hPy := htop.1
    obtain ⟨-, y', hy', hlt, hcl, hmin⟩ := htop
    have h1 : f y' ≤ f z := hmin z hz hyz
    have hcz : cls y' = cls z := by
      by_contra hne'
      have hyz' : y' ≠ z := fun e => hne' (by rw [e])
      have : f y' ≠ f z := fun e => hyz' (hinj _ _ hy' hz e)
      obtain ⟨t, ht, t1, t2⟩ := top_between hinj hy' hz (by omega) hne'
      have := hymax t ⟨ht, t2⟩
      omega
    rw [← hcz]
    refine fin3_step _ _ (Ne.symm hcl) ?_
    intro e
    obtain ⟨t, ht, t1, t2⟩ := hrun y y' hPy hy' e hlt
    have := hmin t ht t1
    omega

/-- **Groups** (the content of "Fix ≺. A group is a maximal ≺-interval of ports of one class" and
of the run property, Lemma 7.2 (b)): a group index `grp`, the number `N` of groups and the class
`c0` of the first group. -/
theorem exists_grp (hinj : ∀ z z', P z → P z' → f z = f z' → z = z')
    (hrun : ∀ z z', P z → P z' → cls z = cls z' + 1 → f z < f z' →
      ∃ y, P y ∧ f z < f y ∧ f y < f z') :
    ∃ (grp : V → ℕ) (N : ℕ) (c0 : Fin 3),
      (∀ z z', P z → P z' → cls z ≠ cls z' → (f z < f z' ↔ grp z < grp z')) ∧
      (∀ z z', f z ≤ f z' → grp z ≤ grp z') ∧
      (∀ z, P z → cls z = c0 + c3 (grp z)) ∧
      (∀ g, g < N ↔ ∃ z, P z ∧ grp z = g) := by
  have hsame : ∀ z z', P z → P z' → grpOf P f cls z = grpOf P f cls z' → cls z = cls z' := by
    intro z z' hz hz' e
    by_contra hne
    by_cases h : f z < f z'
    · have := (grp_lt hinj hz hz' hne).mp h; omega
    · have hne' : z ≠ z' := fun e => hne (by rw [e])
      have : f z ≠ f z' := fun e' => hne' (hinj _ _ hz hz' e')
      have := (grp_lt hinj hz' hz (Ne.symm hne)).mp (by omega); omega
  let c0 : Fin 3 := if h : ∃ z, P z ∧ grpOf P f cls z = 0 then cls h.choose else 0
  have hc0 : ∀ z, P z → grpOf P f cls z = 0 → cls z = c0 := by
    intro z hz e
    have h : ∃ z, P z ∧ grpOf P f cls z = 0 := ⟨z, hz, e⟩
    simp only [c0, dif_pos h]
    exact hsame _ _ hz h.choose_spec.1 (by rw [e, h.choose_spec.2])
  have hcls : ∀ n z, P z → grpOf P f cls z = n → cls z = c0 + c3 n := by
    intro n
    induction n with
    | zero => intro z hz e; rw [c3_zero]; exact hc0 z hz e
    | succ n ih =>
      intro z hz e
      obtain ⟨y, hy, y1, y2⟩ := grp_pred hinj hrun hz (by omega)
      rw [y2, ih y hy (by have : grpOf P f cls y + 1 = grpOf P f cls z := y1; omega), c3_succ]
  have hdown : ∀ d g, (∃ z, P z ∧ grpOf P f cls z = g) → d ≤ g → ∃ z, P z ∧ grpOf P f cls z = g - d := by
    intro d
    induction d with
    | zero => intro g h _; simpa using h
    | succ d ih =>
      intro g h hd
      obtain ⟨z, hz, e⟩ := ih g h (by omega)
      obtain ⟨y, hy, y1, -⟩ := grp_pred hinj hrun hz (by omega)
      exact ⟨y, hy, by have : grpOf P f cls y + 1 = grpOf P f cls z := y1; omega⟩
  refine ⟨grpOf P f cls, if h : ∃ z, P z then (univ.filter P).sup (grpOf P f cls) + 1 else 0, c0,
    fun z z' hz hz' hne => grp_lt hinj hz hz' hne, fun z z' h => grp_mono h,
    fun z hz => hcls _ z hz rfl, fun g => ?_⟩
  by_cases h : ∃ z, P z
  · simp only [dif_pos h]
    constructor
    · intro hg
      have hne : (univ.filter P).Nonempty := by
        obtain ⟨z, hz⟩ := h; exact ⟨z, by simp [hz]⟩
      obtain ⟨z, hz, e⟩ := exists_mem_eq_sup _ hne (grpOf P f cls)
      simp only [mem_filter, mem_univ, true_and] at hz
      have := hdown (grpOf P f cls z - g) (grpOf P f cls z) ⟨z, hz, rfl⟩ (by omega)
      rw [← e] at this
      obtain ⟨y, hy, e'⟩ := this
      exact ⟨y, hy, by omega⟩
    · rintro ⟨z, hz, rfl⟩
      have : grpOf P f cls z ≤ (univ.filter P).sup (grpOf P f cls) := le_sup (f := grpOf P f cls) (by simp [hz])
      omega
  · simp only [dif_neg h]
    constructor
    · intro hg; omega
    · rintro ⟨z, hz, -⟩; exact absurd ⟨z, hz⟩ h

end Grp

/-! ### The port order -/

variable {V : Type} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

/-- the conclusion of Lemma 7.1 -/
structure PortOrd (H : SimpleGraph V) (a u : Fin 3 → V) (f : V → ℕ) : Prop where
  inj : ∀ k k' z z', PCl H a u k z → PCl H a u k' z' → f z = f z' → z = z'
  adj : ∀ k z z', PCl H a u k z → PCl H a u (k + 1) z' → (H.Adj z z' ↔ f z < f z')

theorem fin3_other2 : ∀ i k : Fin 3, i ≠ k + 1 → i ≠ k → i = k + 1 + 1 := by decide

/-- the run property: between a port of class `k+1` and a later port of class `k` there is a
port of class `k+2` -/
theorem PortOrd.run {f : V → ℕ} (hf : PortOrd H a u f) (hQ : HexFr H a u) (hc : CommonNbr H)
    {k : Fin 3} {z z' : V} (hz : PCl H a u (k + 1) z) (hz' : PCl H a u k z') (hlt : f z < f z') :
    ∃ y, PCl H a u (k + 1 + 1) y ∧ f z < f y ∧ f y < f z' := by
  have hna : ¬ H.Adj z z' := fun e => by
    have := (hf.adj k z' z hz' hz).mp e.symm
    omega
  have hne : z ≠ z' := by rintro rfl; omega
  obtain ⟨y, y1, y2⟩ := hc z z' hne hna
  obtain ⟨i, hi1, hi2, hi⟩ := hQ.P_common hz hz' (fin3_s1 k) y1 y2
  have := fin3_other2 i k hi1 hi2
  subst this
  refine ⟨y, hi, (hf.adj _ z y hz hi).mp y1, ?_⟩
  have hz'' : PCl H a u (k + 1 + 1 + 1) z' := by rw [fin3_add3]; exact hz'
  exact (hf.adj _ y z' hi hz'').mp y2.symm

/-! ### Lemma 7.3 (path triples) -/

/-- Identity (C) for a path `q – p – s`: if every vertex outside `D` sees at most one of `p, q, s`
and the vertices of `M` see none, then `w(M) ≤ w(D)` for every `w ∈ P_H`. -/
theorem triple_ineq {w : V → ℚ} (hw : InP H w) (p q s : V) (D M : V → Prop)
    (h3 : ∀ y, ¬ (H.Adj p y ∧ H.Adj q y ∧ H.Adj s y))
    (hM : ∀ y, M y → ¬ H.Adj p y ∧ ¬ H.Adj q y ∧ ¬ H.Adj s y)
    (hpair : ∀ y, ¬ D y → ¬ (H.Adj p y ∧ H.Adj q y) ∧ ¬ (H.Adj p y ∧ H.Adj s y) ∧
      ¬ (H.Adj q y ∧ H.Adj s y)) :
    ∑ y, (if M y then w y else 0) ≤ ∑ y, (if D y then w y else 0) := by
  have hp := hw.2 p
  have hq := hw.2 q
  have hs := hw.2 s
  unfold wdeg at hp hq hs
  have key : ∀ y, (if H.Adj p y then w y else 0) + (if H.Adj q y then w y else 0) +
      (if H.Adj s y then w y else 0) + (if M y then w y else 0) ≤
      w y + (if D y then w y else 0) := by
    intro y
    have hy := hw.1.1 y
    have a3 := h3 y
    have aM := hM y
    have aP := hpair y
    by_cases c1 : H.Adj p y <;> by_cases c2 : H.Adj q y <;> by_cases c3 : H.Adj s y <;>
      by_cases c4 : M y <;> by_cases c5 : D y <;>
      simp [c1, c2, c3, c4, c5] at a3 aM aP ⊢ <;> linarith
  have := Finset.sum_le_sum fun y (_ : y ∈ univ) => key y
  simp only [Finset.sum_add_distrib] at this
  have h1 := hw.1.2
  linarith

/-- `M(z)` for a port `z ∈ P_k`: the ports of the other classes not adjacent to `z`. -/
def MSet (H : SimpleGraph V) (a u : Fin 3 → V) (k : Fin 3) (z y : V) : Prop :=
  ∃ j, j ≠ k ∧ PCl H a u j y ∧ ¬ H.Adj z y

/-- the block `B_l` of a staircase position -/
def BSet (H : SimpleGraph V) (a u : Fin 3 → V) (k : Fin 3) (lab : V → ℕ) (l : ℕ) (y : V) : Prop :=
  PCl H a u k y ∧ lab y = l

/-- **Lemma 7.3 (path triples)**, (I1) and (I0) at once ((I0) is the case `r = 0`):
`w(M(z)) ≤ w(B_l)` for a port `z` of label `l` at a staircase position. -/
theorem HexFr.lemma_7_3 (hQ : HexFr H a u) (hc : CommonNbr H) {k : Fin 3} {r : ℕ}
    {iv ix lab : V → ℕ} (hst : Staircase H a u k r iv ix lab) {w : V → ℚ} (hw : InP H w)
    {z : V} (hz : PCl H a u k z) :
    ∑ y, (if MSet H a u k z y then w y else 0) ≤
      ∑ y, (if BSet H a u k lab (lab z) y then w y else 0) := by
  obtain ⟨v, hv, ev⟩ := hst.iv_surj (lab z) (hst.lab_le z hz)
  obtain ⟨x, hx, ex⟩ := hst.ix_surj (lab z + 1) (by omega) (by have := hst.lab_le z hz; omega)
  have vz : H.Adj v z := (hst.adj_vz v z hv hz).mpr (by omega)
  have xz : H.Adj x z := (hst.adj_xz x z hx hz).mpr (by omega)
  refine triple_ineq hw z v x (BSet H a u k lab (lab z)) (MSet H a u k z) ?_ ?_ ?_
  · rintro y ⟨e1, e2, -⟩
    exact hQ.tf z v y vz.symm e2 e1
  · rintro y ⟨j, hj, hy, hna⟩
    exact ⟨hna, fun e => hQ.PA hy hv (Ne.symm hj) e.symm, fun e => hQ.PU hy hx (Ne.symm hj) e.symm⟩
  · intro y hD
    refine ⟨fun ⟨e1, e2⟩ => hQ.tf z v y vz.symm e2 e1, fun ⟨e1, e2⟩ => hQ.tf z x y xz.symm e2 e1,
      fun ⟨e2, e3⟩ => ?_⟩
    rcases hQ.cls y with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hQ.AA hv hj e2
    · exact hQ.UU hx hj e3
    · by_cases hjk : j = k
      · subst hjk
        have h1 := (hst.adj_vz v y hv hj).mp e2
        have h2 := (hst.adj_xz x y hx hj).mp e3
        exact hD ⟨hj, by omega⟩
      · exact hQ.PA hj hv (Ne.symm hjk) e2.symm

end ZoomN3
