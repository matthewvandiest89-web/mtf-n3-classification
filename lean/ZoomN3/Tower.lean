/-
Towers (paper §3.1, Definition 3.1) and the converse direction of Theorem B, i.e. Theorem B (3):
for every tower datum `(L, p)` the tower `T(L, p)` is twin-free, MTF, 3-colourable (in fact
`χ = 3`), and the positive points of `P_{T(L,p)}` are exactly the admissible weightings of the
lights together with the forced weights on the hexagon.  All weighted degrees on the hexagon are
exactly `1/3` for every point of `P`.
-/
import ZoomN3.Basic

set_option linter.deprecated false

namespace ZoomN3

open Finset Sum

universe u

/-! ### The hexagon `h_0 … h_5` -/

/-- Adjacency in the 6-cycle `h_0 h_1 … h_5`. -/
def hexAdj (i j : Fin 6) : Prop := j.val = (i.val + 1) % 6 ∨ i.val = (j.val + 1) % 6

instance : DecidableRel hexAdj := fun i j => by unfold hexAdj; infer_instance

theorem hexAdj_symm : ∀ i j : Fin 6, hexAdj i j → hexAdj j i := by decide
theorem hexAdj_irrefl : ∀ i : Fin 6, ¬ hexAdj i i := by decide
theorem hex_triFree : ∀ i j k : Fin 6, hexAdj i j → hexAdj j k → hexAdj i k → False := by decide
theorem hex_adj_mod : ∀ i j : Fin 6, hexAdj i j → i.val % 3 ≠ j.val % 3 := by decide
theorem hex_common : ∀ i j : Fin 6, i ≠ j → ¬ hexAdj i j →
    (∃ k, hexAdj i k ∧ hexAdj j k) ∨ i.val % 3 = j.val % 3 := by decide
theorem hex_reach : ∀ i : Fin 6, ∀ k : Fin 3, k.val ≠ i.val % 3 →
    ∃ j : Fin 6, hexAdj i j ∧ k.val = j.val % 3 := by decide
theorem hex_twin : ∀ i j : Fin 6, (∀ k, hexAdj i k ↔ hexAdj j k) → i = j := by decide
theorem hex_not_pair : ∀ i : Fin 6, ∀ k : Fin 3,
    ¬ (∀ j : Fin 6, hexAdj i j ↔ k.val = j.val % 3) := by decide

/-! ### Towers -/

section Tower
variable {M : Type u}

/-- The tower `T(L, p)`: hexagon `h_0..h_5` (`inl`), lights (`inr`) carrying the graph `L`, and
each light `m` joined to `h_{p(m)}` and `h_{p(m)+3}`. -/
def tower (L : SimpleGraph M) (p : M → Fin 3) : SimpleGraph (Fin 6 ⊕ M) where
  Adj x y := match x, y with
    | inl i, inl j => hexAdj i j
    | inl i, inr m => (p m).val = i.val % 3
    | inr m, inl i => (p m).val = i.val % 3
    | inr m, inr m' => L.Adj m m'
  symm := ⟨by
    rintro (i | m) (j | m') h
    · exact hexAdj_symm i j h
    · exact h
    · exact h
    · exact L.adj_symm h⟩
  loopless := ⟨by
    rintro (i | m) h
    · exact hexAdj_irrefl i h
    · exact L.loopless.irrefl _ h⟩

variable (L : SimpleGraph M) (p : M → Fin 3)

@[simp] theorem tower_ll (i j : Fin 6) : (tower L p).Adj (inl i) (inl j) ↔ hexAdj i j := Iff.rfl
@[simp] theorem tower_lr (i : Fin 6) (m : M) :
    (tower L p).Adj (inl i) (inr m) ↔ (p m).val = i.val % 3 := Iff.rfl
@[simp] theorem tower_rl (i : Fin 6) (m : M) :
    (tower L p).Adj (inr m) (inl i) ↔ (p m).val = i.val % 3 := Iff.rfl
@[simp] theorem tower_rr (m m' : M) : (tower L p).Adj (inr m) (inr m') ↔ L.Adj m m' := Iff.rfl

/-- Tower datum, (T1)–(T4) of §1.1. -/
structure IsTowerDatum : Prop where
  /-- (T1) `L` is triangle-free -/
  triFree : TriFree L
  /-- (T1) `p` is a proper colouring of `L` -/
  proper : ∀ m m', L.Adj m m' → p m ≠ p m'
  /-- (T2) `p` is onto -/
  onto : Function.Surjective p
  /-- (T3) non-adjacent lights with different `p` have a common neighbour in `L` -/
  t3 : ∀ m m', ¬ L.Adj m m' → p m ≠ p m' → ∃ x, L.Adj m x ∧ L.Adj m' x
  /-- (T4) no two lights with the same `p` have the same neighbourhood in `L` -/
  t4 : ∀ m m', p m = p m' → (∀ x, L.Adj m x ↔ L.Adj m' x) → m = m'

variable {L p}

theorem tower_triFree (hd : IsTowerDatum L p) : TriFree (tower L p) := by
  rintro (i | m) (j | m') (k | m'') h1 h2 h3
  · exact hex_triFree i j k h1 h2 h3
  · exact hex_adj_mod i j h1 (by rw [← (show (p m'').val = i.val % 3 from h3),
      ← (show (p m'').val = j.val % 3 from h2)])
  · exact hex_adj_mod i k h3 (by rw [← (show (p m').val = i.val % 3 from h1),
      ← (show (p m').val = k.val % 3 from h2)])
  · exact hd.proper m' m'' h2 (Fin.ext ((show (p m').val = i.val % 3 from h1).trans
      (show (p m'').val = i.val % 3 from h3).symm))
  · exact hex_adj_mod j k h2 (by rw [← (show (p m).val = j.val % 3 from h1),
      ← (show (p m).val = k.val % 3 from h3)])
  · exact hd.proper m m'' h3 (Fin.ext ((show (p m).val = j.val % 3 from h1).trans
      (show (p m'').val = j.val % 3 from h2).symm))
  · exact hd.proper m m' h1 (Fin.ext ((show (p m).val = k.val % 3 from h3).trans
      (show (p m').val = k.val % 3 from h2).symm))
  · exact hd.triFree m m' m'' h1 h2 h3

theorem tower_commonNbr (hd : IsTowerDatum L p) : CommonNbr (tower L p) := by
  rintro (i | m) (j | m') hne hna
  · rcases hex_common i j (fun e => hne (e ▸ rfl)) hna with ⟨k, h1, h2⟩ | h
    · exact ⟨inl k, h1, h2⟩
    · obtain ⟨m, hm⟩ := hd.onto ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩
      refine ⟨inr m, ?_, ?_⟩
      · show (p m).val = i.val % 3
        rw [hm]
      · show (p m).val = j.val % 3
        rw [hm, ← h]
  · obtain ⟨k, h1, h2⟩ := hex_reach i (p m') hna
    exact ⟨inl k, h1, h2⟩
  · obtain ⟨k, h1, h2⟩ := hex_reach j (p m) hna
    exact ⟨inl k, h2, h1⟩
  · by_cases e : p m = p m'
    · refine ⟨inl ⟨(p m).val, by have := (p m).2; omega⟩, ?_, ?_⟩
      · show (p m).val = (p m).val % 3
        exact (Nat.mod_eq_of_lt (p m).2).symm
      · show (p m').val = (p m).val % 3
        rw [e]; exact (Nat.mod_eq_of_lt (p m').2).symm
    · obtain ⟨x, h1, h2⟩ := hd.t3 m m' hna e
      exact ⟨inr x, h1, h2⟩

/-- Theorem B (3), first part. -/
theorem tower_isMTF (hd : IsTowerDatum L p) : IsMTF (tower L p) :=
  ⟨tower_triFree hd, tower_commonNbr hd⟩

/-- Theorem B (3): towers are twin-free. -/
theorem tower_twinFree (hd : IsTowerDatum L p) : TwinFree (tower L p) := by
  rintro (i | m) (j | m') ht
  · rw [hex_twin i j (fun k => ht (inl k))]
  · exact absurd (fun k => ht (inl k)) (hex_not_pair i (p m'))
  · exact absurd (fun k => (ht (inl k)).symm) (hex_not_pair j (p m))
  · have h1 := (ht (inl ⟨(p m).val, by have := (p m).2; omega⟩)).mp
      (show (p m).val = (p m).val % 3 from (Nat.mod_eq_of_lt (p m).2).symm)
    have h1' : (p m').val = (p m).val % 3 := h1
    rw [Nat.mod_eq_of_lt (p m).2] at h1'
    rw [hd.t4 m m' (Fin.ext h1'.symm) (fun x => ht (inr x))]

/-- Theorem B (3): towers are 3-colourable (`h_i ↦ i mod 3`, a light `m ↦ p m + 1`). -/
theorem tower_colorable (hd : IsTowerDatum L p) : (tower L p).Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => match x with
      | inl i => (⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)
      | inr m => p m + 1) ?_⟩
  rintro (i | m) (j | m') h
  · exact fun e => hex_adj_mod i j h (congrArg Fin.val e)
  · have h' : (p m').val = i.val % 3 := h
    intro e0
    have e : (⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = p m' + 1 := e0
    have : (⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = p m' := Fin.ext h'.symm
    rw [this] at e
    revert e
    generalize p m' = k
    revert k
    decide
  · have h' : (p m).val = j.val % 3 := h
    intro e0
    have e : p m + 1 = (⟨j.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) := e0
    have : (⟨j.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = p m := Fin.ext h'.symm
    rw [this] at e
    revert e
    generalize p m = k
    revert k
    decide
  · exact fun e => hd.proper m m' h (add_right_cancel e)

/-- Towers are not bipartite: `h_0 h_1 h_2 h_3 m` is a 5-cycle for a light `m` with `p m = 0`. -/
theorem tower_not_colorable_two (hd : IsTowerDatum L p) : ¬ (tower L p).Colorable 2 := by
  rintro ⟨C⟩
  obtain ⟨m, hm⟩ := hd.onto 0
  have a01 := C.valid (show (tower L p).Adj (inl 0) (inl 1) from (by decide : hexAdj 0 1))
  have a12 := C.valid (show (tower L p).Adj (inl 1) (inl 2) from (by decide : hexAdj 1 2))
  have a23 := C.valid (show (tower L p).Adj (inl 2) (inl 3) from (by decide : hexAdj 2 3))
  have a3m := C.valid (show (tower L p).Adj (inl 3) (inr m) by
    show (p m).val = (3 : Fin 6).val % 3
    rw [hm]; rfl)
  have a0m := C.valid (show (tower L p).Adj (inl 0) (inr m) by
    show (p m).val = (0 : Fin 6).val % 3
    rw [hm]; rfl)
  have v01 := Fin.val_ne_of_ne a01
  have v12 := Fin.val_ne_of_ne a12
  have v23 := Fin.val_ne_of_ne a23
  have v3m := Fin.val_ne_of_ne a3m
  have v0m := Fin.val_ne_of_ne a0m
  have b0 := (C (inl 0)).2
  have b1 := (C (inl 1)).2
  have b2 := (C (inl 2)).2
  have b3 := (C (inl 3)).2
  have bm := (C (inr m)).2
  omega

/-- Towers have chromatic number exactly 3. -/
theorem tower_chromaticNumber (hd : IsTowerDatum L p) : (tower L p).chromaticNumber = 3 := by
  have := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := tower L p) (n := 2)).mpr
    ⟨tower_colorable hd, tower_not_colorable_two hd⟩
  exact this.trans (by norm_num)

end Tower

/-! ### Weightings of towers -/

section TowerWeights
variable {M : Type u} [Fintype M]

open Classical in
/-- `μ_k`: total weight of the lights on the pair `{h_k, h_{k+3}}`. -/
noncomputable def muCls {K : Type*} [AddCommMonoid K] (p : M → Fin 3) (μ : M → K) (k : ℕ) : K :=
  ∑ m, if (p m).val = k then μ m else 0

theorem hex_sum {K : Type*} [AddCommMonoid K] (f : Fin 6 → K) (i : Fin 6)
    (inst : DecidablePred (hexAdj i)) :
    (∑ j, @ite _ (hexAdj i j) (inst j) (f j) 0) = f (i + 1) + f (i + 5) := by
  fin_cases i <;> simp [Fin.sum_univ_six, hexAdj] <;> abel

theorem pair_sum {K : Type*} [AddCommMonoid K] (f : Fin 6 → K) (k : Fin 3)
    (inst : DecidablePred fun j : Fin 6 => k.val = j.val % 3) :
    (∑ j : Fin 6, @ite _ (k.val = j.val % 3) (inst j) (f j) 0) =
      f ⟨k.val, by have := k.2; omega⟩ + f ⟨k.val + 3, by have := k.2; omega⟩ := by
  fin_cases k <;> simp [Fin.sum_univ_six]

variable {K : Type*} [Semiring K] (L : SimpleGraph M) (p : M → Fin 3)

theorem wdeg_tower_inl (w : Fin 6 ⊕ M → K) (i : Fin 6) :
    wdeg (tower L p) w (inl i) =
      w (inl (i + 1)) + w (inl (i + 5)) + muCls p (fun m => w (inr m)) (i.val % 3) := by
  unfold wdeg
  rw [Fintype.sum_sum_type]
  congr 1
  · exact hex_sum (fun j => w (inl j)) i _
  · unfold muCls
    refine sum_congr rfl fun m _ => ?_
    congr

theorem wdeg_tower_inr (w : Fin 6 ⊕ M → K) (m : M) :
    wdeg (tower L p) w (inr m) =
      w (inl ⟨(p m).val, by have := (p m).2; omega⟩) +
        w (inl ⟨(p m).val + 3, by have := (p m).2; omega⟩) + wdeg L (fun m => w (inr m)) m := by
  unfold wdeg
  rw [Fintype.sum_sum_type]
  congr 1
  exact pair_sum (fun j => w (inl j)) (p m) _

theorem sum_muCls (μ : M → K) : ∑ m, μ m = muCls p μ 0 + muCls p μ 1 + muCls p μ 2 := by
  unfold muCls
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  generalize p m = k
  fin_cases k <;> simp

/-- The hexagon is a frame of order 2 in every tower: every vertex has exactly two neighbours on
it (and, by construction, the two neighbours of a light are antipodal: a *strict* hexagon frame). -/
theorem tower_hexFrame : IsFrame (tower L p) 2 (fun x => match x with | inl _ => 1 | inr _ => 0) := by
  refine ⟨by simp [Fintype.sum_sum_type], ?_⟩
  rintro (i | m)
  · rw [wdeg_tower_inl]
    simp [muCls]
  · rw [wdeg_tower_inr]
    simp [wdeg]

end TowerWeights

section TowerPoints
variable {M : Type u} [Fintype M] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (L : SimpleGraph M) (p : M → Fin 3)

/-- Admissible weighting of the lights, (T5) and (T6) of §1.1 (with `λ = Σ μ`). -/
structure Admissible (μ : M → K) : Prop where
  pos : ∀ m, 0 < μ m
  /-- (T5) -/
  t5 : ∀ k, k < 3 → (∑ m, μ m) - 2 * muCls p μ k < 1 / 3
  /-- (T6) -/
  t6 : ∀ m, (∑ m, μ m) - 2 * muCls p μ (p m).val ≤ wdeg L μ m

/-- The forced hexagon weights of Theorem B (2): `w(h_k) = w(h_{k+3}) = μ_k + (1/3 − λ)/2`. -/
noncomputable def hexWeight (μ : M → K) (i : Fin 6) : K :=
  muCls p μ (i.val % 3) + (1 / 3 - ∑ m, μ m) / 2

variable {L p}

/-- Theorem B (2)/(3), weights: in a tower every point of `P` (zero weights allowed) has
weighted degree exactly `1/3` at all six hexagon vertices, and the hexagon weights are forced. -/
theorem tower_hex_forced {w : Fin 6 ⊕ M → K} (hw : InP (tower L p) w) :
    (∀ i, wdeg (tower L p) w (inl i) = 1 / 3) ∧
      ∀ i, w (inl i) = hexWeight p (fun m => w (inr m)) i := by
  obtain ⟨⟨-, hsum⟩, hdeg⟩ := hw
  rw [Fintype.sum_sum_type, Fin.sum_univ_six, sum_muCls p] at hsum
  have d0 := hdeg (inl 0); have d1 := hdeg (inl 1); have d2 := hdeg (inl 2)
  have d3 := hdeg (inl 3); have d4 := hdeg (inl 4); have d5 := hdeg (inl 5)
  have e0 := wdeg_tower_inl L p w 0; have e1 := wdeg_tower_inl L p w 1
  have e2 := wdeg_tower_inl L p w 2; have e3 := wdeg_tower_inl L p w 3
  have e4 := wdeg_tower_inl L p w 4; have e5 := wdeg_tower_inl L p w 5
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_mod, Nat.one_mod,
    Nat.mod_succ, zero_add, Fin.reduceAdd] at e0 e1 e2 e3 e4 e5
  have f3 : ((3 : Fin 6) : ℕ) % 3 = 0 := rfl
  have f4 : ((4 : Fin 6) : ℕ) % 3 = 1 := rfl
  have f5 : ((5 : Fin 6) : ℕ) % 3 = 2 := rfl
  have f2 : ((2 : Fin 6) : ℕ) % 3 = 2 := rfl
  have f1 : ((1 : Fin 6) : ℕ) % 3 = 1 := rfl
  have f0 : ((0 : Fin 6) : ℕ) % 3 = 0 := rfl
  rw [f3] at e3; rw [f4] at e4; rw [f5] at e5
  rw [e0] at d0; rw [e1] at d1; rw [e2] at d2; rw [e3] at d3; rw [e4] at d4; rw [e5] at d5
  constructor
  · intro i
    fin_cases i
    · show wdeg (tower L p) w (inl 0) = 1 / 3
      rw [e0]; linarith
    · show wdeg (tower L p) w (inl 1) = 1 / 3
      rw [e1]; linarith
    · show wdeg (tower L p) w (inl 2) = 1 / 3
      rw [e2]; linarith
    · show wdeg (tower L p) w (inl 3) = 1 / 3
      rw [e3]; linarith
    · show wdeg (tower L p) w (inl 4) = 1 / 3
      rw [e4]; linarith
    · show wdeg (tower L p) w (inl 5) = 1 / 3
      rw [e5]; linarith
  · intro i
    unfold hexWeight
    rw [sum_muCls p]
    fin_cases i
    · show w (inl 0) = muCls p _ (((0 : Fin 6) : ℕ) % 3) + _
      rw [f0]; linarith
    · show w (inl 1) = muCls p _ (((1 : Fin 6) : ℕ) % 3) + _
      rw [f1]; linarith
    · show w (inl 2) = muCls p _ (((2 : Fin 6) : ℕ) % 3) + _
      rw [f2]; linarith
    · show w (inl 3) = muCls p _ (((3 : Fin 6) : ℕ) % 3) + _
      rw [f3]; linarith
    · show w (inl 4) = muCls p _ (((4 : Fin 6) : ℕ) % 3) + _
      rw [f4]; linarith
    · show w (inl 5) = muCls p _ (((5 : Fin 6) : ℕ) % 3) + _
      rw [f5]; linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem hexWeight_lo (μ : M → K) (k : Fin 3) :
    hexWeight p μ ⟨k.val, by have := k.2; omega⟩ = muCls p μ k.val + (1 / 3 - ∑ m, μ m) / 2 := by
  unfold hexWeight
  simp [Nat.mod_eq_of_lt k.2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem hexWeight_hi (μ : M → K) (k : Fin 3) :
    hexWeight p μ ⟨k.val + 3, by have := k.2; omega⟩ =
      muCls p μ k.val + (1 / 3 - ∑ m, μ m) / 2 := by
  unfold hexWeight
  simp [Nat.mod_eq_of_lt k.2]

/-- **Theorem B (3), weights.**  The positive points of `P_{T(L,p)}` are exactly: an admissible
weighting `μ` of the lights, together with the weights `μ_k + (1/3 − λ)/2` on `h_k, h_{k+3}`.
(No hypothesis on `(L, p)` is needed for this.) -/
theorem tower_posPoint_iff (w : Fin 6 ⊕ M → K) :
    PosPoint (tower L p) w ↔
      Admissible L p (fun m => w (inr m)) ∧ ∀ i, w (inl i) = hexWeight p (fun m => w (inr m)) i := by
  constructor
  · intro hw
    have hP : InP (tower L p) w := ⟨⟨fun v => (hw.1 v).le, hw.2.1⟩, hw.2.2⟩
    have hf := (tower_hex_forced hP).2
    refine ⟨⟨fun m => hw.1 (inr m), ?_, ?_⟩, hf⟩
    · intro k hk
      have h1 := hw.1 (inl ⟨k, by omega⟩)
      rw [hf] at h1
      have h2 := hexWeight_lo (p := p) (fun m => w (inr m)) ⟨k, hk⟩
      simp only at h2
      rw [h2] at h1
      linarith
    · intro m
      have h1 := hw.2.2 (inr m)
      rw [wdeg_tower_inr, hf, hf, hexWeight_lo, hexWeight_hi] at h1
      linarith
  · rintro ⟨had, hf⟩
    have hlam := sum_muCls p (fun m => w (inr m))
    have t0 := had.t5 0 (by norm_num)
    have t1 := had.t5 1 (by norm_num)
    have t2 := had.t5 2 (by norm_num)
    have g0 : w (inl 0) = muCls p (fun m => w (inr m)) 0 + (1 / 3 - ∑ m, w (inr m)) / 2 := hf 0
    have g1 : w (inl 1) = muCls p (fun m => w (inr m)) 1 + (1 / 3 - ∑ m, w (inr m)) / 2 := hf 1
    have g2 : w (inl 2) = muCls p (fun m => w (inr m)) 2 + (1 / 3 - ∑ m, w (inr m)) / 2 := hf 2
    have g3 : w (inl 3) = muCls p (fun m => w (inr m)) 0 + (1 / 3 - ∑ m, w (inr m)) / 2 := hf 3
    have g4 : w (inl 4) = muCls p (fun m => w (inr m)) 1 + (1 / 3 - ∑ m, w (inr m)) / 2 := hf 4
    have g5 : w (inl 5) = muCls p (fun m => w (inr m)) 2 + (1 / 3 - ∑ m, w (inr m)) / 2 := hf 5
    have e0 := wdeg_tower_inl L p w 0; have e1 := wdeg_tower_inl L p w 1
    have e2 := wdeg_tower_inl L p w 2; have e3 := wdeg_tower_inl L p w 3
    have e4 := wdeg_tower_inl L p w 4; have e5 := wdeg_tower_inl L p w 5
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_mod, Nat.one_mod,
      Nat.mod_succ, zero_add, Fin.reduceAdd] at e0 e1 e2 e3 e4 e5
    have f3 : ((3 : Fin 6) : ℕ) % 3 = 0 := rfl
    have f4 : ((4 : Fin 6) : ℕ) % 3 = 1 := rfl
    have f5 : ((5 : Fin 6) : ℕ) % 3 = 2 := rfl
    rw [f3] at e3; rw [f4] at e4; rw [f5] at e5
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | m)
      · fin_cases i
        · show 0 < w (inl 0)
          linarith
        · show 0 < w (inl 1)
          linarith
        · show 0 < w (inl 2)
          linarith
        · show 0 < w (inl 3)
          linarith
        · show 0 < w (inl 4)
          linarith
        · show 0 < w (inl 5)
          linarith
      · exact had.pos m
    · rw [Fintype.sum_sum_type, Fin.sum_univ_six]
      linarith
    · rintro (i | m)
      · fin_cases i
        · show 1 / 3 ≤ wdeg (tower L p) w (inl 0)
          rw [e0]; linarith
        · show 1 / 3 ≤ wdeg (tower L p) w (inl 1)
          rw [e1]; linarith
        · show 1 / 3 ≤ wdeg (tower L p) w (inl 2)
          rw [e2]; linarith
        · show 1 / 3 ≤ wdeg (tower L p) w (inl 3)
          rw [e3]; linarith
        · show 1 / 3 ≤ wdeg (tower L p) w (inl 4)
          rw [e4]; linarith
        · show 1 / 3 ≤ wdeg (tower L p) w (inl 5)
          rw [e5]; linarith
      · rw [wdeg_tower_inr, hf, hf, hexWeight_lo, hexWeight_hi]
        have := had.t6 m
        linarith

/-- The canonical weighting of a tower built from a weighting `μ` of the lights. -/
noncomputable def towerWeight (p : M → Fin 3) (μ : M → K) : Fin 6 ⊕ M → K
  | inl i => hexWeight p μ i
  | inr m => μ m

/-- Converse direction of Theorem B in one statement: for a tower datum `(L, p)` and an admissible
`μ`, the tower is twin-free, MTF, has `χ = 3`, the weighting `towerWeight p μ` is a positive point
of `P`, and every point of `P` has weighted degree exactly `1/3` on the hexagon (so the minimum
weighted degree is exactly `1/3` for every point of `P`: `t* = 1/3`). -/
theorem strict_tower_converse (hd : IsTowerDatum L p) {μ : M → K} (hμ : Admissible L p μ) :
    TwinFree (tower L p) ∧ IsMTF (tower L p) ∧ (tower L p).chromaticNumber = 3 ∧
      PosPoint (tower L p) (towerWeight p μ) ∧
      ∀ w : Fin 6 ⊕ M → K, InP (tower L p) w → ∀ i, wdeg (tower L p) w (inl i) = 1 / 3 :=
  ⟨tower_twinFree hd, tower_isMTF hd, tower_chromaticNumber hd,
    (tower_posPoint_iff (towerWeight p μ)).mpr ⟨hμ, fun _ => rfl⟩,
    fun _ hw => (tower_hex_forced hw).1⟩

end TowerPoints

/-- A **strict tower** (§1.1): a graph isomorphic to `T(L, p)` for a tower datum `(L, p)` that has
an admissible (rational) weighting. -/
def IsStrictTower {V : Type u} (H : SimpleGraph V) : Prop :=
  ∃ (M : Type u) (_ : Fintype M) (L : SimpleGraph M) (p : M → Fin 3),
    IsTowerDatum L p ∧ (∃ μ : M → ℚ, Admissible L p μ) ∧ Nonempty (H ≃g tower L p)

end ZoomN3
