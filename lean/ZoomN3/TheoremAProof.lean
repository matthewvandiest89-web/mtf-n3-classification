/-
Paper §8: assembly of Theorem A.

`CorollaryT` is Corollary T of the paper (§7; the only place where the direction
"D_4 ⇒ Vega" of [LPR, Theorem 1.2] enters), stated as a `Prop`.  Proved here:

* `theoremA_of_corollaryT : CorollaryT → TheoremA_all` — all of Theorem A ((i) ⇔ (ii), (a)–(d));
* `corollaryT_of_LPR : LPR_Theorem_1_2 → CorollaryT`, hence `theoremA : TheoremA` (the statement
  of `TheoremA.lean`, with [LPR, Theorem 1.2] as hypothesis) is proved without `sorry`;
* `G15_not_AV` (Corollary D) from Theorem A (a).

`CorollaryT` itself is proved without `sorry` (and without [LPR]) in `VegaFinal.lean`
(`corollaryT`, from Theorem M and the attachment claims A29–A43), giving `theoremA_full :
TheoremA_all`; the complete form with (a⁺)–(c⁺) is `theoremA_complete` in `TheoremAComplete.lean`.
-/
import ZoomN3.ThreeColourable
import ZoomN3.Theorem87
import ZoomN3.Vega4
import ZoomN3.Vega5
import ZoomN3.FamiliesAll2
import ZoomN3.CertsSporadic
import ZoomN3.CertsX16
import ZoomN3.Andrasfai

set_option linter.deprecated false

namespace ZoomN3

open Finset

/-! ### Transport along isomorphisms -/

section Iso
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}

omit [Fintype V] [Fintype W] in
theorem IsMTF.of_iso (e : G ≃g G') (h : IsMTF G') : IsMTF G := by
  refine ⟨fun a b c h1 h2 h3 => h.1 (e a) (e b) (e c) (e.map_rel_iff.mpr h1)
    (e.map_rel_iff.mpr h2) (e.map_rel_iff.mpr h3), fun a b hne hna => ?_⟩
  obtain ⟨z, h1, h2⟩ := h.2 (e a) (e b) (fun e' => hne (e.injective e'))
    (fun h' => hna (e.map_rel_iff.mp h'))
  exact ⟨e.symm z, e.map_rel_iff.mp (by simpa using h1), e.map_rel_iff.mp (by simpa using h2)⟩

omit [Fintype V] [Fintype W] in
theorem TwinFree.of_iso (e : G ≃g G') (h : TwinFree G') : TwinFree G := by
  intro x y hxy
  refine e.injective (h _ _ fun z => ?_)
  have := hxy (e.symm z)
  rw [← e.map_rel_iff, ← e.map_rel_iff] at this
  simpa using this

theorem sum_iso {K : Type} [AddCommMonoid K] (e : G ≃g G') (m : W → K) :
    ∑ u, m (e u) = ∑ u, m u := Equiv.sum_comp e.toEquiv m

theorem IsAbove.of_iso (e : G ≃g G') (h : IsAbove G') : IsAbove G := by
  obtain ⟨m, hm, hab⟩ := h
  refine ⟨fun u => m (e u), fun v => hm _, fun v => ?_⟩
  show ∑ u, m (e u) < 3 * wdeg G (fun u => m (e u)) v
  rw [wdeg_iso e m v, sum_iso e m]
  exact hab _

theorem IsBoundary4.of_iso (e : G ≃g G') (h : IsBoundary4 G') : IsBoundary4 G := by
  obtain ⟨hm, ht, hc, ⟨w, hw⟩, hb⟩ := h
  refine ⟨hm.of_iso e, ht.of_iso e, (chromaticNumber_iso e).trans hc, ⟨_, posPoint_iso e hw⟩,
    fun w hw => ?_⟩
  have hw' : InP G' (fun u => w (e.symm u)) := by
    refine ⟨⟨fun v => hw.1.1 _, ?_⟩, fun v => ?_⟩
    · rw [sum_iso e.symm w]; exact hw.1.2
    · rw [wdeg_iso e.symm w v]; exact hw.2 _
  obtain ⟨v, hv⟩ := hb _ hw'
  refine ⟨e.symm v, ?_⟩
  have := wdeg_iso e (fun u => w (e.symm u)) (e.symm v)
  simp only [RelIso.symm_apply_apply, RelIso.apply_symm_apply] at this
  rw [this]; exact hv

/-- every admissible positive multiplicity vector is tight at some vertex -/
def AllTight (G : SimpleGraph V) : Prop :=
  ∀ m : V → ℕ, (∀ v, 0 < m v) → IntAdmissible G m → ∃ v, ∑ u, m u = 3 * wdeg G m v

theorem AllTight.of_iso (e : G ≃g G') (h : AllTight G') : AllTight G := by
  intro m hm hadm
  have hadm' : IntAdmissible G' (fun u => m (e.symm u)) := fun v => by
    rw [sum_iso e.symm m, wdeg_iso e.symm m v]; exact hadm _
  obtain ⟨v, hv⟩ := h _ (fun v => hm _) hadm'
  refine ⟨e.symm v, ?_⟩
  rw [sum_iso e.symm m] at hv
  have := wdeg_iso e.symm m v
  rw [hv, ← this]

end Iso

/-! ### From a positive rational point to positive integer weights -/

theorem int_of_posPoint {V : Type} [Fintype V] (G : SimpleGraph V) {w : V → ℚ}
    (hw : PosPoint G w) : ∃ m : V → ℕ, (∀ v, 0 < m v) ∧ IntAdmissible G m := by
  classical
  set N : ℕ := ∏ v, (w v).den with hN
  have hNpos : 0 < N := Finset.prod_pos fun v _ => (w v).den_pos
  have hdvd : ∀ v, (w v).den ∣ N := fun v => Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
  have hnum : ∀ v, 0 < (w v).num := fun v => Rat.num_pos.mpr (hw.1 v)
  let m : V → ℕ := fun v => (w v).num.toNat * (N / (w v).den)
  have hm : ∀ v, (m v : ℚ) = w v * N := by
    intro v
    obtain ⟨c, hc⟩ := hdvd v
    have hd : (w v).den ≠ 0 := (w v).den_nz
    have hq : N / (w v).den = c := by rw [hc]; exact Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hd)
    have e1 : (((w v).num.toNat : ℕ) : ℚ) = ((w v).num : ℚ) := by
      have := Int.toNat_of_nonneg (hnum v).le
      exact_mod_cast congrArg (Int.cast : ℤ → ℚ) this
    show (((w v).num.toNat * (N / (w v).den) : ℕ) : ℚ) = _
    rw [hq, Nat.cast_mul, e1, hc, Nat.cast_mul, ← Rat.mul_den_eq_num (w v)]
    ring
  refine ⟨m, fun v => ?_, fun v => ?_⟩
  · have : (0 : ℚ) < m v := by rw [hm]; exact mul_pos (hw.1 v) (by exact_mod_cast hNpos)
    exact_mod_cast this
  · have h1 : ((∑ u, m u : ℕ) : ℚ) = N := by
      push_cast; simp only [hm, ← Finset.sum_mul, hw.2.1, one_mul]
    have h2 : ((wdeg G m v : ℕ) : ℚ) = wdeg G w v * N := by
      rw [wdeg_natCast]; simp only [hm, wdeg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> simp
    have h3 := hw.2.2 v
    have : ((∑ u, m u : ℕ) : ℚ) ≤ ((3 * wdeg G m v : ℕ) : ℚ) := by
      rw [Nat.cast_mul, h1, h2]
      have h0 : (0 : ℚ) ≤ N := by positivity
      have := mul_le_mul_of_nonneg_right h3 h0
      push_cast
      linarith
    exact_mod_cast this

/-! ### Chromatic number -/

section Chi
variable {V : Type} {H : SimpleGraph V}

theorem not_col3_of_chi4 (h : H.chromaticNumber = 4) : ¬ H.Colorable 3 := fun hc => by
  have := hc.chromaticNumber_le
  rw [h] at this
  exact absurd this (by decide)

theorem four_le_chi_iff : 4 ≤ H.chromaticNumber ↔ ¬ H.Colorable 3 := by
  constructor
  · intro h hc
    have := hc.chromaticNumber_le
    exact absurd (h.trans this) (by decide)
  · intro h
    by_contra h'
    apply h
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
    have h4 : H.chromaticNumber < (3 : ℕ∞) + 1 := not_le.mp h'
    exact (ENat.lt_add_one_iff (by decide)).mp h4

theorem col3_of_chi3 (h : H.chromaticNumber = 3) : H.Colorable 3 := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h]; rfl

/-- a graph with `χ ≥ 2` has two distinct vertices -/
theorem nontrivial_of_chi {n : ℕ} (hn : 2 ≤ n) (h : H.chromaticNumber = n) : Nontrivial V := by
  by_contra hs
  rw [not_nontrivial_iff_subsingleton] at hs
  have := SimpleGraph.chromaticNumber_le_one_of_subsingleton H
  rw [h] at this
  have : n ≤ 1 := by exact_mod_cast this
  omega

end Chi

/-! ### What each class provides -/

section Classes
variable {W : Type} [Fintype W] {H : SimpleGraph W}

theorem ClsA.props (h : ClsA H) : IsMTF H ∧ TwinFree H ∧ IsAbove H ∧ H.Colorable 3 ∧
    (H.chromaticNumber = 2 ∨ H.chromaticNumber = 3) := by
  obtain ⟨k, hk, ⟨e⟩⟩ := h
  refine ⟨(andrasfai_isMTF k hk).of_iso e, (andrasfai_twinFree k hk).of_iso e,
    (andrasfai_isAbove k hk).of_iso e, SimpleGraph.Colorable.of_hom e.toHom (andrasfai_colorable k hk), ?_⟩
  rw [chromaticNumber_iso e]
  rcases Nat.lt_or_ge k 2 with h1 | h1
  · obtain rfl : k = 1 := by omega
    exact Or.inl andrasfai_one_chromaticNumber
  · exact Or.inr (andrasfai_chromaticNumber k h1)

theorem ClsV.props (h : ClsV H) : IsMTF H ∧ TwinFree H ∧ IsAbove H ∧ H.chromaticNumber = 4 := by
  obtain ⟨i, μ, ν, hi, ⟨e⟩⟩ := h
  exact ⟨(vega_isMTF i μ ν hi).of_iso e, (vega_twinFree i μ ν hi).of_iso e,
    (vega_isAbove i μ ν hi).of_iso e, (chromaticNumber_iso e).trans (vega_chromaticNumber i μ ν hi)⟩

theorem ClsT.props (h : ClsT H) : IsMTF H ∧ TwinFree H ∧ AllTight H ∧
    (∃ w : W → ℚ, PosPoint H w) ∧ H.chromaticNumber = 3 := by
  have hT := h
  obtain ⟨M, _, L, p, hd, ⟨μ, hμ⟩, ⟨e⟩⟩ := h
  obtain ⟨h1, h2, h3, h4, -⟩ := strict_tower_converse hd hμ
  exact ⟨h2.of_iso e, h1.of_iso e, fun m hm hadm => hT.tight hm hadm, ⟨_, posPoint_iso e h4⟩,
    (chromaticNumber_iso e).trans h3⟩

theorem ClsSFX.boundary (h : ClsS H ∨ ClsF H ∨ ClsX H) : IsBoundary4 H := by
  rcases h with h | ⟨r, hr, h | h⟩ | h
  · rcases h with h | h | h | h | h | h <;> obtain ⟨e⟩ := h
    · exact L1_boundary4.of_iso e
    · exact L2_boundary4.of_iso e
    · exact L3_boundary4.of_iso e
    · exact L4_boundary4.of_iso e
    · exact L5_boundary4.of_iso e
    · exact L6_boundary4.of_iso e
  · obtain ⟨e⟩ := h; exact (F0120_boundary4 r hr).of_iso e
  · obtain ⟨e⟩ := h; exact (F01201_boundary4 r hr).of_iso e
  · obtain ⟨e⟩ := h; exact X16_boundary4.of_iso e

theorem IsBoundary4.allTight (h : IsBoundary4 H) : AllTight H := fun _ hm hadm => h.tight hm hadm

theorem not_above_tight (h1 : IsAbove H) (h2 : AllTight H) : False := by
  obtain ⟨m, hm, hab⟩ := h1
  obtain ⟨v, hv⟩ := h2 m hm (fun v => (hab v).le)
  have := hab v
  omega

/-- every listed graph: MTF, twin-free, at least two vertices, a positive rational point -/
theorem IsListed.props (h : IsListed H) : IsMTF H ∧ TwinFree H ∧ Nontrivial W ∧
    ∃ w : W → ℚ, PosPoint H w := by
  have habove : IsAbove H → Nontrivial W → ∃ w : W → ℚ, PosPoint H w := fun ⟨m, hm, hab⟩ _ =>
    ⟨_, posPoint_of_int H m hm fun v => (hab v).le⟩
  rcases h with h | h | h | h
  · obtain ⟨h1, h2, h3, -, h5⟩ := h.props
    have hn : Nontrivial W := by
      rcases h5 with h5 | h5
      · exact nontrivial_of_chi (by norm_num) h5
      · exact nontrivial_of_chi (by norm_num) h5
    exact ⟨h1, h2, hn, habove h3 hn⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.props
    have hn : Nontrivial W := nontrivial_of_chi (by norm_num) h4
    exact ⟨h1, h2, hn, habove h3 hn⟩
  · obtain ⟨h1, h2, -, h4, h5⟩ := h.props
    exact ⟨h1, h2, nontrivial_of_chi (by norm_num) h5, h4⟩
  · have hb := ClsSFX.boundary h
    exact ⟨hb.mtf, hb.twinFree, nontrivial_of_chi (by norm_num) hb.chi, hb.pos⟩

end Classes

/-! ### Non-isomorphism by degree counts -/

section DegCount

/-- number of vertices of degree `d` in `bgraph n b` -/
def degCnt (n : ℕ) (b : ℕ → ℕ → Bool) (d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun v : Fin n => nbrSum n (symB b) (fun _ => 1) v.val = d).card

theorem degCnt_iso {n n' : ℕ} {b b' : ℕ → ℕ → Bool} (e : bgraph n b ≃g bgraph n' b') (d : ℕ) :
    degCnt n b d = degCnt n' b' d := by
  unfold degCnt
  refine Finset.card_equiv e.toEquiv fun v => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := wdeg_bgraph_nat (b := b) (fun _ => 1) v
  have h2 := wdeg_bgraph_nat (b := b') (fun _ => 1) (e v)
  have h3 := wdeg_iso e (fun _ => (1 : ℕ)) v
  show _ ↔ nbrSum n' (symB b') (fun _ => 1) (e v).val = d
  rw [← h1, ← h2, ← h3]

theorem not_iso_of_degCnt {n n' : ℕ} {b b' : ℕ → ℕ → Bool} (d : ℕ)
    (h : degCnt n b d ≠ degCnt n' b' d) : IsEmpty (bgraph n b ≃g bgraph n' b') :=
  ⟨fun e => h (degCnt_iso e d)⟩

theorem degCnt_L2 : degCnt (fwVerts (0, 0, 1) L2w).length (fwB (0, 0, 1) L2w) 4 = 4 := by decide +kernel
theorem degCnt_L3 : degCnt (fwVerts (0, 0, 1) L3w).length (fwB (0, 0, 1) L3w) 4 = 8 := by decide +kernel
theorem degCnt_F01201_1 : degCnt (fwVerts (0, 0, 1) (F01201w 1)).length (fwB (0, 0, 1) (F01201w 1)) 4 = 6 := by decide +kernel
theorem degCnt_L5 : degCnt (fwVerts (0, 0, 1) L5w).length (fwB (0, 0, 1) L5w) 5 = 8 := by decide +kernel
theorem degCnt_L6 : degCnt (fwVerts (0, 1, 1) L6w).length (fwB (0, 1, 1) L6w) 5 = 8 := by decide +kernel
theorem degCnt_X16 : degCnt 16 x16B 5 = 12 := by decide +kernel
theorem degCnt_F0120_2 : degCnt (fwVerts (0, 0, 2) (F0120w 2)).length (fwB (0, 0, 2) (F0120w 2)) 5 = 9 := by decide +kernel

end DegCount

/-! ### The classes (S), (F), (X) are pairwise disjoint -/

section SFX

theorem card_eq_of_iso {n n' : ℕ} {G : SimpleGraph (Fin n)} {G' : SimpleGraph (Fin n')}
    (e : G ≃g G') : n = n' := by
  simpa using Fintype.card_congr e.toEquiv

theorem L1_len : (fwVerts (0, 0, 1) L1w).length = 12 := by decide
theorem L2_len : (fwVerts (0, 0, 1) L2w).length = 14 := by decide
theorem L3_len : (fwVerts (0, 0, 1) L3w).length = 14 := by decide
theorem L4_len : (fwVerts (0, 0, 1) L4w).length = 15 := by decide
theorem L5_len : (fwVerts (0, 0, 1) L5w).length = 16 := by decide
theorem L6_len : (fwVerts (0, 1, 1) L6w).length = 16 := by decide

theorem L2_not_F01201 : IsEmpty (L2 ≃g F01201 1) :=
  not_iso_of_degCnt 4 (by rw [degCnt_L2, degCnt_F01201_1]; decide)
theorem L3_not_F01201 : IsEmpty (L3 ≃g F01201 1) :=
  not_iso_of_degCnt 4 (by rw [degCnt_L3, degCnt_F01201_1]; decide)
theorem L5_not_F0120 : IsEmpty (L5 ≃g F0120 2) :=
  not_iso_of_degCnt 5 (by rw [degCnt_L5, degCnt_F0120_2]; decide)
theorem L6_not_F0120 : IsEmpty (L6 ≃g F0120 2) :=
  not_iso_of_degCnt 5 (by rw [degCnt_L6, degCnt_F0120_2]; decide)
theorem L5_not_X16 : IsEmpty (L5 ≃g X16) :=
  not_iso_of_degCnt 5 (by rw [degCnt_L5, degCnt_X16]; decide)
theorem L6_not_X16 : IsEmpty (L6 ≃g X16) :=
  not_iso_of_degCnt 5 (by rw [degCnt_L6, degCnt_X16]; decide)
theorem X16_not_F0120 : IsEmpty (X16 ≃g F0120 2) :=
  not_iso_of_degCnt 5 (by rw [degCnt_X16, degCnt_F0120_2]; decide)

variable {W : Type} {H : SimpleGraph W}

theorem not_S_and_F : ¬ (ClsS H ∧ ClsF H) := by
  rintro ⟨hS, r, hr, hF⟩
  have h0 := F0120_card r
  have h1 := F01201_card r
  rcases hF with hf | hf <;> obtain ⟨f⟩ := hf <;>
  rcases hS with h | h | h | h | h | h <;> obtain ⟨e⟩ := h <;>
  have hc := card_eq_of_iso (e.symm.trans f)
  · rw [L1_len] at hc; omega
  · rw [L2_len] at hc; omega
  · rw [L3_len] at hc; omega
  · rw [L4_len] at hc; omega
  · obtain rfl : r = 2 := by rw [L5_len] at hc; omega
    exact L5_not_F0120.false (e.symm.trans f)
  · obtain rfl : r = 2 := by rw [L6_len] at hc; omega
    exact L6_not_F0120.false (e.symm.trans f)
  · rw [L1_len] at hc; omega
  · obtain rfl : r = 1 := by rw [L2_len] at hc; omega
    exact L2_not_F01201.false (e.symm.trans f)
  · obtain rfl : r = 1 := by rw [L3_len] at hc; omega
    exact L3_not_F01201.false (e.symm.trans f)
  · rw [L4_len] at hc; omega
  · rw [L5_len] at hc; omega
  · rw [L6_len] at hc; omega

theorem not_S_and_X : ¬ (ClsS H ∧ ClsX H) := by
  rintro ⟨hS, hX⟩
  obtain ⟨f⟩ := hX
  rcases hS with h | h | h | h | h | h <;> obtain ⟨e⟩ := h <;>
  have hc := card_eq_of_iso (e.symm.trans f)
  · rw [L1_len] at hc; omega
  · rw [L2_len] at hc; omega
  · rw [L3_len] at hc; omega
  · rw [L4_len] at hc; omega
  · exact L5_not_X16.false (e.symm.trans f)
  · exact L6_not_X16.false (e.symm.trans f)

theorem not_F_and_X : ¬ (ClsF H ∧ ClsX H) := by
  rintro ⟨⟨r, hr, hF⟩, hX⟩
  obtain ⟨e⟩ := hX
  have h0 := F0120_card r
  have h1 := F01201_card r
  rcases hF with hf | hf <;> obtain ⟨f⟩ := hf <;> have hc := card_eq_of_iso (e.symm.trans f)
  · obtain rfl : r = 2 := by omega
    exact X16_not_F0120.false (e.symm.trans f)
  · omega

end SFX

/-! ### Corollary (T) and the classification of twin quotients -/

/-- **Corollary (T)** (paper, Corollary T, §7): a twin-free maximal triangle-free graph with at
least two vertices, `χ ≥ 4` and property `D_4` is a Vega graph. -/
def CorollaryT : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V), TwinFree H → IsMTF H → 2 ≤ Fintype.card V →
    4 ≤ H.chromaticNumber → PropD H 4 → ClsV H

/-- The (i) ⇒ (ii) core: a twin-free MTF graph on `≥ 2` vertices with a positive rational point
of `P_H` is listed (paper §8, Steps 1 and 2). -/
theorem listed_of_normalForm (hT : CorollaryT) {W : Type} [Fintype W] (H : SimpleGraph W)
    (hW : 2 ≤ Fintype.card W) (htw : TwinFree H) (hm : IsMTF H) {w : W → ℚ}
    (hw : PosPoint H w) : IsListed H := by
  by_cases hcol : H.Colorable 3
  · rcases theoremB_forward W H hW htw hm hcol hw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · have h4 : 4 ≤ H.chromaticNumber := four_le_chi_iff.mpr hcol
    by_cases hD : PropD H 4
    · exact Or.inr (Or.inl (hT W H htw hm hW h4 hD))
    · have hf := (not_propD_iff_nearFrame H 4).mp hD
      rcases theoremC H ⟨htw, hm, w, hw⟩ hf with h | h | h | h
      · exact absurd (col3_of_chi3 (ClsT.chi h)) hcol
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

open Classical in
/-- Lemma 3.1 (paper Lemma 2.1) in the form used in paper §8: `G` (MTF, `δ ≥ n/3`, `n ≥ 2`) is
the blow-up of its twin quotient `H` (twin-free, MTF, `≥ 2` vertices) by an admissible `m ≥ 1`. -/
theorem twinQuotient_data (V : Type) [Fintype V] (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V)
    (hG : CondI G) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (m : W → ℕ), TwinFree H ∧ IsMTF H ∧
      2 ≤ Fintype.card W ∧ (∀ v, 0 < m v) ∧ IntAdmissible H m ∧ Nonempty (G ≃g blowup H m) := by
  let W := Quotient (twinSetoid G)
  let φ : V → W := Quotient.mk _
  let H : SimpleGraph W := twinQuotient G
  have hφ : ∀ x y, G.Adj x y ↔ H.Adj (φ x) (φ y) := fun _ _ => Iff.rfl
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x0⟩ : Nonempty V := inferInstance
  obtain ⟨y0, hxy⟩ := hG.1.exists_adj x0
  have hW : 2 ≤ Fintype.card W := by
    have hne : φ x0 ≠ φ y0 := by
      intro e
      have h1 : H.Adj (φ x0) (φ y0) := hxy
      rw [e] at h1
      exact H.loopless.irrefl _ h1
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  let m : W → ℕ := fiberCard φ
  have hmpos : ∀ q, 0 < m q := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact fiberCard_pos φ x
  have hadm : IntAdmissible H m := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have h1 : ∑ u, m u = Fintype.card V := sum_fiber_card φ
    have h2 : wdeg H m (φ x) = wdeg G (fun _ => (1 : ℕ)) x := wdeg_fiber G H φ hφ x
    show ∑ u, m u ≤ 3 * wdeg H m (φ x)
    rw [h1, h2]
    exact hG.2 x
  have hblow : Nonempty (G ≃g blowup H m) := by
    let e : V ≃ Σ q, Fin (m q) :=
      (Equiv.sigmaFiberEquiv φ).symm.trans (Equiv.sigmaCongrRight fun q =>
        (Fintype.equivFinOfCardEq (card_fiber_subtype φ q)))
    exact ⟨{ toEquiv := e, map_rel_iff' := Iff.rfl }⟩
  exact ⟨W, inferInstance, H, m, twinQuotient_twinFree G, twinQuotient_isMTF hG.1, hW, hmpos, hadm,
    hblow⟩

/-! ### Theorem A -/

/-- Theorem A, all parts, without literature hypothesis. -/
def TheoremA_all : Prop :=
  TheoremA_main ∧ TheoremA_a ∧ TheoremA_b ∧ TheoremA_c ∧ TheoremA_d

theorem theoremA_main_of (hT : CorollaryT) : TheoremA_main := by
  intro V _ G hV
  constructor
  · intro hG
    obtain ⟨W, _, H, m, htw, hm, hW, hmpos, hadm, he⟩ := twinQuotient_data V G hV hG
    have : Nonempty W := ⟨(Fintype.card_pos_iff.mp (by omega)).some⟩
    exact ⟨W, inferInstance, H, m, listed_of_normalForm hT H hW htw hm (posPoint_of_int H m hmpos hadm),
      hmpos, hadm, he⟩
  · rintro ⟨W, _, H, m, hl, hmpos, hadm, ⟨e⟩⟩
    obtain ⟨hm, -, hn, -⟩ := hl.props
    exact condI_of_blowup_iso hm hmpos hadm e

theorem theoremA_a_proof : TheoremA_a := by
  intro W _ H
  refine ⟨fun h => h.props.2.1, ?_⟩
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
    List.not_mem_nil, List.Pairwise.nil, IsEmpty.forall_iff, implies_true, and_true]
  have chiA : ClsA H → H.Colorable 3 := fun h => h.props.2.2.2.1
  have abA : ClsA H → IsAbove H := fun h => h.props.2.2.1
  have abV : ClsV H → IsAbove H := fun h => h.props.2.2.1
  have chiV : ClsV H → H.chromaticNumber = 4 := fun h => h.props.2.2.2
  have tT : ClsT H → AllTight H := fun h => h.props.2.2.1
  have chiT : ClsT H → H.chromaticNumber = 3 := fun h => h.props.2.2.2.2
  have bS : ClsS H → IsBoundary4 H := fun h => ClsSFX.boundary (Or.inl h)
  have bF : ClsF H → IsBoundary4 H := fun h => ClsSFX.boundary (Or.inr (Or.inl h))
  have bX : ClsX H → IsBoundary4 H := fun h => ClsSFX.boundary (Or.inr (Or.inr h))
  have c34 : H.chromaticNumber = 3 → H.chromaticNumber = 4 → False := fun h1 h2 => by
    rw [h1] at h2; exact absurd h2 (by decide)
  refine ⟨⟨fun ⟨a, b⟩ => not_col3_of_chi4 (chiV b) (chiA a),
      fun ⟨a, b⟩ => not_above_tight (abA a) (tT b),
      fun ⟨a, b⟩ => not_col3_of_chi4 (bS b).chi (chiA a),
      fun ⟨a, b⟩ => not_col3_of_chi4 (bF b).chi (chiA a),
      fun ⟨a, b⟩ => not_col3_of_chi4 (bX b).chi (chiA a)⟩,
    ⟨fun ⟨a, b⟩ => c34 (chiT b) (chiV a),
      fun ⟨a, b⟩ => not_above_tight (abV a) (bS b).allTight,
      fun ⟨a, b⟩ => not_above_tight (abV a) (bF b).allTight,
      fun ⟨a, b⟩ => not_above_tight (abV a) (bX b).allTight⟩,
    ⟨fun ⟨a, b⟩ => c34 (chiT a) (bS b).chi,
      fun ⟨a, b⟩ => c34 (chiT a) (bF b).chi,
      fun ⟨a, b⟩ => c34 (chiT a) (bX b).chi⟩,
    ⟨not_S_and_F, not_S_and_X⟩, not_F_and_X⟩

theorem theoremA_b_proof : TheoremA_b := by
  intro W _ H
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact h.props.2.2.1
    · exact (ClsSFX.boundary h).allTight
  · have hab : IsAbove H := by
      rcases h with h | h
      · exact h.props.2.2.1
      · exact h.props.2.2.1
    have hl : IsListed H := by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    obtain ⟨-, -, hn, -⟩ := hl.props
    obtain ⟨m, hm, hadm, v, hv⟩ := tight_of_isAbove H hab
    exact ⟨⟨m, hm, hadm, v, hv⟩, hab⟩

theorem theoremA_c_proof : TheoremA_c := by
  intro W _ H
  refine ⟨fun ⟨e⟩ => (chromaticNumber_iso e).trans andrasfai_one_chromaticNumber,
    fun ⟨k, hk, ⟨e⟩⟩ => (chromaticNumber_iso e).trans (andrasfai_chromaticNumber k hk),
    fun h => h.props.2.2.2.2, fun h => ?_⟩
  rcases h with h | h
  · exact h.props.2.2.2
  · exact (ClsSFX.boundary h).chi

theorem theoremA_d_proof : TheoremA_d := by
  intro W _ H h
  obtain ⟨-, -, -, w, hw⟩ := h.props
  exact int_of_posPoint H hw

/-- **Theorem A** (all parts), assuming Corollary (T). -/
theorem theoremA_of_corollaryT (hT : CorollaryT) : TheoremA_all :=
  ⟨theoremA_main_of hT, theoremA_a_proof, theoremA_b_proof, theoremA_c_proof, theoremA_d_proof⟩

/-! ### [LPR, Theorem 1.2] implies Corollary (T); Theorem A as stated in `TheoremA.lean` -/

theorem iso_of_blowup_twinFree {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : TwinFree G) (hH : TwinFree H) (hb : IsBlowupOf G H) : Nonempty (G ≃g H) := by
  obtain ⟨e1⟩ := twinQuotient_unique G H hH hb
  obtain ⟨e2⟩ := twinQuotient_unique G G hG
    (isBlowupOf_of_map G G id Function.surjective_id fun _ _ => Iff.rfl)
  exact ⟨e2.symm.trans e1⟩

theorem corollaryT_of_LPR (hL : LPR_Theorem_1_2) : CorollaryT := by
  intro V _ H htw hm hV h4 hD
  have : Nonempty V := ⟨(Fintype.card_pos_iff.mp (by omega)).some⟩
  rcases (hL V H hm).mp hD with ⟨k, hk, hb⟩ | ⟨i, μ, ν, hi, hb⟩
  · obtain ⟨e⟩ := iso_of_blowup_twinFree htw (andrasfai_twinFree k hk) hb
    exact absurd (SimpleGraph.Colorable.of_hom e.toHom (andrasfai_colorable k hk))
      (four_le_chi_iff.mp h4)
  · exact ⟨i, μ, ν, hi, iso_of_blowup_twinFree htw (vega_twinFree i μ ν hi) hb⟩

/-- **Theorem A** as stated in `TheoremA.lean` (with [LPR, Theorem 1.2] as hypothesis). -/
theorem theoremA : TheoremA := fun hL => theoremA_of_corollaryT (corollaryT_of_LPR hL)

/-! ### Corollary D: `G15` is not a blow-up of an Andrásfai or a Vega graph -/

theorem G15_not_AV :
    (¬ ∃ k, 1 ≤ k ∧ IsBlowupOf G15 (andrasfai k)) ∧
      (¬ ∃ i μ ν, 2 ≤ i ∧ IsBlowupOf G15 (vega i μ ν)) := by
  have hF := F0120_boundary4 1 le_rfl
  constructor
  · rintro ⟨k, hk, hb⟩
    obtain ⟨e1⟩ := twinQuotient_unique G15 _ (andrasfai_twinFree k hk) hb
    obtain ⟨e2⟩ := twinQuotient_unique G15 _ hF.twinFree G15_blowup
    exact not_col3_of_chi4 hF.chi
      (SimpleGraph.Colorable.of_hom (SimpleGraph.Iso.toHom (e2.symm.trans e1 : F0120 1 ≃g andrasfai k))
        (andrasfai_colorable k hk))
  · rintro ⟨i, μ, ν, hi, hb⟩
    obtain ⟨e1⟩ := twinQuotient_unique G15 _ (vega_twinFree i μ ν hi) hb
    obtain ⟨e2⟩ := twinQuotient_unique G15 _ hF.twinFree G15_blowup
    exact not_above_tight ((vega_isAbove i μ ν hi).of_iso (e2.symm.trans e1 : F0120 1 ≃g vega i μ ν)) hF.allTight

end ZoomN3
