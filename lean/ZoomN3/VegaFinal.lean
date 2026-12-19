/-
Theorem M and Corollary (T) (paper §7 and the end of Appendix A.9), from the attachment lemma A29.
-/
import ZoomN3.VegaAttach3
import ZoomN3.TheoremAProof

namespace ZoomN3

variable {V : Type} {H : SimpleGraph V}

/-- (T4, the step used): twins of `z, z'` are adjacent iff `z ∼ z'` (given the twin property) -/
theorem VTw.adj_iff {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (htf : TriFree H) (hR : VETall H i μ ν)
    {f : ℕ → V} (hf : VCopy H i μ ν f) {q r : V} {z z' : ℕ} (hz : VVal i μ ν z)
    (hz' : VVal i μ ν z') (hq : VTw H i μ ν f q z) (hr : VTw H i μ ν f r z') :
    H.Adj q r ↔ VA i z z' := by
  refine ⟨fun h => ?_, fun h => hR z z' hz hz' h f hf q r hq hr⟩
  by_contra hn
  obtain ⟨t, ht, h1, h2⟩ : ∃ t, VVal i μ ν t ∧ VA i z t ∧ VA i z' t := by
    by_cases he : z = z'
    · subst he
      obtain ⟨t, ht, h1⟩ := (vNG i μ ν hi).nbr z hz
      exact ⟨t, ht, h1, h1⟩
    · exact (vNG i μ ν hi).common z z' hz hz' he hn
  exact htf _ _ _ h ((hr t ht).mpr h2) ((hq t ht).mpr h1)

/-- **Theorem M** (twin-free form): a copy of `Υ_i^{μν}` with (Max) in a twin-free `H ∈ 𝔇_4` such
that every vertex is a twin of a vertex of the copy (A29) is all of `H`. -/
theorem theoremM {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (htf : TriFree H) (htw : TwinFree H)
    (hR : VETall H i μ ν) {f : ℕ → V} (hf : VCopy H i μ ν f)
    (hA : ∀ q, ∃ z, VVal i μ ν z ∧ VTw H i μ ν f q z) : Nonempty (H ≃g vega i μ ν) := by
  have key : ∀ q, ∃ z, VVal i μ ν z ∧ q = f z := by
    intro q
    obtain ⟨z, hz, hq⟩ := hA q
    refine ⟨z, hz, htw _ _ fun r => ?_⟩
    obtain ⟨z', hz', hr⟩ := hA r
    rw [VTw.adj_iff hi htf hR hf hz hz' hq hr,
      VTw.adj_iff hi htf hR hf hz hz' ((hf.ng hi).tw_self htf hz) hr]
  set L := vegaKeep i μ ν
  have hnd : L.Nodup := vegaKeep_nodup i μ ν
  have hval : ∀ k : Fin L.length, VVal i μ ν (lst L k) := fun k =>
    (mem_vegaKeep i μ ν _).mp (lnm_mem L k)
  let φ : Fin L.length → V := fun k => f (lst L k)
  have hinj : Function.Injective φ := fun k k' h =>
    lnm_inj hnd ((hf.ng hi).inj htf (hval k) (hval k') h)
  have hsurj : Function.Surjective φ := fun q => by
    obtain ⟨z, hz, rfl⟩ := key q
    have hzL : z ∈ L := (mem_vegaKeep i μ ν z).mpr hz
    exact ⟨lix L z hzL, by simp only [φ, lnm_ix]⟩
  let e : vega i μ ν ≃g H :=
    { toEquiv := Equiv.ofBijective φ ⟨hinj, hsurj⟩
      map_rel_iff' := by
        intro k k'
        show H.Adj (f (lst L k)) (f (lst L k')) ↔ _
        rw [(hf.ng hi).adj_iff htf (hval k) (hval k')]
        change VA i _ _ ↔ (LG (vega00B i) L).Adj k k'
        rw [LG_adj _ hnd, BA_vega (by omega)] }
  exact ⟨e.symm⟩

/-- a copy of `Υ_i` has `3i − 2 ≤ |V|` (injectivity on `Γ` minus `2i − 1`) -/
theorem VCopy.card_le [Fintype V] {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool} (htf : TriFree H)
    {f : ℕ → V} (hf : VCopy H i μ ν f) : 3 * i - 2 ≤ Fintype.card V := by
  classical
  let S := (Finset.range (3 * i - 1)).erase (2 * i - 1)
  have hS : S.card = 3 * i - 2 := by
    rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_range]; omega
  have hinj : Set.InjOn f S := by
    intro p hp p' hp' h
    simp only [S, Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio,
      Set.mem_singleton_iff] at hp hp'
    exact (hf.ng hi).inj htf (VVal.mk (by omega) (by omega) hp.2) (VVal.mk (by omega) (by omega) hp'.2) h
  have := Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr
    (Finset.mem_univ _)) hinj
  rw [hS] at this
  simpa using this

/-- a copy with (Max) exists as soon as a copy exists (`H` finite) -/
theorem exists_max_copy [Fintype V] (htf : TriFree H) {i : ℕ} (hi : 2 ≤ i) {μ ν : Bool}
    {f : ℕ → V} (hf : VCopy H i μ ν f) :
    ∃ i μ ν f, 2 ≤ i ∧ VCopy H i μ ν f ∧ VMax H i μ ν := by
  classical
  let P : ℕ → Prop := fun s => ∃ i μ ν f, 2 ≤ i ∧ VCopy H i μ ν f ∧ vsize i μ ν = s
  have hb : ∀ s, P s → s ≤ Fintype.card V + 9 := by
    rintro s ⟨i, μ, ν, f, hi, hf, rfl⟩
    have := hf.card_le hi htf
    simp only [vsize]; omega
  have h0 : P (vsize i μ ν) := ⟨i, μ, ν, f, hi, hf, rfl⟩
  obtain ⟨i', μ', ν', f', hi', hf', he⟩ := Nat.findGreatest_spec (hb _ h0) h0
  refine ⟨i', μ', ν', f', hi', hf', fun i'' μ'' ν'' f'' hi'' hf'' => ?_⟩
  rw [he]
  exact Nat.le_findGreatest (hb _ ⟨i'', μ'', ν'', f'', hi'', hf'', rfl⟩)
    ⟨i'', μ'', ν'', f'', hi'', hf'', rfl⟩

section Final
variable (hA29 : ∀ {V : Type} {H : SimpleGraph V}, TriFree H → CommonNbr H → PropD H 4 →
  ∀ {i : ℕ}, 2 ≤ i → ∀ {μ ν : Bool}, VMax H i μ ν → ∀ {f : ℕ → V}, VCopy H i μ ν f →
    ∀ q, ∃ z, VVal i μ ν z ∧ VTw H i μ ν f q z)
include hA29

/-- **Corollary (T)** from the attachment lemma. -/
theorem corollaryT_of_A29 : CorollaryT := by
  intro V _ H htw hm hV h4 hD
  obtain ⟨htf, hcn⟩ := hm
  have hhex := V1.corollaryV1' H htw ⟨htf, hcn⟩ hV (four_le_chi_iff.mp h4)
  obtain ⟨f0, hf0⟩ := lemmaG htf hcn (hD.mono (by norm_num)) hhex
  obtain ⟨i, μ, ν, f, hi, hf, hmax⟩ := exists_max_copy htf le_rfl (H := H) (f := f0) hf0
  exact ⟨i, μ, ν, hi, theoremM hi htf htw (W28 htf hcn hD hi hmax) hf
    (hA29 htf hcn hD hi hmax hf)⟩

end Final

/-- **Corollary (T)** (paper, Corollary T, §7): a twin-free MTF graph with at least two
vertices, `χ ≥ 4` and `D_4` is a Vega graph.  Proved: V1′, Lemma G, a copy with (Max), R1 (W28),
R2 (A29) and Theorem M. -/
theorem corollaryT : CorollaryT :=
  corollaryT_of_A29 (by
    intro V H htf hcn hD i hi μ ν hmax f hf q
    exact A29 ⟨htf, hcn, hD, hi, hmax⟩ hf q)

/-- **Theorem A**, all parts, without any literature hypothesis. -/
theorem theoremA_full : TheoremA_all := theoremA_of_corollaryT corollaryT

end ZoomN3
