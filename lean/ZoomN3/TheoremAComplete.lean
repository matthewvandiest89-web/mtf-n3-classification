/-
Theorem A in the full form of the paper (`theoremA_complete`).

`TheoremA_all` (proved as `theoremA_full` in `VegaFinal.lean`) is extended by the three points
that an audit pass (paper §10, "Audit") found missing or only stated for `H`:

* (a⁺) `TheoremA_a_unique`: if `G ≅ H[m]` with `H` listed and `m ≥ 1`, then `H` is the twin
  quotient of `G`, and `H` is unique up to isomorphism (any twin-free `H'` with `G ≅ H'[m']`,
  `m' ≥ 1`, in particular any listed one, is isomorphic to `H`);
* (b⁺) `TheoremA_b_G`: for `G ≅ H[m]` as in (ii) (`n ≥ 2`): in the cases (T), (S), (F), (X)
  `3 δ(G) = n`, hence `3 ∣ n`; in the cases (A), (V), `3 δ(G) = n` iff the admissibility condition
  `Σ m ≤ 3 d_m(v)` holds with equality for some `v`;
* (c⁺) `TheoremA_c_G`: for `G ≅ H[m]`, `m ≥ 1`: `χ(G) = χ(H)`, and the values of (c) for `G`.
-/
import ZoomN3.VegaFinal

namespace ZoomN3

open Finset

/-! ### Statements -/

/-- (a⁺): `H` is the twin quotient of `G` and unique up to isomorphism. -/
def TheoremA_a_unique : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (W : Type) [Fintype W] (H : SimpleGraph W)
    (m : W → ℕ), IsListed H → (∀ v, 0 < m v) → Nonempty (G ≃g blowup H m) →
    Nonempty (twinQuotient G ≃g H) ∧
    ∀ (W' : Type) [Fintype W'] (H' : SimpleGraph W') (m' : W' → ℕ), TwinFree H' →
      (∀ v, 0 < m' v) → Nonempty (G ≃g blowup H' m') → Nonempty (H ≃g H')

/-- (b⁺): the minimum degree of `G` itself. -/
def TheoremA_b_G : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Type) [Fintype W]
    (H : SimpleGraph W) (m : W → ℕ), 2 ≤ Fintype.card V → (∀ v, 0 < m v) → IntAdmissible H m →
    Nonempty (G ≃g blowup H m) →
    ((ClsT H ∨ ClsS H ∨ ClsF H ∨ ClsX H) →
      3 * G.minDegree = Fintype.card V ∧ 3 ∣ Fintype.card V) ∧
    ((ClsA H ∨ ClsV H) →
      (3 * G.minDegree = Fintype.card V ↔ ∃ v, ∑ u, m u = 3 * wdeg H m v))

/-- (c⁺): chromatic numbers of `G` itself. -/
def TheoremA_c_G : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (W : Type) [Fintype W] (H : SimpleGraph W) (m : W → ℕ),
    (∀ v, 0 < m v) → Nonempty (G ≃g blowup H m) →
    G.chromaticNumber = H.chromaticNumber ∧
    (Nonempty (H ≃g andrasfai 1) → G.chromaticNumber = 2) ∧
    ((∃ k, 2 ≤ k ∧ Nonempty (H ≃g andrasfai k)) → G.chromaticNumber = 3) ∧
    (ClsT H → G.chromaticNumber = 3) ∧
    ((ClsV H ∨ ClsS H ∨ ClsF H ∨ ClsX H) → G.chromaticNumber = 4)

/-- **Theorem A**, complete: `TheoremA_all` together with (a⁺), (b⁺), (c⁺). -/
def TheoremA_complete : Prop :=
  TheoremA_all ∧ TheoremA_a_unique ∧ TheoremA_b_G ∧ TheoremA_c_G

/-! ### Blow-ups: degrees and chromatic number -/

theorem chromaticNumber_blowup {W : Type} (H : SimpleGraph W) (m : W → ℕ) (hm : ∀ v, 0 < m v) :
    (blowup H m).chromaticNumber = H.chromaticNumber := by
  let f : blowup H m →g H := ⟨Sigma.fst, fun h => h⟩
  let g : H →g blowup H m := ⟨fun w => ⟨w, ⟨0, hm w⟩⟩, fun h => h⟩
  exact le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom f)
    (SimpleGraph.chromaticNumber_mono_of_hom g)

theorem wdeg_one_of_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {m : W → ℕ} (e : G ≃g blowup H m) (x : V) :
    wdeg G (fun _ => (1 : ℕ)) x = wdeg H m (e x).1 := by
  classical
  rw [← wdeg_blowup_one]
  unfold wdeg
  refine Fintype.sum_equiv e.toEquiv _ _ fun y => ?_
  have : (blowup H m).Adj (e x) (e.toEquiv y) ↔ G.Adj x y := e.map_rel_iff
  simp only [this]

theorem degree_of_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} {m : W → ℕ} (e : G ≃g blowup H m) (x : V) :
    G.degree x = wdeg H m (e x).1 := by
  rw [← wdeg_one_eq_degree, wdeg_one_of_iso e]

theorem card_of_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {m : W → ℕ} (e : G ≃g blowup H m) :
    Fintype.card V = ∑ u, m u := by
  rw [Fintype.card_congr e.toEquiv, card_blowup]

/-! ### Proofs -/

theorem theoremA_a_unique_proof : TheoremA_a_unique := by
  intro V _ G W _ H m hl hm ⟨e⟩
  have htf : TwinFree H := (theoremA_a_proof W H).1 hl
  obtain ⟨q⟩ := twinQuotient_unique G H htf ⟨m, hm, ⟨e⟩⟩
  refine ⟨⟨q⟩, fun W' _ H' m' htf' hm' ⟨e'⟩ => ?_⟩
  obtain ⟨q'⟩ := twinQuotient_unique G H' htf' ⟨m', hm', ⟨e'⟩⟩
  exact ⟨q.symm.trans q'⟩

theorem theoremA_b_G_proof : TheoremA_b_G := by
  intro V _ G _ W _ H m hV hm hadm ⟨e⟩
  have hne : Nonempty V := ⟨(Fintype.card_pos_iff.mp (by omega)).some⟩
  have hn := card_of_iso e
  have hlow : Fintype.card V ≤ 3 * G.minDegree := by
    obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
    rw [hx, degree_of_iso e, hn]
    exact hadm _
  have hupp : ∀ v, ∑ u, m u = 3 * wdeg H m v → 3 * G.minDegree ≤ Fintype.card V := by
    intro v hv
    have := G.minDegree_le_degree (e.symm ⟨v, ⟨0, hm v⟩⟩)
    rw [degree_of_iso e, RelIso.apply_symm_apply] at this
    change G.minDegree ≤ wdeg H m v at this
    omega
  refine ⟨fun h => ?_, fun _ => ⟨fun h => ?_, fun ⟨v, hv⟩ => le_antisymm (hupp v hv) hlow⟩⟩
  · obtain ⟨v, hv⟩ := (theoremA_b_proof W H).1 h m hm hadm
    have h3 : 3 * G.minDegree = Fintype.card V := le_antisymm (hupp v hv) hlow
    exact ⟨h3, ⟨G.minDegree, h3.symm⟩⟩
  · obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
    refine ⟨(e x).1, ?_⟩
    rw [← hn, ← degree_of_iso e, ← hx, h]

theorem theoremA_c_G_proof : TheoremA_c_G := by
  intro V G W _ H m hm ⟨e⟩
  have hc : G.chromaticNumber = H.chromaticNumber :=
    (chromaticNumber_iso e).trans (chromaticNumber_blowup H m hm)
  obtain ⟨c1, c2, c3, c4⟩ := theoremA_c_proof W H
  rw [hc]
  exact ⟨rfl, c1, c2, c3, c4⟩

/-- **Theorem A**, complete form (all statements of the paper's Theorem A, for `G` and `H`). -/
theorem theoremA_complete : TheoremA_complete :=
  ⟨theoremA_full, theoremA_a_unique_proof, theoremA_b_G_proof, theoremA_c_G_proof⟩

end ZoomN3
