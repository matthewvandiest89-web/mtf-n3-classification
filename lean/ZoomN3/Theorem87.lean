/-
Paper §6: Theorem 8.7 (= Theorem C (2)): a graph in normal form with a frame of order 4 and no
hexagon frame is isomorphic to `X16`.  Assembled from Fact 8.1 (`fact_8_1`, computation C1),
Lemmas 8.2–8.6 (`Sec8a.lean`, `C5R4.lean`) and computation C5 (`C5/R*.lean`, `CertsC5R4.lean`).
Numbering of an earlier draft: Fact 8.1, Lemmas 8.2–8.6, Theorem 8.7 are paper Fact 6.1,
Lemmas 6.2–6.6, Theorem 6.7.
-/
import ZoomN3.C1Thm
import ZoomN3.CertsC5R4
import ZoomN3.C5.R0
import ZoomN3.C5.R1
import ZoomN3.C5.R2
import ZoomN3.C5.R3
import ZoomN3.C5.R5
import ZoomN3.C5.R6
import ZoomN3.C5.R7
import ZoomN3.C5.R8
import ZoomN3.C5.R9
import ZoomN3.C5.R10
import ZoomN3.C5.R11
import ZoomN3.Theorem79
import ZoomN3.Hex2

set_option linter.unusedSectionVars false

namespace ZoomN3

open Finset Classical

/-- Lemma 3.4 for order 4 + Fact 8.1: the blow-up of a frame of order 4 is a pattern `Rg i`. -/
theorem f4data_of_frame {V : Type} [Fintype V] {H : SimpleGraph V} (hn : NormalForm H)
    {c : V → ℕ} (hc : IsFrame H 4 c) :
    ∃ D : F4Data H, ∀ u, (univ.filter fun x => D.vtx x = u).card = c u := by
  let G := blowup H c
  have hcard : Fintype.card (Σ v : V, Fin (c v)) = 12 := by rw [card_blowup, hc.1]
  have htf : TriFree G := blowup_triFree hn.2.1.1 c
  have hdeg : ∀ x, G.degree x = 4 := fun x => by
    rw [← wdeg_one_eq_degree, wdeg_blowup_one, hc.2]
  obtain ⟨i, hi, ⟨ψ⟩⟩ := fact_8_1 G hcard htf hdeg
  have cnt : ∀ P : V → Prop, (univ.filter fun x : Fin 12 => P (ψ.symm x).1).card =
      ∑ v, if P v then c v else 0 := by
    intro P
    rw [card_filter]
    rw [show (∑ x : Fin 12, if P (ψ.symm x).1 then 1 else 0) = ∑ s : (Σ v : V, Fin (c v)), if P s.1 then 1 else 0 from
      Equiv.sum_comp ψ.symm.toEquiv (fun s => if P s.1 then (1 : ℕ) else 0)]
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  refine ⟨⟨i, hi, fun x => (ψ.symm x).1, fun x y => ?_, fun y => ?_⟩, fun u => ?_⟩
  · exact (ψ.symm.map_rel_iff (a := x) (b := y))
  · rw [cnt fun v => H.Adj y v, ← hc.2 y]
    unfold wdeg; rfl
  · rw [cnt fun v => v = u]
    simp

/-- Computation C5 for all patterns but `R4` -/
theorem c5_all : ∀ i < 12, i ≠ 4 → ∀ mask < 2 ^ (tpL i).length,
    c5var i mask (hexD.getD i []) = true := by
  intro i hi h4
  interval_cases i
  · exact c5_R0
  · exact c5_R1
  · exact c5_R2
  · exact c5_R3
  · exact absurd rfl h4
  · exact c5_R5
  · exact c5_R6
  · exact c5_R7
  · exact c5_R8
  · exact c5_R9
  · exact c5_R10
  · exact c5_R11

/-- **Theorem 8.7 = Theorem C (2).** -/
theorem theorem_8_7 {V : Type} [Fintype V] (H : SimpleGraph V) (hn : NormalForm H)
    (hf : ∃ c, IsFrame H 4 c) (hno : ¬ ∃ h, IsHexFrame H h) : ClsX H := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨D, -⟩ := f4data_of_frame hn hc
  by_cases hi : D.i = 4
  · let e := chvIso D hi hn
    rcases cert4OK_sound (r4tab_ok (Pm D) (Pm_lt D hi)) with ⟨g, hg⟩ | hnp | hX
    · exact (hno ⟨_, IsHexFrame.of_iso e.symm hg⟩).elim
    · exact (hnp (NormalForm.of_iso e hn).2.2).elim
    · obtain ⟨φ⟩ := hX
      exact ⟨e.trans φ⟩
  · exact (c5var_sound D hn hno (c5_all D.i D.hi hi _ (mmask_lt D))).elim

/-- **Theorem C (2)** (paper Theorem 6.7). -/
theorem theoremC2 {V : Type} [Fintype V] (H : SimpleGraph V) (hn : NormalForm H)
    (hf : ∃ c, IsFrame H 4 c) (hno : ¬ ∃ h, IsHexFrame H h) : ClsX H := theorem_8_7 H hn hf hno

/-- **Theorem C.** A graph in normal form with a near-frame of order `1 ≤ m ≤ 4` (equivalently,
not `D_4`) is a strict tower, one of `L1`–`L6`, some `F_r(0120)`, `F_r(01201)`, or `X16`.  Lemma 3.5
gives a hexagon frame or a frame of order 4; Theorem 7.9 and Theorem 8.7 treat the two cases. -/
theorem theoremC {V : Type} [Fintype V] (H : SimpleGraph V) (hn : NormalForm H)
    (hf : ∃ m, 1 ≤ m ∧ m ≤ 4 ∧ ∃ c, IsNearFrame H m c) : ClsT H ∨ ClsS H ∨ ClsF H ∨ ClsX H := by
  have hD : ¬ PropD H 4 := (not_propD_iff_nearFrame H 4).mpr hf
  by_cases hh : ∃ h, IsHexFrame H h
  · rcases theoremC1 H hn hh with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases lemma_3_5' H hn hD with h | h
    · exact absurd h hh
    · exact Or.inr (Or.inr (Or.inr (theoremC2 H hn h hh)))

end ZoomN3
