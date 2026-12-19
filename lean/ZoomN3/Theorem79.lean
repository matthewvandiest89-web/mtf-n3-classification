/-
Theorem 7.9 (draft numbering; paper Theorem 5.15) = Theorem C (1): a graph in normal form with a
hexagon frame is a strict tower, or one of `L1`–`L6`, `F_r(0120)`, `F_r(01201)` (`r ≥ 1`).
-/
import ZoomN3.Sec7i
import ZoomN3.CertsSporadic
import ZoomN3.FamiliesAll2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ZoomN3

open Classical

/-- **Theorem 7.9 (= Theorem C (1)).** -/
theorem theorem_7_9 {V : Type} [Fintype V] (H : SimpleGraph V) (hn : NormalForm H)
    {a u : Fin 3 → V} (hQ : HexFr H a u) : ClsT H ∨ ClsS H ∨ ClsF H := by
  have hc := hn.2.1.2
  have htw := hn.1
  by_cases hch : ∀ k, IsChainPos H a u k
  · choose r iv ix lab hst using fun k => hQ.staircase hc htw k (hch k)
    by_cases hfat : FatFr H a u
    · obtain ⟨f, grp, N, c0, S⟩ := exists_S7 hQ hn hfat
      have T : S7s H a u f grp N c0 r iv ix lab := ⟨S, hst⟩
      apply T.classify
      obtain ⟨k, y, ⟨hy, hne⟩ | ⟨hy, hne⟩⟩ := hfat
      · refine ⟨k, Nat.one_le_iff_ne_zero.mpr fun h0 => hne ?_⟩
        exact (h0 ▸ hst k : Staircase H a u k 0 _ _ _).A_eq hQ hy
      · refine ⟨k, Nat.one_le_iff_ne_zero.mpr fun h0 => hne ?_⟩
        exact (h0 ▸ hst k : Staircase H a u k 0 _ _ _).U_eq hQ hy
    · exact Or.inl (hQ.clsT hn (fatFr_iff_not_strict.not_left.mp hfat))
  · push Not at hch
    obtain ⟨k, hk⟩ := hch
    obtain ⟨a', u', hQ', hs⟩ := hQ.prop_6_1 hn hk
    exact Or.inl (hQ'.clsT hn hs)

/-- **Theorem C (1)** (paper Theorem 5.15). -/
theorem theoremC1 {V : Type} [Fintype V] (H : SimpleGraph V) (hn : NormalForm H)
    (hf : ∃ h, IsHexFrame H h) : ClsT H ∨ ClsS H ∨ ClsF H := by
  obtain ⟨h, hh⟩ := hf
  exact theorem_7_9 H hn (hh.hexFr hn.2.1.1)

theorem chromaticNumber_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.chromaticNumber = G'.chromaticNumber :=
  le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)

theorem ClsT.chi {V : Type} {H : SimpleGraph V} (h : ClsT H) : H.chromaticNumber = 3 := by
  obtain ⟨M, _, L, p, hd, -, ⟨e⟩⟩ := h
  rw [chromaticNumber_iso e, tower_chromaticNumber hd]

theorem ClsS.chi {V : Type} {H : SimpleGraph V} (h : ClsS H) : H.chromaticNumber = 4 := by
  rcases h with h | h | h | h | h | h <;> obtain ⟨e⟩ := h <;> rw [chromaticNumber_iso e]
  exacts [L1_boundary4.chi, L2_boundary4.chi, L3_boundary4.chi, L4_boundary4.chi,
    L5_boundary4.chi, L6_boundary4.chi]

theorem ClsF.chi {V : Type} {H : SimpleGraph V} (h : ClsF H) : H.chromaticNumber = 4 := by
  obtain ⟨r, hr, h | h⟩ := h <;> obtain ⟨e⟩ := h <;> rw [chromaticNumber_iso e]
  exacts [(F0120_boundary4 r hr).chi, (F01201_boundary4 r hr).chi]

/-- **Theorem 7.9, last sentence**: the second alternative holds iff `χ(H) = 4` (and in the first
`χ(H) = 3`). -/
theorem theorem_7_9_chi {V : Type} [Fintype V] (H : SimpleGraph V) (hn : NormalForm H)
    (hf : ∃ h, IsHexFrame H h) :
    (ClsT H → H.chromaticNumber = 3) ∧ ((ClsS H ∨ ClsF H) ↔ H.chromaticNumber = 4) := by
  refine ⟨ClsT.chi, ⟨fun h => h.elim ClsS.chi ClsF.chi, fun h4 => ?_⟩⟩
  rcases theoremC1 H hn hf with h | h | h
  · rw [h.chi] at h4; exact absurd h4 (by decide)
  · exact Or.inl h
  · exact Or.inr h

end ZoomN3
