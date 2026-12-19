/-
Paper §5.2: Proposition 6.1 (paper Proposition 5.6) — a non-chain corner forces a strict hexagon
frame.
-/
import ZoomN3.HexStructure2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZoomN3

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

/-- a vertex adjacent to `a_k` and `u_k` is a port of class `k` -/
theorem HexFr.port_of_au (hQ : HexFr H a u) {k : Fin 3} {y : V} (e1 : H.Adj y (a k))
    (e2 : H.Adj y (u k)) : PCl H a u k y := by
  rcases hQ.cls y with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact absurd e1 (hj k).1
  · exact absurd e2 (hj k).1
  · have : k = j := (hj k).1.mp e1
    subst this
    exact hj

/-- a vertex not adjacent to `a_j, u_j` for the two `j ≠ m` is a port of class `m` -/
theorem HexFr.port_of_nonadj (hQ : HexFr H a u) (m : Fin 3) (y : V)
    (h : ∀ j, j ≠ m → ¬ H.Adj y (a j) ∧ ¬ H.Adj y (u j)) : PCl H a u m y := by
  rcases hQ.cls y with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · obtain ⟨l, hl, hl'⟩ := fin3_other j m
    exact absurd ((hj l).2.mpr hl) (h l hl').2
  · obtain ⟨l, hl, hl'⟩ := fin3_other j m
    exact absurd ((hj l).2.mpr hl) (h l hl').1
  · by_cases hjm : j = m
    · subst hjm; exact hj
    · exact absurd ((hj j).1.mpr rfl) (h j hjm).1

theorem fin3_s1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
theorem fin3_s2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
theorem fin3_s12 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
theorem fin3_sigma : ∀ i j : Fin 3, j ≠ (![0, 2, 1] : Fin 3 → Fin 3) i →
    i ≠ (![0, 2, 1] : Fin 3 → Fin 3) j := by decide

/-- A hexagon frame is *strict*: it has no extras. -/
def StrictFr (H : SimpleGraph V) (a u : Fin 3 → V) : Prop :=
  ∀ i y, (ACl H a u i y → y = a i) ∧ (UCl H a u i y → y = u i)

/-- **Proposition 6.1.** If `H` is in normal form and some position of the hexagon frame `Q` is not
a chain, then `H` has a strict hexagon frame (the frame `Q'` of Lemma 5.5). -/
theorem HexFr.prop_6_1 (hQ : HexFr H a u) (hn : NormalForm H) {k : Fin 3}
    (hnc : ¬ IsChainPos H a u k) : ∃ a' u', HexFr H a' u' ∧ StrictFr H a' u' := by
  have hc := hn.2.1.2
  have htw := hn.1
  unfold IsChainPos at hnc
  push Not at hnc
  obtain ⟨v, v', hv, hv', ⟨x, hx, vx, nv'x⟩, ⟨x', hx', v'x', nvx'⟩⟩ := hnc
  obtain ⟨z, z', hz, hz', vz, x'z, v'z', xz', hQ', hports⟩ :=
    hQ.lemma_5_5 hn hv hv' hx hx' vx v'x' nvx' nv'x
  obtain ⟨p, hp⟩ := hQ.P_nonempty hc (k + 1)
  obtain ⟨p', hp'⟩ := hQ.P_nonempty hc (k + 2)
  -- (∗): a port of class `k+1` and a port of class `k+2` are not adjacent
  have star : ∀ y y', PCl H a u (k + 1) y → PCl H a u (k + 2) y' → ¬ H.Adj y y' :=
    fun y y' hy hy' e => hQ.tf y y' z e (hports _ y' (fin3_s2 k) hy').1 (hports _ y (fin3_s1 k) hy).1
  -- (a) `Q'' = u_l a_l' π' u_l' a_l π` is a hexagon frame
  have hQ'' := hexFr_of_walk hn ![u (k + 1), a (k + 2), p', u (k + 2), a (k + 1), p]
    (by
      intro i
      fin_cases i
      · exact ((hQ.au _ _).mpr (fin3_s12 k).symm).symm
      · exact ((hp' _).1.mpr rfl).symm
      · exact (hp' _).2.mpr rfl
      · exact ((hQ.au _ _).mpr (fin3_s12 k)).symm
      · exact ((hp _).1.mpr rfl).symm
      · exact (hp _).2.mpr rfl)
    (by
      rintro y ⟨e1, e2, e3⟩
      exact star y p' (hQ.port_of_au e3 e1) hp' e2)
    (by
      rintro y ⟨e1, e2, e3⟩
      exact star p y hp (hQ.port_of_au e1 e2) e3.symm)
  have hQ2 : HexFr H ![u (k + 1), p', a (k + 1)] ![u (k + 2), p, a (k + 2)] := by simpa using hQ''
  -- (b) the vertices of `Q''` are ports of `Q'`
  have hpt : ∀ j : Fin 3,
      PCl H ![v, x', z'] ![v', x, z] ((![0, 2, 1] : Fin 3 → Fin 3) j)
          ((![u (k + 1), p', a (k + 1)] : Fin 3 → V) j) ∧
        PCl H ![v, x', z'] ![v', x, z] ((![0, 2, 1] : Fin 3 → Fin 3) j)
          ((![u (k + 2), p, a (k + 2)] : Fin 3 → V) j) := by
    intro j
    fin_cases j
    · exact ⟨hQ'.port_of_au (k := 0) ((hv _).2.mpr (fin3_s1 k)).symm ((hv' _).2.mpr (fin3_s1 k)).symm,
        hQ'.port_of_au (k := 0) ((hv _).2.mpr (fin3_s2 k)).symm ((hv' _).2.mpr (fin3_s2 k)).symm⟩
    · exact ⟨hQ'.port_of_au (k := 2) (hports _ p' (fin3_s2 k) hp').2 (hports _ p' (fin3_s2 k) hp').1,
        hQ'.port_of_au (k := 2) (hports _ p (fin3_s1 k) hp).2 (hports _ p (fin3_s1 k) hp).1⟩
    · exact ⟨hQ'.port_of_au (k := 1) ((hx' _).2.mpr (fin3_s1 k)).symm ((hx _).2.mpr (fin3_s1 k)).symm,
        hQ'.port_of_au (k := 1) ((hx' _).2.mpr (fin3_s2 k)).symm ((hx _).2.mpr (fin3_s2 k)).symm⟩
  refine ⟨_, _, hQ', ?_⟩
  intro i y
  by_contra hcon
  have hX : ∃ v0, ACl H ![v, x', z'] ![v', x, z] i v0 ∧ v0 ≠ (![v, x', z'] : Fin 3 → V) i := by
    by_cases h1 : ACl H ![v, x', z'] ![v', x, z] i y ∧ y ≠ (![v, x', z'] : Fin 3 → V) i
    · exact ⟨y, h1⟩
    · have h2 : UCl H ![v, x', z'] ![v', x, z] i y ∧ y ≠ (![v', x, z] : Fin 3 → V) i := by
        by_contra h2
        apply hcon
        constructor
        · intro hA; by_contra hne; exact h1 ⟨hA, hne⟩
        · intro hU; by_contra hne; exact h2 ⟨hU, hne⟩
      exact hQ'.swap.E0' hc htw ⟨y, h2⟩
  obtain ⟨v0, hv0, hne0⟩ := hX
  obtain ⟨⟨x0, hx0, v0x0⟩, -⟩ := hQ'.E0 hc htw hv0 hne0
  have pv : PCl H ![u (k + 1), p', a (k + 1)] ![u (k + 2), p, a (k + 2)]
      ((![0, 2, 1] : Fin 3 → Fin 3) i) v0 :=
    hQ2.port_of_nonadj _ v0 fun j hj =>
      ⟨fun e => hQ'.PA (hpt j).1 hv0 (fin3_sigma i j hj) e.symm,
        fun e => hQ'.PA (hpt j).2 hv0 (fin3_sigma i j hj) e.symm⟩
  have px : PCl H ![u (k + 1), p', a (k + 1)] ![u (k + 2), p, a (k + 2)]
      ((![0, 2, 1] : Fin 3 → Fin 3) i) x0 :=
    hQ2.port_of_nonadj _ x0 fun j hj =>
      ⟨fun e => hQ'.PU (hpt j).1 hx0 (fin3_sigma i j hj) e.symm,
        fun e => hQ'.PU (hpt j).2 hx0 (fin3_sigma i j hj) e.symm⟩
  exact hQ2.PP pv px v0x0

/-- Proposition 6.1, second sentence. -/
theorem HexFr.prop_6_1_col (hQ : HexFr H a u) (hn : NormalForm H) {k : Fin 3}
    (hnc : ¬ IsChainPos H a u k) : H.Colorable 3 := by
  obtain ⟨a', u', hQ', hs⟩ := hQ.prop_6_1 hn hnc
  exact hQ'.colorable3 hs

end ZoomN3
