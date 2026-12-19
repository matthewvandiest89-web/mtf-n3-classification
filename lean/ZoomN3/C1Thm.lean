/-
Computation C1 (Fact 8.1): every 4-regular triangle-free graph on 12 vertices is isomorphic to one
of the twelve patterns `R0`–`R11` (`Rg i`).
-/
import ZoomN3.CertsC1
import ZoomN3.C1Norm
import ZoomN3.C1Defs

set_option linter.unusedSectionVars false

namespace ZoomN3

theorem c1certs_lt : ∀ e ∈ c1certs, e.1 < 12 := by decide

theorem fact_8_1_fin (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (htf : TriFree G)
    (hdeg : ∀ x, G.degree x = 4) : ∃ i < 12, Nonempty (G ≃g Rg i) := by
  obtain ⟨σ, hσ⟩ := exists_normal htf hdeg
  obtain ⟨e, he, ⟨φ⟩⟩ := c1_complete hσ c1_ok
  exact ⟨e.1, c1certs_lt e he, ⟨(gOfIso σ).symm.trans φ⟩⟩

/-- **Fact 8.1 / Computation C1.** -/
theorem fact_8_1 {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (hcard : Fintype.card X = 12) (htf : TriFree G) (hdeg : ∀ x, G.degree x = 4) :
    ∃ i < 12, Nonempty (G ≃g Rg i) := by
  let e : X ≃ Fin 12 := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin 12) := G.comap e.symm
  let φ : G' ≃g G := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  have htf' : TriFree G' := fun a b c h1 h2 h3 => htf _ _ _ h1 h2 h3
  have hdeg' : ∀ x, G'.degree x = 4 := by
    intro x
    rw [← hdeg (e.symm x), ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      SimpleGraph.neighborFinset_eq_filter, Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp e.symm (fun y => if G.Adj (e.symm x) y then 1 else 0)
  obtain ⟨i, hi, ⟨ψ⟩⟩ := fact_8_1_fin G' htf' hdeg'
  exact ⟨i, hi, ⟨φ.symm.trans ψ⟩⟩

end ZoomN3
