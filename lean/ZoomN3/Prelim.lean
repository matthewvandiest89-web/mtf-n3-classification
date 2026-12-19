/-
§3 preliminaries completed: uniqueness of the twin quotient (Lemma 3.1), "violating D_m = near-frame"
(§1), Lemma 3.4 (frames of order 2 are hexagon frames), Lemma 3.5.
-/
import ZoomN3.Tight

set_option linter.deprecated false

namespace ZoomN3

/-! ### Lemma 3.1: the twin quotient is determined -/

theorem twinQuotient_unique {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (hH : TwinFree H) (hb : IsBlowupOf G H) : Nonempty (twinQuotient G ≃g H) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hb
  let f : V → W := fun v => (e v).1
  have hadj : ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y) := fun x y => e.map_rel_iff.symm
  have hsurj : Function.Surjective f := fun w =>
    ⟨e.symm ⟨w, ⟨0, hm w⟩⟩, by simp [f]⟩
  have htw : ∀ x y, Twins G x y ↔ f x = f y := by
    intro x y
    constructor
    · intro h
      refine hH _ _ fun z => ?_
      obtain ⟨z', rfl⟩ := hsurj z
      rw [← hadj, ← hadj]
      exact h z'
    · intro h z
      rw [hadj, hadj, h]
  let g : Quotient (twinSetoid G) → W := Quotient.lift f fun a b h => (htw a b).mp h
  have gbij : Function.Bijective g := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ x => ?_
      induction y using Quotient.inductionOn with | _ y => ?_
      intro h
      exact Quotient.sound ((htw x y).mpr h)
    · intro w
      obtain ⟨v, rfl⟩ := hsurj w
      exact ⟨Quotient.mk _ v, rfl⟩
  refine ⟨⟨Equiv.ofBijective g gbij, ?_⟩⟩
  intro x y
  induction x using Quotient.inductionOn with | _ x => ?_
  induction y using Quotient.inductionOn with | _ y => ?_
  exact (hadj x y).symm

/-! ### Sequences and multiplicity vectors -/

open Classical in
/-- Every multiplicity vector with `Σ c = n` is the counting vector of a sequence of length `n`. -/
theorem exists_seq_of_cnt {V : Type*} [Fintype V] (c : V → ℕ) (n : ℕ) (hc : ∑ v, c v = n) :
    ∃ x : Fin n → V, cnt x = c := by
  have hcard : Fintype.card (Σ v : V, Fin (c v)) = n := by rw [card_blowup, hc]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j => (e.symm j).1, funext fun v => ?_⟩
  unfold cnt
  rw [← Equiv.sum_comp e (fun j => if (e.symm j).1 = v then 1 else 0)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (by simp)]
  simp

open Classical in
/-- "A sequence violating `D_m` is the same thing as a near-frame of order `m`." -/
theorem not_propD_iff_nearFrame {V : Type*} [Fintype V] (H : SimpleGraph V) (k : ℕ) :
    ¬ PropD H k ↔ ∃ m, 1 ≤ m ∧ m ≤ k ∧ ∃ c, IsNearFrame H m c := by
  unfold PropD
  constructor
  · intro h
    push Not at h
    obtain ⟨m, h1, h2, x, hx⟩ := h
    refine ⟨m, h1, h2, cnt x, by rw [sum_cnt]; simp, fun v => ?_⟩
    rw [wdeg_cnt]
    have := hx v
    convert Nat.lt_succ_iff.mp this
  · rintro ⟨m, h1, h2, c, hc1, hc2⟩ h
    obtain ⟨x, rfl⟩ := exists_seq_of_cnt c (3 * m) hc1
    obtain ⟨v, hv⟩ := h m h1 h2 x
    have := hc2 v
    rw [wdeg_cnt] at this
    have e : (Finset.univ.filter fun i => H.Adj v (x i)).card =
        (Finset.univ.filter fun i => H.Adj v (x i)).card := by congr
    omega

/-- **Lemma 3.5.** -/
theorem lemma_3_5 {V : Type*} [Fintype V] (H : SimpleGraph V) (hn : NormalForm H)
    (hD : ¬ PropD H 4) : (∃ c, IsFrame H 2 c) ∨ (∃ c, IsFrame H 4 c) := by
  obtain ⟨m, h1, h2, c, hc⟩ := (not_propD_iff_nearFrame H 4).mp hD
  obtain ⟨w, hw⟩ := hn.2.2
  have hf := hc.isFrame H hw
  obtain ⟨t, ht⟩ := hf.even H
  have : m = 2 ∨ m = 4 := by omega
  rcases this with rfl | rfl
  · exact Or.inl ⟨c, hf⟩
  · exact Or.inr ⟨c, hf⟩

end ZoomN3
