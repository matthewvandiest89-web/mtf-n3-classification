/-
Forward direction of Theorem B, last step (second half of the proof of Theorem B (2)):
a twin-free MTF graph with a positive point in `P_H` and a *strict hexagon frame* is a strict tower.
-/
import ZoomN3.Tower

set_option linter.deprecated false

namespace ZoomN3

open Finset Sum

universe u

/-- A strict hexagon frame (§1): an induced 6-cycle `h 0 … h 5` such that every other vertex is
adjacent, on the cycle, to exactly an antipodal pair `h k, h (k+3)`. -/
structure IsStrictHexFrame {V : Type u} (H : SimpleGraph V) (h : Fin 6 → V) : Prop where
  inj : Function.Injective h
  adj : ∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j
  strict : ∀ v, (∀ i, v ≠ h i) → ∃ k : Fin 3, ∀ i, H.Adj v (h i) ↔ k.val = i.val % 3

theorem tower_strictHexFrame {M : Type u} (L : SimpleGraph M) (p : M → Fin 3) :
    IsStrictHexFrame (tower L p) inl where
  inj := Sum.inl_injective
  adj := fun _ _ => Iff.rfl
  strict := by
    rintro (i | m) hv
    · exact absurd rfl (hv i)
    · exact ⟨p m, fun _ => Iff.rfl⟩

section Iso
variable {V W : Type*} [Fintype V] [Fintype W]

theorem wdeg_iso {K : Type*} [Semiring K] {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (w : W → K) (v : V) : wdeg G (fun u => w (e u)) v = wdeg G' w (e v) := by
  classical
  unfold wdeg
  rw [← Equiv.sum_comp e.toEquiv]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj v u
  · have h' : G'.Adj (e v) (e.toEquiv u) := e.map_rel_iff.mpr h
    rw [if_pos h, if_pos h']; rfl
  · have h' : ¬ G'.Adj (e v) (e.toEquiv u) := fun h' => h (e.map_rel_iff.mp h')
    rw [if_neg h, if_neg h']

theorem posPoint_iso {K : Type*} [Field K] [LinearOrder K] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {w : W → K} (hw : PosPoint G' w) : PosPoint G (fun u => w (e u)) := by
  refine ⟨fun v => hw.1 (e v), ?_, fun v => ?_⟩
  · rw [← hw.2.1]
    exact Equiv.sum_comp e.toEquiv w
  · rw [wdeg_iso]
    exact hw.2.2 (e v)

end Iso

theorem hex_antipodal_nonadj : ∀ k : Fin 3,
    ¬ hexAdj ⟨k.val, by omega⟩ ⟨k.val + 3, by omega⟩ := by decide
theorem hex_antipodal_common : ∀ k : Fin 3, ∀ j : Fin 6,
    hexAdj ⟨k.val, by omega⟩ j → hexAdj ⟨k.val + 3, by omega⟩ j → False := by decide

/-- **Strict frame ⇒ strict tower** (proof of Theorem B (2), second half; also used in
Theorem 7.9). -/
theorem strictFrame_isStrictTower {V : Type u} [Fintype V] (H : SimpleGraph V) (htf : TwinFree H)
    (hm : IsMTF H) {w : V → ℚ} (hw : PosPoint H w) {h : Fin 6 → V} (hf : IsStrictHexFrame H h) :
    IsStrictTower H := by
  classical
  let M := {v : V // ∀ i, v ≠ h i}
  let L : SimpleGraph M := H.comap Subtype.val
  have hex : ∀ m : M, ∃ k : Fin 3, ∀ i, H.Adj m.1 (h i) ↔ k.val = i.val % 3 :=
    fun m => hf.strict m.1 m.2
  choose p hp using hex
  let φ : Fin 6 ⊕ M → V := Sum.elim h Subtype.val
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (i | m) (j | m') e
      · exact congrArg inl (hf.inj e)
      · exact absurd (show m'.1 = h i from e.symm) (m'.2 i)
      · exact absurd (show m.1 = h j from e) (m.2 j)
      · exact congrArg inr (Subtype.ext e)
    · intro v
      by_cases hv : ∃ i, v = h i
      · obtain ⟨i, rfl⟩ := hv
        exact ⟨inl i, rfl⟩
      · exact ⟨inr ⟨v, fun i e => hv ⟨i, e⟩⟩, rfl⟩
  have hadj : ∀ x y, H.Adj (φ x) (φ y) ↔ (tower L p).Adj x y := by
    rintro (i | m) (j | m')
    · exact hf.adj i j
    · show H.Adj (h i) m'.1 ↔ (p m').val = i.val % 3
      rw [H.adj_comm, hp]
    · exact hp m j
    · exact Iff.rfl
  let e : tower L p ≃g H := { toEquiv := Equiv.ofBijective φ hφ, map_rel_iff' := hadj _ _ }
  have hd : IsTowerDatum L p := by
    refine ⟨fun a b c h1 h2 h3 => hm.1 a.1 b.1 c.1 h1 h2 h3, ?_, ?_, ?_, ?_⟩
    · intro m m' hmm e'
      have k3 : (p m).val < 6 := by have := (p m).2; omega
      have h1 : H.Adj m.1 (h ⟨(p m).val, k3⟩) :=
        (hp m _).mpr (Nat.mod_eq_of_lt (p m).2).symm
      have h2 : H.Adj m'.1 (h ⟨(p m).val, k3⟩) :=
        (hp m' _).mpr (by rw [← e']; exact (Nat.mod_eq_of_lt (p m).2).symm)
      exact hm.1 m.1 m'.1 _ hmm h2 h1
    · intro k
      have hna : ¬ H.Adj (h ⟨k.val, by omega⟩) (h ⟨k.val + 3, by omega⟩) :=
        fun h' => hex_antipodal_nonadj k ((hf.adj _ _).mp h')
      have hne : h ⟨k.val, by omega⟩ ≠ h ⟨k.val + 3, by omega⟩ := by
        intro e'
        have := congrArg Fin.val (hf.inj e')
        simp at this
      obtain ⟨v, h1, h2⟩ := hm.2 _ _ hne hna
      have hv : ∀ i, v ≠ h i := by
        rintro i rfl
        exact hex_antipodal_common k i ((hf.adj _ _).mp h1) ((hf.adj _ _).mp h2)
      refine ⟨⟨v, hv⟩, ?_⟩
      have := (hp ⟨v, hv⟩ ⟨k.val, by omega⟩).mp h1.symm
      simp only [Nat.mod_eq_of_lt k.2] at this
      exact Fin.ext this
    · intro m m' hna hpp
      have hne : m.1 ≠ m'.1 := fun e' => hpp (by rw [Subtype.ext e'])
      obtain ⟨v, h1, h2⟩ := hm.2 m.1 m'.1 hne hna
      have hv : ∀ i, v ≠ h i := by
        rintro i rfl
        exact hpp (Fin.ext (((hp m i).mp h1).trans ((hp m' i).mp h2).symm))
      exact ⟨⟨v, hv⟩, h1, h2⟩
    · intro m m' hpp hnb
      refine Subtype.ext (htf m.1 m'.1 fun z => ?_)
      by_cases hz : ∃ i, z = h i
      · obtain ⟨i, rfl⟩ := hz
        rw [hp m i, hp m' i, hpp]
      · exact hnb ⟨z, fun i e' => hz ⟨i, e'⟩⟩
  have hpos : PosPoint (tower L p) (fun x => w (e x)) := posPoint_iso e hw
  exact ⟨M, inferInstance, L, p, hd, ⟨_, ((tower_posPoint_iff _).mp hpos).1⟩, ⟨e.symm⟩⟩

end ZoomN3
