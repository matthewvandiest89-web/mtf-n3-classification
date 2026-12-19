/-
Computation C5 for the Chvátal pattern `R4` (Lemma 8.6): a host `H` of a Chvátal frame is the graph
`D(𝒫)` on the types, adjacency = disjointness, for a set `𝒫` of the 8 port types.  The certificates
for the 256 graphs `D(𝒫)` are in `CertsC5R4.lean`.
-/
import ZoomN3.C5Check
import ZoomN3.C2Check

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ZoomN3

open Finset Classical

/-! ### The graphs `D(𝒫)` -/

def nbh4 : List ℕ := (List.range 12).map (nbm 4)
def ports4 : List ℕ := (typesV 4 0).filter fun T => !nbh4.contains T

/-- the vertex list of `D(𝒫)`: the 12 neighbourhoods, then the port types in `P` -/
def LP (P : ℕ) : List ℕ := nbh4 ++ ((List.range 8).filter P.testBit).map (ports4.getD · 0)

def dB (P : ℕ) (a b : ℕ) : Bool := (LP P).getD a 0 &&& (LP P).getD b 0 == 0

def DPg (P : ℕ) : SimpleGraph (Fin (LP P).length) := bgraph (LP P).length (dB P)

theorem r4_facts : (tpL 4).length = 0 ∧ ports4.length = 8 ∧
    (∀ x < 12, ∀ x' < 12, nbm 4 x = nbm 4 x' → x = x') ∧
    (∀ A ∈ typesV 4 0, ∀ B ∈ typesV 4 0, ∀ C ∈ typesV 4 0,
      A &&& B = 0 → A &&& C = 0 → B &&& C = 0 → False) ∧
    (∀ P < 256, (LP P).Nodup) := by decide +kernel

/-! ### Lemma 8.6 -/

theorem enc_empty : enc ∅ = 0 := by simp [enc, maskL]

theorem disj_iff_land (S S' : Finset (Fin 12)) : Disjoint S S' ↔ enc S &&& enc S' = 0 := by
  rw [← enc_inter, disjoint_iff_inter_eq_empty]
  constructor
  · intro h; rw [h, enc_empty]
  · intro h; exact enc_inj (h.trans enc_empty.symm)


section Chvatal
variable {V : Type} [Fintype V] {H : SimpleGraph V} (D : F4Data H) (hi : D.i = 4)
include hi

theorem mmask_R4 : mmask D = 0 := by
  have : (tpL D.i).length = 0 := by rw [hi]; exact r4_facts.1
  simp [mmask, this, maskL]

theorem T_mem_types4 (htf : TriFree H) (y : V) : enc (D.T y) ∈ typesV 4 0 := by
  have := T_mem_types D htf y
  rwa [mmask_R4 D hi, hi] at this

/-- **Lemma 8.6 (a)** -/
theorem chv_adj_iff (hm : IsMTF H) {y z : V} (hyz : y ≠ z) :
    H.Adj y z ↔ Disjoint (D.T y) (D.T z) := by
  refine ⟨D.disj_of_adj hm.1, fun hd => ?_⟩
  by_contra hna
  obtain ⟨w, hyw, hzw, hw⟩ := D.common hm hyz hna hd
  have d1 := D.disj_of_adj hm.1 hyw
  have d2 := D.disj_of_adj hm.1 hzw
  rw [disj_iff_land] at hd d1 d2
  exact r4_facts.2.2.2.1 _ (T_mem_types4 D hi hm.1 y) _ (T_mem_types4 D hi hm.1 z) _
    (T_mem_types4 D hi hm.1 w) hd d1 d2

/-- **Lemma 8.6 (b)**: the type determines the vertex -/
theorem chv_T_inj (hn : NormalForm H) {y z : V} (h : D.T y = D.T z) : y = z := by
  by_contra hyz
  have hm := hn.2.1
  have nd : ∀ y, ¬ Disjoint (D.T y) (D.T y) := fun y hd => by
    have := D.card_T y; rw [disjoint_self.mp hd] at this; simp at this
  apply hyz
  refine hn.1 y z fun w => ?_
  by_cases hwy : w = y
  · subst hwy
    simp only [H.loopless.irrefl w, false_iff]
    rw [H.adj_comm, chv_adj_iff D hi hm hyz, h]; exact nd z
  by_cases hwz : w = z
  · subst hwz
    simp only [H.loopless.irrefl w, iff_false]
    rw [chv_adj_iff D hi hm hyz, h]; exact nd w
  rw [chv_adj_iff D hi hm (fun e => hwy e.symm), chv_adj_iff D hi hm (fun e => hwz e.symm), h]

/-- the port types that occur -/
noncomputable def Pm : ℕ :=
  maskL ((List.range 8).filter fun j => decide (∃ y, enc (D.T y) = ports4.getD j 0))

theorem Pm_lt : Pm D < 256 := maskL_lt (n := 8) fun u hu => by simp at hu; exact hu.1

theorem mem_LP (htf : TriFree H) (y : V) : enc (D.T y) ∈ LP (Pm D) := by
  unfold LP
  by_cases hN : enc (D.T y) ∈ nbh4
  · exact List.mem_append_left _ hN
  · apply List.mem_append_right
    have hp : enc (D.T y) ∈ ports4 := by
      rw [ports4, List.mem_filter]
      exact ⟨T_mem_types4 D hi htf y, by simpa using hN⟩
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hp
    have hj8 : j < 8 := by rw [r4_facts.2.1] at hj; exact hj
    refine List.mem_map.mpr ⟨j, ?_, by rw [List.getD_eq_getElem _ _ hj, e]⟩
    simp only [List.mem_filter, List.mem_range, hj8, true_and, Pm, testBit_maskL,
      decide_eq_true_eq]
    exact ⟨y, by rw [List.getD_eq_getElem _ _ hj, e]⟩

theorem all_LP {e : ℕ} (he : e ∈ LP (Pm D)) : ∃ y, enc (D.T y) = e := by
  unfold LP at he
  rcases List.mem_append.mp he with h | h
  · simp only [nbh4, List.mem_map, List.mem_range] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨D.vtx ⟨x, hx⟩, ?_⟩
    rw [enc_T_vtx, hi]
  · simp only [List.mem_map, List.mem_filter, List.mem_range, Pm, testBit_maskL,
      decide_eq_true_eq] at h
    obtain ⟨j, ⟨-, -, y, hy⟩, rfl⟩ := h
    exact ⟨y, hy⟩

/-- **Lemma 8.6 (b)**: `H ≅ D(𝒫)` -/
noncomputable def chvIso (hn : NormalForm H) : H ≃g DPg (Pm D) := by
  let L := LP (Pm D)
  let f : V → Fin L.length := fun y =>
    ⟨L.idxOf (enc (D.T y)), List.idxOf_lt_length_of_mem (mem_LP D hi hn.2.1.1 y)⟩
  have hget : ∀ y, L.getD (f y) 0 = enc (D.T y) := fun y => by
    simp only [f]
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem (mem_LP D hi hn.2.1.1 y))]
    exact List.getElem_idxOf _
  have finj : Function.Injective f := fun y z h => by
    have := congrArg (fun a : Fin L.length => L.getD a 0) h
    simp only [hget] at this
    exact chv_T_inj D hi hn (enc_inj this)
  have fsurj : Function.Surjective f := fun a => by
    obtain ⟨y, hy⟩ := all_LP D hi (List.getElem_mem a.2)
    refine ⟨y, Fin.ext ?_⟩
    simp only [f, hy]
    exact (r4_facts.2.2.2.2 _ (Pm_lt D hi)).idxOf_getElem _ _
  refine ⟨Equiv.ofBijective f ⟨finj, fsurj⟩, ?_⟩
  intro y z
  change symB (dB (Pm D)) (f y) (f z) = true ↔ H.Adj y z
  have hget' : ∀ y, (LP (Pm D)).getD (f y) 0 = enc (D.T y) := hget
  simp only [symB, dB, hget', Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq]
  rw [Nat.land_comm (enc (D.T z)), or_self, ← disj_iff_land]
  constructor
  · rintro ⟨hne, hd⟩
    have hyz : y ≠ z := fun e => hne (by rw [e])
    exact (chv_adj_iff D hi hn.2.1 hyz).mpr hd
  · intro h
    have hyz : y ≠ z := fun e => by rw [e] at h; exact H.loopless.irrefl _ h
    exact ⟨fun e => hyz (finj (Fin.ext e)), (chv_adj_iff D hi hn.2.1 hyz).mp h⟩

end Chvatal

/-! ### Certificates for the graphs `D(𝒫)` -/

inductive C5c where
  /-- a near-frame `c` of order `m` with a deficient vertex `y`: no positive point -/
  | nopos (m : ℕ) (c : List ℕ) (y : ℕ)
  /-- a hexagon frame -/
  | hex (h : List ℕ)
  /-- an isomorphism onto `X16` -/
  | iso (π : List ℕ)
  deriving DecidableEq

def hexAdjN (k l : ℕ) : Bool := l == (k + 1) % 6 || k == (l + 1) % 6

def cert4OK (n : ℕ) (b : ℕ → ℕ → Bool) : C5c → Bool
  | .nopos m c y => Nat.blt y n && Nat.beq (sumB n (lst c)) (3 * m) &&
      (allB n fun v => Nat.ble (nbrSum n (symB b) (lst c) v) m) &&
      Nat.blt (nbrSum n (symB b) (lst c) y) m
  | .hex h => h.length == 6 && h.all (fun x => decide (x < n)) &&
      (allB 6 fun k => allB 6 fun l => symB b (h.getD k 0) (h.getD l 0) == hexAdjN k l) &&
      allB n fun v => ((List.range 6).filter fun k => symB b v (h.getD k 0)).length == 2
  | .iso π => isoB n 16 (symB b) (symB x16B) (lst π)

theorem IsHexFrame.of_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') {h : Fin 6 → V} (hh : IsHexFrame G h) :
    IsHexFrame G' (fun k => e (h k)) := by
  refine ⟨fun i j => by rw [e.map_rel_iff]; exact hh.1 i j, fun v => ?_⟩
  have := hh.2 (e.symm v)
  convert this using 3
  rw [← e.map_rel_iff]; simp

theorem cert4OK_sound {n : ℕ} {b : ℕ → ℕ → Bool} {c : C5c} (h : cert4OK n b c = true) :
    (∃ g, IsHexFrame (bgraph n b) g) ∨ (¬ ∃ w : Fin n → ℚ, PosPoint (bgraph n b) w) ∨
      Nonempty (bgraph n b ≃g X16) := by
  cases c with
  | nopos m c y =>
    simp only [cert4OK, Bool.and_eq_true, Nat.blt_eq, allB_iff, Nat.ble_eq] at h
    obtain ⟨⟨⟨hy, h1⟩, h2⟩, h3⟩ := h
    exact Or.inr (Or.inl (not_nf_of_nopos hy (Nat.eq_of_beq_eq_true h1) h2 h3))
  | iso π => exact Or.inr (Or.inr (iso_of h))
  | hex hl =>
    simp only [cert4OK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
      allB_iff] at h
    obtain ⟨⟨⟨hlen, hlt⟩, hadj⟩, hcnt⟩ := h
    have hlt' : ∀ k, k < 6 → hl.getD k 0 < n := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hlt _ (List.getElem_mem _)
    refine Or.inl ⟨fun k => ⟨hl.getD k 0, hlt' k k.2⟩, fun i j => ?_, fun v => ?_⟩
    · rw [bgraph_adj]
      simp only
      rw [hadj i i.2 j j.2]
      simp only [hexAdjN, hexAdj, Bool.or_eq_true, beq_iff_eq]
    · have := hcnt v v.2
      rw [len_filter_range_card] at this
      convert this using 2
      ext q; simp [bgraph_adj]

end ZoomN3
