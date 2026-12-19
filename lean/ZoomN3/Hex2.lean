/-
Lemma 3.4 (paper Lemma 2.6): in a triangle-free graph the frames of order 2 are exactly the indicator
vectors of hexagon frames.  Core: a triangle-free 2-regular graph on 6 vertices is a 6-cycle.
-/
import ZoomN3.Prelim

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ZoomN3

section TwoRegular
variable {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V)

/-- `B` is 2-regular, in the form "the neighbourhood is a pair". -/
def TwoReg : Prop := ∀ v, ∃ a b, a ≠ b ∧ ∀ u, B.Adj v u ↔ (u = a ∨ u = b)

variable {B}

theorem TwoReg.other (h : TwoReg B) {v s : V} (hs : B.Adj v s) :
    ∃ t, t ≠ s ∧ ∀ u, B.Adj v u ↔ (u = s ∨ u = t) := by
  obtain ⟨a, b, hab, hv⟩ := h v
  rcases (hv s).mp hs with rfl | rfl
  · exact ⟨b, hab.symm, hv⟩
  · exact ⟨a, hab, fun u => (hv u).trans or_comm⟩

theorem TwoReg.pair (h : TwoReg B) {v s t : V} (hs : B.Adj v s) (ht : B.Adj v t) (hst : s ≠ t) :
    ∀ u, B.Adj v u ↔ (u = s ∨ u = t) := by
  obtain ⟨t', -, hv⟩ := h.other hs
  rcases (hv t).mp ht with rfl | rfl
  · exact absurd rfl hst
  · exact hv

/-- A proper subset closed under adjacency misses at least three vertices. -/
theorem TwoReg.closed_card (h : TwoReg B) (S : Finset V)
    (hcl : ∀ v ∈ S, ∀ u, B.Adj v u → u ∈ S) (p : V) (hp : p ∉ S) :
    S.card + 3 ≤ Fintype.card V := by
  obtain ⟨p1, p2, h12, hN⟩ := h p
  have a1 : B.Adj p p1 := (hN p1).mpr (Or.inl rfl)
  have a2 : B.Adj p p2 := (hN p2).mpr (Or.inr rfl)
  have n1 : p1 ∉ S := fun hh => hp (hcl p1 hh p a1.symm)
  have n2 : p2 ∉ S := fun hh => hp (hcl p2 hh p a2.symm)
  have hT : ({p, p1, p2} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, p1, p2, a1.ne, a2.ne, h12, rfl⟩
  have hd : Disjoint S {p, p1, p2} := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact hp hx
    · exact n1 hx
    · exact n2 hx
  have := Finset.card_le_univ (S ∪ {p, p1, p2})
  rw [Finset.card_union_of_disjoint hd, hT] at this
  exact this

theorem exists_notMem_of_card_lt (S : Finset V) (h : S.card < Fintype.card V) : ∃ p, p ∉ S := by
  by_contra hh
  push Not at hh
  have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hh
  rw [this, Finset.card_univ] at h
  exact lt_irrefl _ h

set_option maxHeartbeats 2000000 in
/-- A triangle-free 2-regular graph on six vertices is a 6-cycle. -/
theorem hex_of_twoReg (hcard : Fintype.card V = 6) (htf : TriFree B) (h : TwoReg B) :
    ∃ g : Fin 6 → V, Function.Injective g ∧ ∀ i j, B.Adj (g i) (g j) ↔ hexAdj i j := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s0⟩ := hne
  obtain ⟨a, b, hab, hs0⟩ := h s0
  have s0a : B.Adj s0 a := (hs0 a).mpr (Or.inl rfl)
  have s0b : B.Adj s0 b := (hs0 b).mpr (Or.inr rfl)
  obtain ⟨a', ha's0, ha⟩ := h.other s0a.symm
  obtain ⟨b', hb's0, hb⟩ := h.other s0b.symm
  have aa' : B.Adj a a' := (ha a').mpr (Or.inr rfl)
  have bb' : B.Adj b b' := (hb b').mpr (Or.inr rfl)
  have nab : ¬ B.Adj a b := fun hh => htf s0 a b s0a hh s0b
  have a'b : a' ≠ b := fun e => nab (e ▸ aa')
  have b'a : b' ≠ a := fun e => nab (e ▸ bb').symm
  by_cases h1 : a' = b'
  · subst h1
    have ha' := h.pair aa'.symm bb'.symm hab
    have hcl : ∀ v ∈ ({s0, a, b, a'} : Finset V), ∀ u, B.Adj v u → u ∈ ({s0, a, b, a'} : Finset V) := by
      intro v hv u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · rcases (hs0 u).mp hu with rfl | rfl <;> simp
      · rcases (ha u).mp hu with rfl | rfl <;> simp
      · rcases (hb u).mp hu with rfl | rfl <;> simp
      · rcases (ha' u).mp hu with rfl | rfl <;> simp
    have hS : ({s0, a, b, a'} : Finset V).card = 4 := by
      simp [Finset.card_insert_of_notMem, s0a.ne, s0b.ne, ha's0.symm, hab, aa'.ne, a'b.symm]
    obtain ⟨p, hp⟩ := exists_notMem_of_card_lt ({s0, a, b, a'} : Finset V) (by omega)
    have := h.closed_card _ hcl p hp
    omega
  · obtain ⟨z, hza, ha'⟩ := h.other aa'.symm
    have a'z : B.Adj a' z := (ha' z).mpr (Or.inr rfl)
    have zs0 : z ≠ s0 := fun e => by
      rcases (hs0 a').mp (e ▸ a'z).symm with h' | h'
      · exact aa'.ne h'.symm
      · exact a'b h'
    have zb : z ≠ b := fun e => by
      rcases (hb a').mp (e ▸ a'z).symm with h' | h'
      · exact ha's0 h'
      · exact h1 h'
    by_cases h2 : z = b'
    · subst h2
      have hz := h.pair bb'.symm a'z.symm a'b.symm
      have hcl : ∀ v ∈ ({s0, a, b, a', z} : Finset V), ∀ u, B.Adj v u →
          u ∈ ({s0, a, b, a', z} : Finset V) := by
        intro v hv u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · rcases (hs0 u).mp hu with rfl | rfl <;> simp
        · rcases (ha u).mp hu with rfl | rfl <;> simp
        · rcases (hb u).mp hu with rfl | rfl <;> simp
        · rcases (ha' u).mp hu with rfl | rfl <;> simp
        · rcases (hz u).mp hu with rfl | rfl <;> simp
      have hS : ({s0, a, b, a', z} : Finset V).card = 5 := by
        simp [Finset.card_insert_of_notMem, s0a.ne, s0b.ne, ha's0.symm, hab, aa'.ne, a'b.symm,
          zs0.symm, hza.symm, zb.symm, a'z.ne]
      obtain ⟨p, hp⟩ := exists_notMem_of_card_lt ({s0, a, b, a', z} : Finset V) (by omega)
      have := h.closed_card _ hcl p hp
      omega
    · obtain ⟨y, hyb, hb'⟩ := h.other bb'.symm
      have b'y : B.Adj b' y := (hb' y).mpr (Or.inr rfl)
      have hy : y = z := by
        by_contra hyz
        have y1 : y ≠ s0 := fun e => by
          rcases (hs0 b').mp (e ▸ b'y).symm with h' | h'
          · exact b'a h'
          · exact bb'.ne h'.symm
        have y2 : y ≠ a := fun e => by
          rcases (ha b').mp (e ▸ b'y).symm with h' | h'
          · exact hb's0 h'
          · exact h1 h'.symm
        have y3 : y ≠ a' := fun e => by
          rcases (ha' b').mp (e ▸ b'y).symm with h' | h'
          · exact b'a h'
          · exact h2 h'.symm
        have hc7 : ({s0, a, b, a', b', z, y} : Finset V).card = 7 := by
          simp [Finset.card_insert_of_notMem, s0a.ne, ha's0.symm, zs0.symm, hb's0.symm, s0b.ne, aa'.ne, hza.symm, b'a.symm, hab, a'z.ne, h1, a'b, h2, zb, bb'.ne.symm, s0a.ne.symm, ha's0, zs0, hb's0, s0b.ne.symm, aa'.ne.symm, hza, b'a, hab.symm, a'z.ne.symm, Ne.symm h1, a'b.symm, Ne.symm h2, zb.symm, bb'.ne, y1, y2, y3, hyb, hyz, b'y.ne,
            y1.symm, y2.symm, y3.symm, hyb.symm, Ne.symm hyz, b'y.ne.symm]
        have := Finset.card_le_univ ({s0, a, b, a', b', z, y} : Finset V)
        rw [hc7] at this
        omega
      rw [hy] at hb' b'y
      have hz := h.pair a'z.symm b'y.symm h1
      refine ⟨![s0, a, a', z, b', b], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by simp [s0a.ne, ha's0.symm, zs0.symm, hb's0.symm, s0b.ne, aa'.ne, hza.symm, b'a.symm, hab, a'z.ne, h1, a'b, h2, zb, bb'.ne.symm, s0a.ne.symm, ha's0, zs0, hb's0, s0b.ne.symm, aa'.ne.symm, hza, b'a, hab.symm, a'z.ne.symm, Ne.symm h1, a'b.symm, Ne.symm h2, zb.symm, bb'.ne])
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [hexAdj, hs0, ha, ha', hz, hb', hb, s0a.ne, ha's0.symm, zs0.symm, hb's0.symm, s0b.ne, aa'.ne, hza.symm, b'a.symm, hab, a'z.ne, h1, a'b, h2, zb, bb'.ne.symm, s0a.ne.symm, ha's0, zs0, hb's0, s0b.ne.symm, aa'.ne.symm, hza, b'a, hab.symm, a'z.ne.symm, Ne.symm h1, a'b.symm, Ne.symm h2, zb.symm, bb'.ne]

end TwoRegular

end ZoomN3


namespace ZoomN3

open Classical in
/-- A hexagon frame: an induced 6-cycle on which every vertex has exactly two neighbours. -/
def IsHexFrame {V : Type*} [Fintype V] (H : SimpleGraph V) (h : Fin 6 → V) : Prop :=
  (∀ i j, H.Adj (h i) (h j) ↔ hexAdj i j) ∧
    ∀ v, (Finset.univ.filter fun i => H.Adj v (h i)).card = 2

open Classical in
/-- **Lemma 3.4**: in a triangle-free graph the frames of order 2 are exactly the indicator
vectors of the hexagon frames. -/
theorem frame_two_iff {V : Type*} [Fintype V] (H : SimpleGraph V) (htf : TriFree H) (c : V → ℕ) :
    IsFrame H 2 c ↔ ∃ h : Fin 6 → V, IsHexFrame H h ∧ c = cnt h := by
  constructor
  · intro hc
    have hcard : Fintype.card (Σ v : V, Fin (c v)) = 6 := by rw [card_blowup, hc.1]
    have h2 : TwoReg (blowup H c) := by
      intro s
      have hd : (Finset.univ.filter fun u => (blowup H c).Adj s u).card = 2 := by
        rw [Finset.card_filter]
        have := wdeg_blowup_one H c s
        rw [hc.2] at this
        rw [← this]
        unfold wdeg
        exact Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
      obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hd
      refine ⟨a, b, hab, fun u => ?_⟩
      have : u ∈ (Finset.univ.filter fun u => (blowup H c).Adj s u) ↔ u ∈ ({a, b} : Finset _) := by
        rw [he]
      simpa using this
    obtain ⟨g, ginj, gadj⟩ := hex_of_twoReg hcard (blowup_triFree htf c) h2
    have gbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨ginj, by simp [hcard]⟩
    have hcnt : c = cnt (fun i => (g i).1) := by
      funext v
      unfold cnt
      show c v = ∑ i, if ((Equiv.ofBijective g gbij) i).1 = v then 1 else 0
      rw [Equiv.sum_comp (Equiv.ofBijective g gbij) (fun s => if s.1 = v then 1 else 0)]
      simp only [Fintype.sum_sigma]
      rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (by simp)]
      simp
    refine ⟨fun i => (g i).1, ⟨fun i j => gadj i j, fun v => ?_⟩, hcnt⟩
    rw [← wdeg_cnt, ← hcnt, hc.2]
  · rintro ⟨h, ⟨-, h2⟩, rfl⟩
    refine ⟨by rw [sum_cnt]; simp, fun v => ?_⟩
    rw [wdeg_cnt]
    exact h2 v

/-- Lemma 3.5 in the form used later: a hexagon frame or a frame of order 4. -/
theorem lemma_3_5' {V : Type*} [Fintype V] (H : SimpleGraph V) (hn : NormalForm H)
    (hD : ¬ PropD H 4) : (∃ h, IsHexFrame H h) ∨ (∃ c, IsFrame H 4 c) := by
  rcases lemma_3_5 H hn hD with ⟨c, hc⟩ | h
  · obtain ⟨h, hh, -⟩ := (frame_two_iff H hn.2.1.1 c).mp hc
    exact Or.inl ⟨h, hh⟩
  · exact Or.inr h

end ZoomN3
