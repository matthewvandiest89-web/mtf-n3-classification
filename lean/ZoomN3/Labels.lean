/-
`D_m` applied to a list of labels (paper Appendix A.1, "`D_m` on labels").

Labels `x 0, …, x (3m−1)` are vertices of `H` (possibly equal).  If `K` is a graph of *known* edges
among the labels, the labels adjacent to a fixed vertex form a `K`-independent set (`H` is
triangle-free).  So `D_m` gives a vertex adjacent to a `K`-independent set of `≥ m + 1` labels, and a
kernel-checked certificate `labelCert` lists sets `T` one of which every such set contains.
-/
import ZoomN3.V1
import ZoomN3.C1Search

namespace ZoomN3

open Finset

/-- labels in the mask `S` -/
def bits (N S : ℕ) : List ℕ := (List.range N).filter S.testBit

/-- `S` is independent in the known-edge graph `K` -/
def indepK (K : ℕ → ℕ → Bool) (N S : ℕ) : Bool :=
  (bits N S).all fun i => (bits N S).all fun j => !K i j

/-- every `K`-independent mask with `≥ m + 1` labels contains one of the sets `Ts` -/
def labelCert (K : ℕ → ℕ → Bool) (N m : ℕ) (Ts : List (List ℕ)) : Bool :=
  (List.range (2 ^ N)).all fun S =>
    !(indepK K N S) || decide ((bits N S).length < m + 1) || Ts.any fun T => T.all S.testBit

/-- known edges from a list of pairs -/
def Kof (E : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  E.any fun e => (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)

theorem Kof_sound {V : Type} {H : SimpleGraph V} {x : ℕ → V} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, H.Adj (x e.1) (x e.2)) {i j : ℕ} (h : Kof E i j = true) : H.Adj (x i) (x j) := by
  simp only [Kof, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · subst h1 h2; exact hE e he
  · subst h1 h2; exact (hE e he).symm

variable {V : Type} {H : SimpleGraph V}

/-- **`D_m` on labels.** -/
theorem dm_labels {m : ℕ} (hD : PropD H m) (hm : 1 ≤ m) (htf : TriFree H) (x : ℕ → V)
    (K : ℕ → ℕ → Bool) (hK : ∀ i j, K i j = true → H.Adj (x i) (x j)) (Ts : List (List ℕ))
    (hc : labelCert K (3 * m) m Ts = true) : ∃ v, ∃ T ∈ Ts, ∀ t ∈ T, H.Adj v (x t) := by
  classical
  obtain ⟨v, hv⟩ := hD m hm le_rfl fun i => x i.val
  set F : Finset (Fin (3 * m)) := univ.filter fun i => H.Adj v (x i.val) with hF
  let F' : Finset ℕ := F.map ⟨Fin.val, Fin.val_injective⟩
  let S : ℕ := maskL F'.toList
  have hS : ∀ q, S.testBit q = decide (q ∈ F') := fun q => by
    simp only [S, testBit_maskL, Finset.mem_toList]
  have hS' : ∀ q, S.testBit q = true ↔ ∃ h : q < 3 * m, H.Adj v (x q) := by
    intro q
    rw [hS, decide_eq_true_iff]
    simp only [F', hF, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨h, ha⟩; exact ⟨⟨q, h⟩, ha, rfl⟩
  have hSlt : S < 2 ^ (3 * m) := by
    apply Nat.lt_pow_two_of_testBit
    intro q hq
    by_contra hb
    simp only [Bool.not_eq_false] at hb
    obtain ⟨h, -⟩ := (hS' q).mp hb
    omega
  have hcS := List.all_eq_true.mp hc S (List.mem_range.mpr hSlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true,
    List.all_eq_true] at hcS
  have hbits : ∀ q, q ∈ bits (3 * m) S ↔ q < 3 * m ∧ H.Adj v (x q) := by
    intro q
    simp only [bits, List.mem_filter, List.mem_range, hS']
    constructor
    · rintro ⟨h1, h, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1, h2⟩
  rcases hcS with (hind | hlen) | ⟨T, hT, hall⟩
  · -- the mask is independent: contradiction with `indepK = false`
    exfalso
    simp only [indepK, List.all_eq_false, List.all_eq_true, Bool.not_eq_true'] at hind
    simp only [Bool.not_eq_false', not_forall, exists_prop, Bool.not_eq_true] at hind
    obtain ⟨i, hi, j, hj, hk⟩ := hind
    rw [hbits] at hi hj
    exact htf _ _ _ hi.2 (hK i j (by simpa using hk)) hj.2
  · exfalso
    have hlen' : (bits (3 * m) S).length = F.card := by
      have hnd : (bits (3 * m) S).Nodup := (List.nodup_range).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have : (bits (3 * m) S).toFinset = F' := by
        ext q
        rw [List.mem_toFinset, hbits]
        simp only [F', hF, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨q, h1⟩, h2, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
      rw [this, Finset.card_map]
    rw [hlen'] at hlen
    omega
  · exact ⟨v, T, hT, fun t ht => ((hS' t).mp (hall t ht)).2⟩

end ZoomN3
