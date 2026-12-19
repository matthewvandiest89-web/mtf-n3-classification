/-
Paper §5.3, Proposition 7.8 (a) (paper Proposition 5.14 (a)): `F_r(1201) ≅ F_r(0120)` for every
`r`, by the explicit map of the text (it reverses the port order and exchanges `𝔸` and `𝕌`).
In the canonical numbering of `S7s.iso_canon` (class of the first group = 1) the word `1201` reads
`(1:{0}) (2:{0..r}) (3:{0}) (1:{0})` with sizes `(0, r, 0)`.
-/
import ZoomN3.Sec7g

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ZoomN3

/-- `FG l ≅ FG l'` from a name map `φ` with inverse `ψ` that preserves `FA`. -/
theorem FG_iso_of_map (l l' : List FWV) (hl : l.Nodup) (hl' : l'.Nodup) (φ ψ : FWV → FWV)
    (h1 : ∀ x ∈ l, φ x ∈ l') (h2 : ∀ x ∈ l, ψ (φ x) = x) (h3 : ∀ x ∈ l', ψ x ∈ l ∧ φ (ψ x) = x)
    (h4 : ∀ x ∈ l, ∀ x' ∈ l, (FA x x' ↔ FA (φ x) (φ x'))) : Nonempty (FG l ≃g FG l') := by
  apply iso_of_naming (FG l) l' hl' (fun y => φ (nmOf l y))
  · exact fun y => h1 _ (nm_mem l y)
  · intro y y' e
    have := congrArg ψ e
    simp only at this
    rw [h2 _ (nm_mem l y), h2 _ (nm_mem l y')] at this
    exact nm_inj hl this
  · intro x hx
    obtain ⟨hm, he⟩ := h3 x hx
    exact ⟨ixOf l (ψ x) hm, by rw [nm_ix, he]⟩
  · intro y y'
    rw [FG_adj]
    exact h4 _ (nm_mem l y) _ (nm_mem l y')

/-- the word `1201` in canonical numbering -/
def F1201c (r : ℕ) : List (ℕ × List ℕ) := [(1, [0]), (2, List.range (r + 1)), (3, [0]), (1, [0])]

def phi1201 (r : ℕ) : FWV → FWV
  | .A 1 _ => .U 1 1
  | .A 2 i => .U 3 (r + 1 - i)
  | .A _ _ => .U 2 1
  | .U 1 _ => .A 1 0
  | .U 2 j => .A 3 (r + 1 - j)
  | .U _ _ => .A 2 0
  | .P _ 0 _ => .P 1 3 0
  | .P _ 1 l => .P 3 2 (r - l)
  | .P _ 2 _ => .P 2 1 0
  | .P _ _ _ => .P 1 0 0

def psi1201 (r : ℕ) : FWV → FWV
  | .U 1 _ => .A 1 0
  | .U 2 _ => .A 3 0
  | .U _ j => .A 2 (r + 1 - j)
  | .A 1 _ => .U 1 1
  | .A 2 _ => .U 3 1
  | .A _ i => .U 2 (r + 1 - i)
  | .P _ 3 _ => .P 1 0 0
  | .P _ 2 l => .P 2 1 (r - l)
  | .P _ 1 _ => .P 3 2 0
  | .P _ _ _ => .P 1 3 0

theorem mem_src1201 (r : ℕ) (x : FWV) (hx : x ∈ fwVerts (0, r, 0) (F1201c r)) :
    x = .A 1 0 ∨ (∃ i, i ≤ r ∧ x = .A 2 i) ∨ x = .A 3 0 ∨ x = .U 1 1 ∨
      (∃ j, 1 ≤ j ∧ j ≤ r + 1 ∧ x = .U 2 j) ∨ x = .U 3 1 ∨ x = .P 1 0 0 ∨
      (∃ l, l ≤ r ∧ x = .P 2 1 l) ∨ x = .P 3 2 0 ∨ x = .P 1 3 0 := by
  rw [mem_fwVerts] at hx
  rcases x with ⟨k, i⟩ | ⟨k, j⟩ | ⟨k, g, l⟩
  · simp only [InFW, sel3] at hx; simp
    rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all
  · simp only [InFW, sel3] at hx; simp
    obtain ⟨h1, hx⟩ := hx
    rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all <;> omega
  · obtain ⟨hg, e1, e2⟩ := hx
    simp only [F1201c, List.length_cons, List.length_nil] at hg
    interval_cases g <;> simp [F1201c] at e1 e2 <;> simp [e1, e2]

theorem mem_tgt0120 (r : ℕ) (x : FWV) (hx : x ∈ fwVerts (0, 0, r) (F0120w r)) :
    x = .A 1 0 ∨ x = .A 2 0 ∨ (∃ i, i ≤ r ∧ x = .A 3 i) ∨ x = .U 1 1 ∨ x = .U 2 1 ∨
      (∃ j, 1 ≤ j ∧ j ≤ r + 1 ∧ x = .U 3 j) ∨ x = .P 1 0 0 ∨ x = .P 2 1 0 ∨
      (∃ l, l ≤ r ∧ x = .P 3 2 l) ∨ x = .P 1 3 0 := by
  rw [mem_fwVerts] at hx
  rcases x with ⟨k, i⟩ | ⟨k, j⟩ | ⟨k, g, l⟩
  · simp only [InFW, sel3] at hx; simp
    rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all
  · simp only [InFW, sel3] at hx; simp
    obtain ⟨h1, hx⟩ := hx
    rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all <;> omega
  · obtain ⟨hg, e1, e2⟩ := hx
    simp only [F0120w, List.length_cons, List.length_nil] at hg
    interval_cases g <;> simp [F0120w] at e1 e2 <;> simp [e1, e2]

theorem in_src1201 (r : ℕ) (x : FWV) :
    (x = .A 1 0 ∨ (∃ i, i ≤ r ∧ x = .A 2 i) ∨ x = .A 3 0 ∨ x = .U 1 1 ∨
      (∃ j, 1 ≤ j ∧ j ≤ r + 1 ∧ x = .U 2 j) ∨ x = .U 3 1 ∨ x = .P 1 0 0 ∨
      (∃ l, l ≤ r ∧ x = .P 2 1 l) ∨ x = .P 3 2 0 ∨ x = .P 1 3 0) →
    x ∈ fwVerts (0, r, 0) (F1201c r) := by
  rw [mem_fwVerts]
  rintro (rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨j, h1, h2, rfl⟩ | rfl | rfl | ⟨l, hl, rfl⟩ | rfl | rfl) <;>
    simp [InFW, sel3, F1201c] <;> omega

theorem in_tgt0120 (r : ℕ) (x : FWV) :
    (x = .A 1 0 ∨ x = .A 2 0 ∨ (∃ i, i ≤ r ∧ x = .A 3 i) ∨ x = .U 1 1 ∨ x = .U 2 1 ∨
      (∃ j, 1 ≤ j ∧ j ≤ r + 1 ∧ x = .U 3 j) ∨ x = .P 1 0 0 ∨ x = .P 2 1 0 ∨
      (∃ l, l ≤ r ∧ x = .P 3 2 l) ∨ x = .P 1 3 0) →
    x ∈ fwVerts (0, 0, r) (F0120w r) := by
  rw [mem_fwVerts]
  rintro (rfl | rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨j, h1, h2, rfl⟩ | rfl | rfl | ⟨l, hl, rfl⟩ | rfl) <;>
    simp [InFW, sel3, F0120w] <;> omega

/-- **`F_r(1201) ≅ F_r(0120)`**, every `r` (Proposition 7.8 (a)). -/
theorem F1201_iso (r : ℕ) : Nonempty (fatWord (0, r, 0) (F1201c r) ≃g F0120 r) := by
  have nd : ∀ p ∈ F1201c r, p.2.Nodup := by
    intro p hp; simp [F1201c] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [List.nodup_range]
  have nd' : ∀ p ∈ F0120w r, p.2.Nodup := by
    intro p hp; simp [F0120w] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [List.nodup_range]
  rw [fatWord_eq]
  unfold F0120
  rw [fatWord_eq]
  apply FG_iso_of_map _ _ (fwVerts_nodup _ _ nd) (fwVerts_nodup _ _ nd') (phi1201 r) (psi1201 r)
  · intro x hx
    apply in_tgt0120
    rcases mem_src1201 r x hx with rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨j, h1, h2, rfl⟩ | rfl | rfl |
      ⟨l, hl, rfl⟩ | rfl | rfl <;> simp [phi1201] <;> omega
  · intro x hx
    rcases mem_src1201 r x hx with rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨j, h1, h2, rfl⟩ | rfl | rfl |
      ⟨l, hl, rfl⟩ | rfl | rfl <;> simp [phi1201, psi1201] <;> omega
  · intro x hx
    rcases mem_tgt0120 r x hx with rfl | rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨j, h1, h2, rfl⟩ | rfl |
      rfl | ⟨l, hl, rfl⟩ | rfl <;>
      refine ⟨in_src1201 r _ ?_, ?_⟩ <;> simp [phi1201, psi1201] <;> omega
  · intro x hx x' hx'
    rcases mem_src1201 r x hx with rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨j, h1, h2, rfl⟩ | rfl | rfl |
      ⟨l, hl, rfl⟩ | rfl | rfl <;>
    rcases mem_src1201 r x' hx' with rfl | ⟨i', hi', rfl⟩ | rfl | rfl | ⟨j', h1', h2', rfl⟩ | rfl |
      rfl | ⟨l', hl', rfl⟩ | rfl | rfl <;>
    simp [phi1201, FA_PP] <;> omega

end ZoomN3
