/-
Problem 4 of Li–Li: a verified backtracking checker for binary constraint problems (forward
checking on bitmask domains, smallest domain first), with its soundness proof: if a solution
exists, the search returns `true`.  A `false` (by `decide +kernel`) therefore certifies that there
is no solution.

The problem: find `f : {0..k-1} → {0..D-1}` such that for all `u ≠ v`, `f u` lies in the mask
`Pa[f v]` if `u ∈ LR[v]` (the pattern's row of `v`), and in `Pn[f v]` otherwise.  The rows are
given as a list of pairs `(Pa[c], Pn[c])`.
-/
import ZoomN3.Cert

set_option linter.unusedVariables false

namespace ZoomN3

namespace P4

/-- SWAR population count (exact below `2 ^ 64`; only a heuristic for the search order) -/
def popc (x : ℕ) : ℕ :=
  let x1 := x - ((x >>> 1) &&& 0x5555555555555555)
  let x2 := (x1 &&& 0x3333333333333333) + ((x1 >>> 2) &&& 0x3333333333333333)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  (x3 * 0x0101010101010101 % 2 ^ 64) >>> 56

/-- an entry with smallest domain (ties: the first) -/
def pick : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | a :: l => l.foldl (fun b x => if popc x.2 < popc b.2 then x else b) a

/-- new domains after giving `v` (pattern row `lv`) the value with rows `r` -/
def upd (lv : ℕ) (r : ℕ × ℕ) (rest : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  rest.map fun x => (x.1, if lv.testBit x.1 then x.2 &&& r.1 else x.2 &&& r.2)

/-- try all values `c` (with rows `r`, starting at index `c`) in the domain `dv` -/
def tryC (cont : List (ℕ × ℕ) → Bool) (lv dv : ℕ) (rest : List (ℕ × ℕ)) :
    List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | r :: rows, c =>
    (dv.testBit c && ((upd lv r rest).all (fun x => x.2 != 0) && cont (upd lv r rest))) ||
      tryC cont lv dv rest rows (c + 1)

/-- the search: `P` rows of the constraint, `LR` rows of the pattern, state = (vertex, domain) -/
def srch (P : List (ℕ × ℕ)) (LR : List ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, x :: st =>
    tryC (srch P LR n) (LR.getD (pick (x :: st)).1 0) (pick (x :: st)).2
      ((x :: st).filter fun y => y.1 != (pick (x :: st)).1) P 0

/-- no solution on `{0..k-1}` -/
def noSol (P : List (ℕ × ℕ)) (LR : List ℕ) (k : ℕ) : Bool :=
  !(srch P LR k ((List.range k).map fun u => (u, 2 ^ P.length - 1)))

/-! ### Soundness -/

theorem foldl_sel_mem (g : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ) (hg : ∀ b x, g b x = b ∨ g b x = x) :
    ∀ (l : List (ℕ × ℕ)) (a : ℕ × ℕ), l.foldl g a ∈ a :: l := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons y l ih =>
    intro a
    rw [List.foldl_cons]
    have h1 := ih (g a y)
    rcases hg a y with e | e <;> rw [e] at h1 ⊢ <;> simp only [List.mem_cons] at h1 ⊢ <;> tauto

theorem pick_mem (a : ℕ × ℕ) (l : List (ℕ × ℕ)) : pick (a :: l) ∈ a :: l :=
  foldl_sel_mem _ (fun b x => by split_ifs <;> simp) l a

section Sound
variable (P : List (ℕ × ℕ)) (LR : List ℕ) (k : ℕ) (f : ℕ → ℕ)
  (hf : ∀ u, u < k → f u < P.length)
  (hP : ∀ u v, u < k → v < k → u ≠ v →
    ((if (LR.getD v 0).testBit u then (P.getD (f v) (0, 0)).1 else (P.getD (f v) (0, 0)).2).testBit
      (f u)) = true)

/-- the invariant: every entry is a vertex `< k` whose domain contains its value -/
def Inv (st : List (ℕ × ℕ)) : Prop := ∀ x ∈ st, x.1 < k ∧ x.2.testBit (f x.1) = true

include hP in
theorem upd_inv (v : ℕ) (hv : v < k) (rest : List (ℕ × ℕ)) (hr : Inv k f rest)
    (hne : ∀ x ∈ rest, x.1 ≠ v) :
    Inv k f (upd (LR.getD v 0) (P.getD (f v) (0, 0)) rest) := by
  intro x hx
  simp only [upd, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hy1, hy2⟩ := hr y hy
  refine ⟨hy1, ?_⟩
  have hAv := hP y.1 v hy1 hv (hne y hy)
  split_ifs at hAv ⊢ with h
  · rw [Nat.testBit_land, hy2, hAv]; rfl
  · rw [Nat.testBit_land, hy2, hAv]; rfl

theorem tryC_true (cont : List (ℕ × ℕ) → Bool) (lv dv : ℕ) (rest : List (ℕ × ℕ)) :
    ∀ (rows : List (ℕ × ℕ)) (c0 c : ℕ), c0 ≤ c → c < c0 + rows.length → dv.testBit c = true →
      (upd lv (rows.getD (c - c0) (0, 0)) rest).all (fun x => x.2 != 0) = true →
      cont (upd lv (rows.getD (c - c0) (0, 0)) rest) = true →
      tryC cont lv dv rest rows c0 = true := by
  intro rows
  induction rows with
  | nil => intro c0 c h1 h2; simp at h2; omega
  | cons a rows ih =>
    intro c0 c h1 h2 h3 h4 h5
    simp only [tryC, Bool.or_eq_true, Bool.and_eq_true]
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      simp only [Nat.sub_self, List.getD_cons_zero] at h4 h5
      exact Or.inl ⟨h3, h4, h5⟩
    · right
      have : c - c0 = (c - (c0 + 1)) + 1 := by omega
      rw [this, List.getD_cons_succ] at h4 h5
      exact ih (c0 + 1) c e (by simp at h2; omega) h3 h4 h5

include hf hP in
theorem srch_true : ∀ (n : ℕ) (st : List (ℕ × ℕ)), Inv k f st → srch P LR n st = true := by
  intro n
  induction n with
  | zero => intro st _; simp [srch]
  | succ n ih =>
    intro st hst
    cases st with
    | nil => simp [srch]
    | cons x st =>
      simp only [srch]
      have hp := pick_mem x st
      obtain ⟨hpk, hpb⟩ := hst _ hp
      set p := pick (x :: st)
      set rest := (x :: st).filter fun y => y.1 != p.1
      have hr : Inv k f rest := fun y hy => hst y (List.mem_of_mem_filter hy)
      have hne : ∀ y ∈ rest, y.1 ≠ p.1 := by
        intro y hy
        have := (List.mem_filter.mp hy).2
        simpa using this
      have hu := upd_inv P LR k f hP p.1 hpk rest hr hne
      have hfp := hf p.1 hpk
      refine tryC_true _ _ _ rest P 0 (f p.1) (Nat.zero_le _) (by omega) hpb ?_ ?_
      · rw [Nat.sub_zero, List.all_eq_true]
        intro y hy
        obtain ⟨-, hy2⟩ := hu y hy
        simp only [bne_iff_ne, ne_eq]
        intro h0; rw [h0, Nat.zero_testBit] at hy2; exact absurd hy2 (by simp)
      · rw [Nat.sub_zero]
        exact ih _ hu

include hf hP in
/-- **Soundness**: if `noSol P LR k = true`, there is no such `f`. -/
theorem noSol_sound (h : noSol P LR k = true) : False := by
  have := srch_true P LR k f hf hP k ((List.range k).map fun u => (u, 2 ^ P.length - 1)) (by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨hu, by rw [Nat.testBit_two_pow_sub_one]; simpa using hf u hu⟩)
  simp [noSol, this] at h

end Sound

end P4

end ZoomN3
