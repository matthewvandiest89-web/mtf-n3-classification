/-
Computation C1 (Fact 8.1), part 1: an exhaustive search over the 4-regular triangle-free graphs on
`{0..11}` in a normal form (`N(0) = {1,2,3,4}`, `N(1) = {0,5,6,7}`, symmetry breaking inside the
blocks `{2,3,4}`, `{5,6,7}`, `{8..11}`), with a completeness proof: every graph in this normal form
is a leaf of the search.  Each leaf is checked to be isomorphic to one of the patterns `R0`–`R11`
(certificates in `CertsC1.lean`).
-/
import ZoomN3.Cert

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ZoomN3

/-! ### The search -/

/-- the bit function of a state (row `p` of the adjacency matrix is the bitmask `s[p]`) -/
def sbit (s : List ℕ) (p q : ℕ) : Bool := (s.getD p 0).testBit q

def deg12 (b : ℕ → ℕ → Bool) (v : ℕ) : ℕ := ((List.range 12).filter fun q => b v q).length

def noCom (b : ℕ → ℕ → Bool) (u v : ℕ) : Bool := (List.range 12).all fun q => !(b u q && b v q)

def indepL (b : ℕ → ℕ → Bool) (S : List ℕ) : Bool := S.all fun x => S.all fun y => !(b x y)

def maskL : List ℕ → ℕ
  | [] => 0
  | u :: S => 2 ^ u ||| maskL S

/-- add the edges from `v` to `S` -/
def addL (s : List ℕ) (v : ℕ) (S : List ℕ) : List ℕ :=
  (List.range 12).map fun p =>
    if p = v then s.getD v 0 ||| maskL S else if p ∈ S then s.getD p 0 ||| 2 ^ v else s.getD p 0

def bv (x : Bool) (k : ℕ) : ℕ := if x then k else 0

/-- the bitmask of `x` on `{8,9,10,11}` -/
def mWb (b : ℕ → ℕ → Bool) (x : ℕ) : ℕ := bv (b x 8) 1 + bv (b x 9) 2 + bv (b x 10) 4 + bv (b x 11) 8

/-- `4 |N(w) ∩ {2,3,4}| + |N(w) ∩ {5,6,7}|` -/
def keyWb (b : ℕ → ℕ → Bool) (w : ℕ) : ℕ :=
  4 * (bv (b w 2) 1 + bv (b w 3) 1 + bv (b w 4) 1) + (bv (b w 5) 1 + bv (b w 6) 1 + bv (b w 7) 1)

/-- symmetry breaking, checked after row `v` is complete -/
def symOKb (v : ℕ) (b : ℕ → ℕ → Bool) : Bool :=
  if v = 3 then decide (mWb b 3 ≤ mWb b 2)
  else if v = 4 then decide (mWb b 4 ≤ mWb b 3)
  else if v = 6 then decide (mWb b 6 ≤ mWb b 5)
  else if v = 7 then decide (mWb b 7 ≤ mWb b 6) && decide (keyWb b 9 ≤ keyWb b 8) &&
    decide (keyWb b 10 ≤ keyWb b 9) && decide (keyWb b 11 ≤ keyWb b 10)
  else true

/-- the bit function of pattern `i` -/
def rbit (Rr : List (List ℕ)) (i : ℕ) (p q : ℕ) : Bool := ((Rr.getD i []).getD p 0).testBit q

def leafOK (Rr : List (List ℕ)) (certs : List (ℕ × List ℕ)) (b : ℕ → ℕ → Bool) : Bool :=
  certs.any fun e => isoB 12 12 (symB b) (symB (rbit Rr e.1)) (lst e.2)

/-- the search, with a parameter `leaf` for the leaves -/
def c1gen (leaf : List ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, s => leaf s
  | f + 1, v, s =>
    (((List.range 12).filter fun u => decide (v < u) && decide (deg12 (sbit s) u < 4) &&
        noCom (sbit s) u v).sublistsLen (4 - deg12 (sbit s) v)).all fun S =>
      !(indepL (sbit s) S) || !(symOKb v (sbit (addL s v S))) ||
        c1gen leaf f (v + 1) (addL s v S)

def c1dfs (Rr : List (List ℕ)) (certs : List (ℕ × List ℕ)) : ℕ → ℕ → List ℕ → Bool :=
  c1gen fun s => leafOK Rr certs (sbit s)

def c1s0 : List ℕ := [30, 225, 1, 1, 1, 2, 2, 2, 0, 0, 0, 0]

theorem c1gen_comp (leaf : List ℕ → Bool) (k : ℕ) :
    ∀ f v s, c1gen leaf (f + k) v s = c1gen (c1gen leaf k (v + f)) f v s := by
  intro f
  induction f with
  | zero => intro v s; simp [c1gen]
  | succ f ih =>
    intro v s
    rw [show f + 1 + k = (f + k) + 1 by omega]
    simp only [c1gen, ih, show v + 1 + f = v + (f + 1) by omega]

theorem c1gen_mono {leaf leaf' : List ℕ → Bool} (h : ∀ t, leaf t = true → leaf' t = true) :
    ∀ f v s, c1gen leaf f v s = true → c1gen leaf' f v s = true := by
  intro f
  induction f with
  | zero => intro v s; exact h s
  | succ f ih =>
    intro v s hs
    simp only [c1gen, List.all_eq_true, Bool.or_eq_true] at hs ⊢
    intro S hS
    rcases hs S hS with (h1 | h1) | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (ih _ _ h1)

/-- splitting the search at a frontier `F` -/
theorem c1dfs_split {Rr : List (List ℕ)} {certs : List (ℕ × List ℕ)} {f k v : ℕ} {s : List ℕ}
    (F : List (List ℕ)) (h1 : c1gen (fun t => F.contains t) f v s = true)
    (h2 : F.all (c1dfs Rr certs k (v + f)) = true) : c1dfs Rr certs (f + k) v s = true := by
  unfold c1dfs
  rw [c1gen_comp]
  refine c1gen_mono (fun t ht => ?_) f v s h1
  simp only [List.contains_iff_mem, List.elem_eq_mem, decide_eq_true_eq] at ht
  exact (List.all_eq_true.mp h2) t ht

/-! ### List lemmas -/

theorem addL_getD {s : List ℕ} {v : ℕ} {S : List ℕ} {p : ℕ} (hp : p < 12) :
    (addL s v S).getD p 0 = if p = v then s.getD v 0 ||| maskL S
      else if p ∈ S then s.getD p 0 ||| 2 ^ v else s.getD p 0 := by
  simp [addL, List.getD_eq_getElem?_getD, hp]

theorem testBit_maskL (S : List ℕ) (q : ℕ) : (maskL S).testBit q = decide (q ∈ S) := by
  induction S with
  | nil => simp [maskL]
  | cons u S ih =>
    simp only [maskL, Nat.testBit_lor, ih, Nat.testBit_two_pow, List.mem_cons]
    by_cases h : u = q
    · simp [h]
    · simp [h, Ne.symm h]

theorem len_filter_le {α : Type*} (l : List α) (P Q : α → Bool) (h : ∀ x ∈ l, P x → Q x) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases hp : P a = true
    · have hq := h a (List.mem_cons_self) hp
      simp [List.filter_cons, hp, hq, ih']
    · by_cases hq : Q a = true
      · simp [List.filter_cons, hp, hq]; omega
      · simp [List.filter_cons, hp, hq, ih']

theorem len_filter_lt {α : Type*} (l : List α) (P Q : α → Bool) (h : ∀ x ∈ l, P x → Q x)
    (x : α) (hx : x ∈ l) (hq : Q x = true) (hp : P x = false) :
    (l.filter P).length < (l.filter Q).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have h' : ∀ x ∈ l, P x → Q x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have le := len_filter_le l P Q h'
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [List.filter_cons, hp, hq]; omega
    · have := ih h' hx
      by_cases hpa : P a = true
      · have hqa := h a (List.mem_cons_self) hpa
        simp [List.filter_cons, hpa, hqa, this]
      · by_cases hqa : Q a = true
        · simp [List.filter_cons, hpa, hqa]; omega
        · simp [List.filter_cons, hpa, hqa, this]

theorem len_filter_split {α : Type*} (l : List α) (P Q : α → Bool) :
    (l.filter P).length = (l.filter fun x => P x && Q x).length +
      (l.filter fun x => P x && !Q x).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : P a = true <;> by_cases hq : Q a = true <;>
      simp [List.filter_cons, hp, hq, ih] <;> omega

/-! ### Completeness -/

section Complete

variable (g : ℕ → ℕ → Bool)

/-- the state `s` holds exactly the edges of `g` with an endpoint `< v` -/
def C1Inv (v : ℕ) (s : List ℕ) : Prop :=
  ∀ p q, p < 12 → q < 12 → sbit s p q = (g p q && decide (min p q < v))

/-- the hypotheses on the reference graph `g` -/
structure C1Ref : Prop where
  symm : ∀ p q, g p q = g q p
  irr : ∀ p, g p p = false
  deg : ∀ p, p < 12 → deg12 g p = 4
  tf : ∀ p q r, p < 12 → q < 12 → r < 12 → g p q = true → g q r = true → g p r = true → False
  row0 : ∀ q, q < 12 → g 0 q = sbit c1s0 0 q
  row1 : ∀ q, q < 12 → g 1 q = sbit c1s0 1 q
  sym : ∀ v, symOKb v g = true

variable {g}

theorem mWb_congr {b b' : ℕ → ℕ → Bool} (x : ℕ) (h : ∀ q, q < 12 → b x q = b' x q) :
    mWb b x = mWb b' x := by
  unfold mWb; rw [h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega)]

theorem keyWb_congr {b b' : ℕ → ℕ → Bool} (x : ℕ) (h : ∀ q, q ≤ 7 → b x q = b' x q) :
    keyWb b x = keyWb b' x := by
  unfold keyWb
  rw [h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega),
    h 7 (by omega)]

theorem symOKb_congr {b b' : ℕ → ℕ → Bool} (v : ℕ)
    (h : ∀ p q, p < 12 → q < 12 → min p q ≤ v → b p q = b' p q) :
    symOKb v b = symOKb v b' := by
  have m : ∀ x, x < 12 → x ≤ v → mWb b x = mWb b' x := fun x hx hxv =>
    mWb_congr x fun q hq => h x q hx hq (by omega)
  have k : ∀ x, x < 12 → 7 ≤ v → keyWb b x = keyWb b' x := fun x hx hv =>
    keyWb_congr x fun q hq => h x q hx (by omega) (by omega)
  unfold symOKb
  split_ifs with h3 h4 h6 h7
  · subst h3; rw [m 2 (by omega) (by omega), m 3 (by omega) (by omega)]
  · subst h4; rw [m 4 (by omega) (by omega), m 3 (by omega) (by omega)]
  · subst h6; rw [m 6 (by omega) (by omega), m 5 (by omega) (by omega)]
  · subst h7
    rw [m 7 (by omega) (by omega), m 6 (by omega) (by omega), k 8 (by omega) le_rfl, k 9 (by omega) le_rfl,
      k 10 (by omega) le_rfl, k 11 (by omega) le_rfl]
  · rfl

theorem allB_congr {n : ℕ} {f f' : ℕ → Bool} (h : ∀ i, i < n → f i = f' i) : allB n f = allB n f' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allB, h n (by omega), ih fun i hi => h i (by omega)]

theorem isoB_congr {n n' : ℕ} {s s' t : ℕ → ℕ → Bool} {π : ℕ → ℕ}
    (h : ∀ i j, i < n → j < n → s i j = s' i j) : isoB n n' s t π = isoB n n' s' t π := by
  unfold isoB
  congr 1
  exact allB_congr fun i hi => by
    congr 1
    exact allB_congr fun j hj => by rw [h i j hi (by omega)]

theorem deg12_inv {v : ℕ} {s : List ℕ} (hi : C1Inv g v s) (u : ℕ) (hu : u < 12) :
    deg12 (sbit s) u = ((List.range 12).filter fun q => g u q && decide (min u q < v)).length := by
  unfold deg12
  congr 1
  exact List.filter_congr fun q hq => hi u q hu (List.mem_range.mp hq)

theorem c1_step (hg : C1Ref g) {Rr : List (List ℕ)} {certs : List (ℕ × List ℕ)} :
    ∀ f v s, f + v = 12 → C1Inv g v s → c1dfs Rr certs f v s = true →
      ∃ e ∈ certs, isoB 12 12 (symB g) (symB (rbit Rr e.1)) (lst e.2) = true := by
  intro f
  induction f with
  | zero =>
    intro v s hfv hi h
    simp only [c1dfs, c1gen, leafOK, List.any_eq_true] at h
    obtain ⟨e, he, h⟩ := h
    refine ⟨e, he, ?_⟩
    rw [← h]
    refine isoB_congr fun i j hi' hj' => ?_
    unfold symB
    rw [hi i j hi' hj', hi j i hj' hi']
    simp only [show min i j < v by omega, show min j i < v by omega, decide_true, Bool.and_true]
  | succ f ih =>
    intro v s hfv hi h
    simp only [c1dfs, c1gen] at h
    have hv : v < 12 := by omega
    set S : List ℕ := (List.range 12).filter fun u => decide (v < u) && g v u with hS
    have memS : ∀ u, u ∈ S ↔ u < 12 ∧ v < u ∧ g v u = true := by
      intro u; simp [hS]
    -- the new state
    have hinv : C1Inv g (v + 1) (addL s v S) := by
      intro p q hp hq
      unfold sbit
      rw [addL_getD hp]
      by_cases hpv : p = v
      · subst hpv
        simp only [if_true, ↓reduceIte, Nat.testBit_lor, testBit_maskL]
        have := hi p q hp hq
        unfold sbit at this
        rw [this]
        by_cases hgq : g p q = true
        · have : q ≠ p := fun e => by rw [e, hg.irr] at hgq; cases hgq
          by_cases hlt : q < p
          · simp [hgq, show min p q < p by omega, show min p q < p + 1 by omega]
          · simp [hgq, memS, hq, show p < q by omega, show min p q < p + 1 by omega]
        · simp [hgq, memS]
      · rw [if_neg hpv]
        by_cases hpS : p ∈ S
        · rw [if_pos hpS, Nat.testBit_lor, Nat.testBit_two_pow]
          have := hi p q hp hq
          unfold sbit at this
          rw [this]
          obtain ⟨-, h1, h2⟩ := (memS p).mp hpS
          by_cases hqv : q = v
          · subst hqv; rw [hg.symm]; simp [h2]
          · have : (decide (min p q < v)) = decide (min p q < v + 1) := by
              have : min p q ≠ v := by omega
              simp only [decide_eq_decide]; omega
            rw [this]; simp [Ne.symm hqv]
        · rw [if_neg hpS]
          have := hi p q hp hq
          unfold sbit at this
          rw [this]
          by_cases hm : min p q = v
          · have hqv : q = v := by omega
            subst hqv
            have : g p q = false := by
              by_contra hc
              exact hpS ((memS p).mpr ⟨hp, by omega, by rw [hg.symm]; simpa using hc⟩)
            simp [this]
          · have : (decide (min p q < v)) = decide (min p q < v + 1) := by
              simp only [decide_eq_decide]; omega
            rw [this]
    -- `S` is among the candidates
    have hdeg_v : deg12 (sbit s) v + S.length = 4 := by
      rw [deg12_inv hi v hv, ← hg.deg v hv, deg12, len_filter_split (List.range 12) (g v)
        (fun q => decide (q < v))]
      congr 1
      · congr 1
        exact List.filter_congr fun q hq => by
          simp only [show (min v q < v) ↔ q < v by omega]
      · rw [hS]
        congr 1
        exact List.filter_congr fun q hq => by
          by_cases hq' : q = v
          · subst hq'; simp [hg.irr]
          · by_cases hlt : q < v
            · simp [hlt, show ¬ v < q by omega]
            · simp [hlt, show v < q by omega, Bool.and_comm]
    have hsub : S ∈ ((List.range 12).filter fun u => decide (v < u) &&
        decide (deg12 (sbit s) u < 4) && noCom (sbit s) u v).sublistsLen (4 - deg12 (sbit s) v) := by
      rw [List.mem_sublistsLen]
      refine ⟨?_, by omega⟩
      rw [hS]
      have := List.filter_sublist (p := fun u => decide (v < u) && g v u)
        (l := (List.range 12).filter fun u => decide (v < u) && decide (deg12 (sbit s) u < 4) &&
          noCom (sbit s) u v)
      rw [List.filter_filter] at this
      convert this using 1
      refine List.filter_congr fun u hu => ?_
      have hu' : u < 12 := List.mem_range.mp hu
      by_cases hc : v < u ∧ g v u = true
      · obtain ⟨h1, h2⟩ := hc
        have d : deg12 (sbit s) u < 4 := by
          rw [deg12_inv hi u hu', ← hg.deg u hu']
          apply len_filter_lt _ _ _ (fun q _ hq => by simp at hq ⊢; exact hq.1) v
            (List.mem_range.mpr hv) (by rw [hg.symm]; exact h2) (by simp [show ¬ min u v < v by omega])
        have nc : noCom (sbit s) u v = true := by
          simp only [noCom, List.all_eq_true, List.mem_range, Bool.not_eq_true',
            Bool.and_eq_false_iff]
          intro q hq
          rw [hi u q hu' hq, hi v q hv hq]
          by_contra hcon
          simp only [not_or, Bool.not_eq_false, Bool.and_eq_true] at hcon
          exact hg.tf u v q hu' hv hq (by rw [hg.symm]; exact h2) hcon.2.1 hcon.1.1
        simp [h1, h2, d, nc]
      · have : (decide (v < u) && g v u) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h1 : v < u
          · right; simpa [h1] using hc
          · left; exact h1
        rw [this]; simp
    have hall := (List.all_eq_true.mp h) S hsub
    have hind : indepL (sbit s) S = true := by
      simp only [indepL, List.all_eq_true, Bool.not_eq_true']
      intro x hx y hy
      obtain ⟨hx1, hx2, -⟩ := (memS x).mp hx
      obtain ⟨hy1, hy2, -⟩ := (memS y).mp hy
      rw [hi x y hx1 hy1]
      simp [show ¬ min x y < v by omega]
    have hsym : symOKb v (sbit (addL s v S)) = true := by
      rw [symOKb_congr v (b' := g) fun p q hp hq hm => by
        rw [hinv p q hp hq]; simp [show min p q < v + 1 by omega]]
      exact hg.sym v
    rw [hind, hsym] at hall
    simp only [Bool.not_true, Bool.false_or] at hall
    exact ih (v + 1) _ (by omega) hinv hall

theorem c1_init (hg : C1Ref g) : C1Inv g 2 c1s0 := by
  intro p q hp hq
  have key : ∀ p q : Fin 12, sbit c1s0 p q =
      (if (p : ℕ) < 2 then sbit c1s0 p q else if (q : ℕ) < 2 then sbit c1s0 q p else false) := by
    decide
  rw [key ⟨p, hp⟩ ⟨q, hq⟩]
  by_cases h0 : p < 2
  · rw [if_pos h0]
    have : p = 0 ∨ p = 1 := by omega
    rcases this with rfl | rfl
    · rw [← hg.row0 q hq]; simp
    · rw [← hg.row1 q hq]; simp
  · rw [if_neg h0]
    by_cases h1 : q < 2
    · rw [if_pos h1, hg.symm p q]
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl
      · rw [← hg.row0 p hp]; simp
      · rw [← hg.row1 p hp]; simp
    · rw [if_neg h1]; simp [show ¬ min p q < 2 by omega]

/-- **Completeness of the search**: if the search succeeds, every reference graph in normal form
is isomorphic (as `bgraph 12 g`) to one of the patterns. -/
theorem c1_complete (hg : C1Ref g) {Rr : List (List ℕ)} {certs : List (ℕ × List ℕ)}
    (h : c1dfs Rr certs 10 2 c1s0 = true) :
    ∃ e ∈ certs, Nonempty (bgraph 12 g ≃g bgraph 12 (rbit Rr e.1)) := by
  obtain ⟨e, he, hiso⟩ := c1_step hg 10 2 c1s0 rfl (c1_init hg) h
  exact ⟨e, he, iso_of hiso⟩

end Complete

end ZoomN3
