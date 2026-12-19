/-
Boolean checkers on graphs given by a Boolean adjacency function on `ℕ`, with soundness
theorems.  All finite certificates in this project are closed by `decide +kernel` applied to one
of these checkers (no `native_decide`, so no `Lean.ofReduceBool` / `Lean.trustCompiler` axiom).
-/
import ZoomN3.Defs

set_option linter.deprecated false

namespace ZoomN3

open Finset

/-! ### Bounded quantifiers and sums over `ℕ` -/

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allB n f

def anyB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyB n f

def sumB : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f n + sumB n f

theorem allB_iff {n : ℕ} {f : ℕ → Bool} : allB n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    simp only [allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h2 i h
      · exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem anyB_iff {n : ℕ} {f : ℕ → Bool} : anyB n f = true ↔ ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => simp [anyB]
  | succ n ih =>
    simp only [anyB, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact Or.inr ⟨i, h', h⟩
      · exact Or.inl h

theorem sumB_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ) (g : ℕ → M)
    (h0 : g 0 = 0) (hadd : ∀ a b, g (a + b) = g a + g b) :
    ∑ i : Fin n, g (f i.val) = g (sumB n f) := by
  induction n with
  | zero => simp [sumB, h0]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sumB, hadd, add_comm]
    simp [ih]

theorem sumB_fin_nat (n : ℕ) (f : ℕ → ℕ) : ∑ i : Fin n, f i.val = sumB n f := by
  simpa using sumB_fin n f (fun x => x) rfl (fun _ _ => rfl)

/-! ### Graphs on `Fin n` from Boolean functions -/

/-- Symmetric, loopless closure of a Boolean relation. -/
def symB (b : ℕ → ℕ → Bool) (i j : ℕ) : Bool := i != j && (b i j || b j i)

theorem symB_comm (b : ℕ → ℕ → Bool) (i j : ℕ) : symB b i j = symB b j i := by
  unfold symB
  rw [Bool.or_comm, bne_comm]

theorem symB_irrefl (b : ℕ → ℕ → Bool) (i : ℕ) : symB b i i = false := by
  simp [symB]

/-- The graph on `Fin n` with `i ∼ j` iff `i ≠ j` and (`b i j` or `b j i`). -/
def bgraph (n : ℕ) (b : ℕ → ℕ → Bool) : SimpleGraph (Fin n) where
  Adj i j := symB b i.val j.val = true
  symm := ⟨fun i j h => by rw [symB_comm]; exact h⟩
  loopless := ⟨fun i h => by simp [symB_irrefl] at h⟩

theorem bgraph_adj {n : ℕ} {b : ℕ → ℕ → Bool} {i j : Fin n} :
    (bgraph n b).Adj i j ↔ symB b i.val j.val = true := Iff.rfl

instance (n : ℕ) (b : ℕ → ℕ → Bool) : DecidableRel (bgraph n b).Adj :=
  fun i j => inferInstanceAs (Decidable (symB b i.val j.val = true))

/-- Lists as functions on `ℕ` (default `0`). -/
def lst (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-! ### Checkers -/

def triFreeB (n : ℕ) (s : ℕ → ℕ → Bool) : Bool :=
  allB n fun i => allB i fun j => !(s i j) || allB j fun k => !(s j k && s i k)

def commonB (n : ℕ) (s : ℕ → ℕ → Bool) : Bool :=
  allB n fun i => allB i fun j => s i j || anyB n fun k => s i k && s j k

def twinFreeB (n : ℕ) (s : ℕ → ℕ → Bool) : Bool :=
  allB n fun i => allB i fun j => anyB n fun k => s i k != s j k

def colB (n : ℕ) (s : ℕ → ℕ → Bool) (c : ℕ → ℕ) (k : ℕ) : Bool :=
  allB n fun i => Nat.blt (c i) k && allB i fun j => !(s i j) || c i != c j

def nbrSum (n : ℕ) (s : ℕ → ℕ → Bool) (m : ℕ → ℕ) (v : ℕ) : ℕ :=
  sumB n fun u => if s v u then m u else 0

def posB (n : ℕ) (m : ℕ → ℕ) : Bool := allB n fun i => Nat.blt 0 (m i)

def admB (n : ℕ) (s : ℕ → ℕ → Bool) (m : ℕ → ℕ) : Bool :=
  allB n fun v => Nat.ble (sumB n m) (3 * nbrSum n s m v)

/-- all weighted degrees are *strictly* above a third -/
def aboveB (n : ℕ) (s : ℕ → ℕ → Bool) (m : ℕ → ℕ) : Bool :=
  allB n fun v => Nat.blt (sumB n m) (3 * nbrSum n s m v)

def frameB (n : ℕ) (s : ℕ → ℕ → Bool) (c : ℕ → ℕ) (m : ℕ) : Bool :=
  Nat.beq (sumB n c) (3 * m) && allB n fun v => Nat.beq (nbrSum n s c v) m

def isoB (n n' : ℕ) (s₁ s₂ : ℕ → ℕ → Bool) (π : ℕ → ℕ) : Bool :=
  Nat.beq n n' && allB n fun i => Nat.blt (π i) n &&
    allB i fun j => π i != π j && (s₁ i j == s₂ (π i) (π j))

/-- `φ` maps `{0..n-1}` onto `{0..k-1}` and `s₁ i j ↔ s₂ (φ i) (φ j)`: `s₁` is a blow-up of `s₂`. -/
def blowB (n k : ℕ) (s₁ s₂ : ℕ → ℕ → Bool) (φ : ℕ → ℕ) : Bool :=
  (allB n fun i => Nat.blt (φ i) k && allB n fun j => s₁ i j == s₂ (φ i) (φ j)) &&
    allB k fun v => anyB n fun i => φ i == v

/-- Exhaustive search: can the colouring `col` of the vertices `< v` be extended to a proper
3-colouring of the vertices `< v + fuel`? -/
def ext3 (s : ℕ → ℕ → Bool) : ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, _ => true
  | f + 1, v, col =>
    anyB 3 fun x => (allB v fun j => !(s v j) || col j != x) &&
      ext3 s f (v + 1) (fun j => if j == v then x else col j)

/-- As `ext3`, but the first vertex gets colour 0 and ... (not used; plain search is fast enough). -/
def has3ColB (n : ℕ) (s : ℕ → ℕ → Bool) : Bool := ext3 s n 0 (fun _ => 0)

/-! ### Soundness -/

section Sound
variable {n : ℕ} {b : ℕ → ℕ → Bool}

theorem triFree_of (h : triFreeB n (symB b) = true) : TriFree (bgraph n b) := by
  simp only [triFreeB, allB_iff, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  -- reduce to a sorted triple
  have key : ∀ i j k : ℕ, i < n → j < i → k < j →
      symB b i j = true → symB b j k = true → symB b i k = true → False := by
    intro i j k hi hj hk h1 h2 h3
    rcases h i hi j hj with h' | h'
    · rw [h1] at h'; cases h'
    · rcases h' k hk with h'' | h''
      · rw [h2] at h''; cases h''
      · rw [h3] at h''; cases h''
  intro x y z hxy hyz hxz
  have hxy' : symB b x y = true := hxy
  have hyz' : symB b y z = true := hyz
  have hxz' : symB b x z = true := hxz
  have nxy : x.val ≠ y.val := fun e => by rw [e, symB_irrefl] at hxy'; cases hxy'
  have nyz : y.val ≠ z.val := fun e => by rw [e, symB_irrefl] at hyz'; cases hyz'
  have nxz : x.val ≠ z.val := fun e => by rw [e, symB_irrefl] at hxz'; cases hxz'
  have c := symB_comm b
  rcases lt_or_gt_of_ne nxy with a1 | a1 <;> rcases lt_or_gt_of_ne nyz with a2 | a2 <;>
    rcases lt_or_gt_of_ne nxz with a3 | a3
  · exact key z y x z.2 a2 a1 (c _ _ ▸ hyz') (c _ _ ▸ hxy') (c _ _ ▸ hxz')
  · omega
  · exact key y z x y.2 a2 a3 hyz' (c _ _ ▸ hxz') (c _ _ ▸ hxy')
  · exact key y x z y.2 a1 a3 (c _ _ ▸ hxy') hxz' hyz'
  · exact key z x y z.2 a3 a1 (c _ _ ▸ hxz') hxy' (c _ _ ▸ hyz')
  · exact key x z y x.2 a3 a2 hxz' (c _ _ ▸ hyz') hxy'
  · omega
  · exact key x y z x.2 a1 a2 hxy' hyz' hxz'

theorem commonNbr_of (h : commonB n (symB b) = true) : CommonNbr (bgraph n b) := by
  simp only [commonB, allB_iff, anyB_iff, Bool.or_eq_true, Bool.and_eq_true] at h
  have key : ∀ x y : Fin n, y.val < x.val → ¬ (bgraph n b).Adj x y →
      ∃ c, (bgraph n b).Adj x c ∧ (bgraph n b).Adj y c := by
    intro x y hlt hna
    rcases h x x.2 y hlt with h' | ⟨k, hk, h1, h2⟩
    · exact absurd h' hna
    · exact ⟨⟨k, hk⟩, h1, h2⟩
  intro x y hne hna
  rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with a | a
  · obtain ⟨c, h1, h2⟩ := key y x a (fun h' => hna h'.symm)
    exact ⟨c, h2, h1⟩
  · exact key x y a hna

theorem isMTF_of (h1 : triFreeB n (symB b) = true) (h2 : commonB n (symB b) = true) :
    IsMTF (bgraph n b) := ⟨triFree_of h1, commonNbr_of h2⟩

theorem twinFree_of (h : twinFreeB n (symB b) = true) : TwinFree (bgraph n b) := by
  simp only [twinFreeB, allB_iff, anyB_iff] at h
  have key : ∀ x y : Fin n, y.val < x.val → ¬ Twins (bgraph n b) x y := by
    intro x y hlt ht
    obtain ⟨k, hk, hne⟩ := h x x.2 y hlt
    have := ht ⟨k, hk⟩
    simp only [bgraph_adj] at this
    cases h1 : symB b x k <;> cases h2 : symB b y k <;> simp_all
  intro x y ht
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with a | a
  · exact key y x a (fun z => (ht z).symm)
  · exact key x y a ht

theorem colorable_of {c : ℕ → ℕ} {k : ℕ} (h : colB n (symB b) c k = true) :
    (bgraph n b).Colorable k := by
  simp only [colB, allB_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq,
    bne_iff_ne] at h
  refine ⟨SimpleGraph.Coloring.mk (fun i : Fin n => (⟨c i, (h i i.2).1⟩ : Fin k)) ?_⟩
  intro x y hxy
  have hxy' : symB b x y = true := hxy
  have nxy : x.val ≠ y.val := fun e => by rw [e, symB_irrefl] at hxy'; cases hxy'
  intro e
  have e' : c x = c y := congrArg Fin.val e
  rcases lt_or_gt_of_ne nxy with a | a
  · rcases (h y y.2).2 x a with h' | h'
    · rw [symB_comm, hxy'] at h'; cases h'
    · exact h' e'.symm
  · rcases (h x x.2).2 y a with h' | h'
    · rw [hxy'] at h'; cases h'
    · exact h' e'

theorem ext3_complete (s : ℕ → ℕ → Bool) (g : ℕ → ℕ) (n : ℕ) (hg : ∀ i, i < n → g i < 3)
    (hp : ∀ i, i < n → ∀ j, j < i → s i j = true → g i ≠ g j) :
    ∀ f v col, v + f = n → (∀ j, j < v → col j = g j) → ext3 s f v col = true := by
  intro f
  induction f with
  | zero => intro v col _ _; rfl
  | succ f ih =>
    intro v col hv hcol
    rw [ext3, anyB_iff]
    refine ⟨g v, hg v (by omega), ?_⟩
    rw [Bool.and_eq_true, allB_iff]
    refine ⟨?_, ih (v + 1) _ (by omega) ?_⟩
    · intro j hj
      cases hs : s v j
      · rfl
      · have := hp v (by omega) j hj hs
        simp only [Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq]
        rw [hcol j hj]
        exact fun e => this e.symm
    · intro j hj
      by_cases e : j = v
      · subst e; simp
      · have : (j == v) = false := by simpa using e
        simp only [this]
        exact hcol j (by omega)

theorem not_colorable3_of (h : has3ColB n (symB b) = false) : ¬ (bgraph n b).Colorable 3 := by
  rintro ⟨C⟩
  let g : ℕ → ℕ := fun i => if hi : i < n then (C ⟨i, hi⟩).val else 0
  have h' : has3ColB n (symB b) = true := by
    refine ext3_complete (symB b) g n ?_ ?_ n 0 _ (by omega) (by intro j hj; omega)
    · intro i hi
      simp only [g, hi, dite_true]
      exact (C ⟨i, hi⟩).2
    · intro i hi j hj hs
      have hj' : j < n := by omega
      simp only [g, hi, hj', dite_true]
      have hadj : (bgraph n b).Adj ⟨i, hi⟩ ⟨j, hj'⟩ := hs
      exact fun e => C.valid hadj (Fin.ext e)
  rw [h] at h'
  cases h'

theorem chromaticNumber_eq_four_of {c : ℕ → ℕ} (h3 : has3ColB n (symB b) = false)
    (h4 : colB n (symB b) c 4 = true) : (bgraph n b).chromaticNumber = 4 := by
  have := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := bgraph n b) (n := 3)).mpr
    ⟨colorable_of h4, not_colorable3_of h3⟩
  exact this.trans (by norm_num)

theorem wdeg_bgraph {M : Type*} [Semiring M] (m : ℕ → ℕ) (v : Fin n) :
    wdeg (bgraph n b) (fun i : Fin n => (m i : M)) v = (nbrSum n (symB b) m v : M) := by
  unfold wdeg nbrSum
  rw [← sumB_fin (g := fun x : ℕ => (x : M)) n _ Nat.cast_zero Nat.cast_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hs : symB b v u = true
  · rw [if_pos (show (bgraph n b).Adj v u from hs), if_pos hs]
  · rw [if_neg (show ¬ (bgraph n b).Adj v u from hs), if_neg hs, Nat.cast_zero]

theorem intAdmissible_of {m : ℕ → ℕ} (h : admB n (symB b) m = true) :
    IntAdmissible (bgraph n b) (fun i : Fin n => m i) := by
  simp only [admB, allB_iff, Nat.ble_eq] at h
  intro v
  have := wdeg_bgraph (M := ℕ) (b := b) m v
  simp only [Nat.cast_id] at this
  rw [this, sumB_fin_nat n m]
  exact h v v.2

theorem isFrame_of {c : ℕ → ℕ} {m : ℕ} (h : frameB n (symB b) c m = true) :
    IsFrame (bgraph n b) m (fun i : Fin n => c i) := by
  simp only [frameB, Bool.and_eq_true, allB_iff] at h
  refine ⟨by rw [sumB_fin_nat n c]; exact Nat.eq_of_beq_eq_true h.1, fun v => ?_⟩
  have := wdeg_bgraph (M := ℕ) (b := b) c v
  simp only [Nat.cast_id] at this
  rw [this]
  exact Nat.eq_of_beq_eq_true (h.2 v v.2)

theorem iso_of {n' : ℕ} {b' : ℕ → ℕ → Bool} {π : ℕ → ℕ}
    (h : isoB n n' (symB b) (symB b') π = true) : Nonempty (bgraph n b ≃g bgraph n' b') := by
  simp only [isoB, Bool.and_eq_true, allB_iff, Nat.blt_eq, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain rfl : n = n' := Nat.eq_of_beq_eq_true hn
  let f : Fin n → Fin n := fun i => ⟨π i, (h i i.2).1⟩
  have hinj : Function.Injective f := by
    intro x y e
    have e' : π x = π y := congrArg Fin.val e
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with a | a
    · exact ((h y y.2).2 x a).1 e'.symm
    · exact ((h x x.2).2 y a).1 e'
  have hadj : ∀ x y : Fin n, symB b' (π x) (π y) = symB b x y := by
    intro x y
    rcases lt_trichotomy x.val y.val with a | a | a
    · rw [symB_comm b', symB_comm b]; exact ((h y y.2).2 x a).2.symm
    · have : x = y := Fin.ext a
      subst this
      rw [symB_irrefl, symB_irrefl]
    · exact ((h x x.2).2 y a).2.symm
  exact ⟨{ toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
           map_rel_iff' := by
             intro x y
             change symB b' (π x) (π y) = true ↔ symB b x y = true
             rw [hadj] }⟩

/-- If `φ : W → V` is onto and `G.Adj x y ↔ H.Adj (φ x) (φ y)`, then `G` is a blow-up of `H`
(the classes are the fibres of `φ`). -/
theorem isBlowupOf_of_map {V W : Type*} [Fintype W] (G : SimpleGraph W) (H : SimpleGraph V)
    (φ : W → V) (hs : Function.Surjective φ) (h : ∀ x y, G.Adj x y ↔ H.Adj (φ x) (φ y)) :
    IsBlowupOf G H := by
  classical
  refine ⟨fun v => Fintype.card {x // φ x = v}, fun v => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hs v
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  · let e : W ≃ Σ v, Fin (Fintype.card {x // φ x = v}) :=
      (Equiv.sigmaFiberEquiv φ).symm.trans (Equiv.sigmaCongrRight fun v => Fintype.equivFin _)
    have he : ∀ x, (e x).1 = φ x := fun x => rfl
    exact ⟨{ toEquiv := e
             map_rel_iff' := by
               intro x y
               rw [blowup_adj, he, he, h] }⟩

theorem isBlowupOf_of {k : ℕ} {b' : ℕ → ℕ → Bool} {φ : ℕ → ℕ}
    (h : blowB n k (symB b) (symB b') φ = true) : IsBlowupOf (bgraph n b) (bgraph k b') := by
  simp only [blowB, Bool.and_eq_true, allB_iff, anyB_iff, Nat.blt_eq, beq_iff_eq] at h
  refine isBlowupOf_of_map _ _ (fun i : Fin n => (⟨φ i, (h.1 i i.2).1⟩ : Fin k)) ?_ ?_
  · intro v
    obtain ⟨i, hi, e⟩ := h.2 v v.2
    exact ⟨⟨i, hi⟩, Fin.ext e⟩
  · intro x y
    change symB b x y = true ↔ symB b' (φ x) (φ y) = true
    rw [(h.1 x x.2).2 y y.2]

end Sound

end ZoomN3
