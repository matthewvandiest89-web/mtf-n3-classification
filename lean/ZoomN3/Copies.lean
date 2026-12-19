/-
Copies and twins (paper Appendix A.1, Lemmas A.1, A.2; [LPR, Lemmas 2.4, 2.5]) for a graph `F` on
names (`NG`: a validity predicate and a symmetric irreflexive adjacency, with common neighbours,
no twins, no isolated vertices).  A copy is an edge-preserving map `Hom`; it is automatically
induced and injective.  (T1), (T2), (T2′), (T3), (T3′), (T3*) and (T4).
-/
import ZoomN3.Grotzsch

namespace ZoomN3

/-- a graph on names, triangle-free MTF and twin-free in the sense needed -/
structure NG where
  val : ℕ → Prop
  adj : ℕ → ℕ → Prop
  symm : ∀ p q, adj p q → adj q p
  irrefl : ∀ p, ¬ adj p p
  common : ∀ p q, val p → val q → p ≠ q → ¬ adj p q → ∃ z, val z ∧ adj p z ∧ adj q z
  twin : ∀ p q, val p → val q → p ≠ q → ∃ z, val z ∧ ¬ (adj p z ↔ adj q z)
  nbr : ∀ p, val p → ∃ z, val z ∧ adj p z

variable {V : Type} {H : SimpleGraph V} (G : NG)

/-- an edge-preserving map of `G` into `H` -/
def NG.Hom (H : SimpleGraph V) (f : ℕ → V) : Prop :=
  ∀ p q, G.val p → G.val q → G.adj p q → H.Adj (f p) (f q)

/-- `x` is an `f`-twin of the name `z` -/
def NG.Tw (H : SimpleGraph V) (f : ℕ → V) (x : V) (z : ℕ) : Prop :=
  ∀ p, G.val p → (H.Adj x (f p) ↔ G.adj z p)

namespace NG
variable {G} {f : ℕ → V}

theorem Hom.adj_iff (hf : G.Hom H f) (htf : TriFree H) {p q : ℕ} (hp : G.val p) (hq : G.val q) :
    H.Adj (f p) (f q) ↔ G.adj p q := by
  refine ⟨fun he => ?_, hf p q hp hq⟩
  by_contra hn
  by_cases hpq : p = q
  · subst hpq; exact H.loopless.irrefl _ he
  obtain ⟨z, hz, h1, h2⟩ := G.common p q hp hq hpq hn
  exact htf _ _ _ he (hf q z hq hz h2) (hf p z hp hz h1)

theorem Hom.inj (hf : G.Hom H f) (htf : TriFree H) {p q : ℕ} (hp : G.val p) (hq : G.val q)
    (he : f p = f q) : p = q := by
  by_contra hpq
  obtain ⟨z, hz, h⟩ := G.twin p q hp hq hpq
  rw [← hf.adj_iff htf hp hz, ← hf.adj_iff htf hq hz, he] at h
  exact h Iff.rfl

theorem Hom.tw_self (hf : G.Hom H f) (htf : TriFree H) {z : ℕ} (hz : G.val z) : G.Tw H f (f z) z :=
  fun _ hp => hf.adj_iff htf hz hp

/-- (T1) an `f`-twin of `z` inside the copy is `f z` -/
theorem Tw.eq_of_mem (hf : G.Hom H f) (htf : TriFree H) {x : V} {z p : ℕ} (hz : G.val z)
    (hp : G.val p) (ht : G.Tw H f x z) (hx : x = f p) : p = z := by
  subst hx
  by_contra hpz
  obtain ⟨w, hw, h⟩ := G.twin p z hp hz hpz
  exact h ((hf.adj_iff htf hp hw).symm.trans (ht w hw))

/-- (T2′) a twin of `z` is not adjacent to `f z` -/
theorem Tw.not_adj (ht : G.Tw H f x z) (hz : G.val z) : ¬ H.Adj x (f z) := fun h =>
  G.irrefl z ((ht z hz).mp h)

/-- (T2) a vertex adjacent to `f (N(z))` is a twin of `z` -/
theorem tw_of_sup (hf : G.Hom H f) (htf : TriFree H) {x : V} {z : ℕ} (hz : G.val z)
    (h : ∀ p, G.val p → G.adj z p → H.Adj x (f p)) : G.Tw H f x z := by
  intro p hp
  refine ⟨fun hx => ?_, h p hp⟩
  by_contra hn
  by_cases hpz : p = z
  · subst hpz
    obtain ⟨w, hw, hpw⟩ := G.nbr p hp
    exact htf _ _ _ hx (hf p w hp hw hpw) (h w hw hpw)
  · obtain ⟨w, hw, h1, h2⟩ := G.common z p hz hp (Ne.symm hpz) hn
    exact htf _ _ _ hx (hf p w hp hw h2) (h w hw h1)

/-- the copy with `x` in the role of `z` -/
def repl (f : ℕ → V) (z : ℕ) (x : V) : ℕ → V := Function.update f z x

theorem repl_ne {z p : ℕ} (x : V) (h : p ≠ z) : repl f z x p = f p := Function.update_of_ne h _ _
theorem repl_eq (z : ℕ) (x : V) : repl f z x z = x := Function.update_self _ _ _

/-- (T1) replacing `z` by a twin gives a copy -/
theorem Hom.repl (hf : G.Hom H f) {x : V} {z : ℕ} (ht : G.Tw H f x z) : G.Hom H (repl f z x) := by
  intro p q hp hq hpq
  by_cases h1 : p = z
  · subst h1
    have hq' : q ≠ p := fun e => G.irrefl p (e ▸ hpq)
    rw [repl_eq, repl_ne x hq']
    exact (ht q hq).mpr hpq
  by_cases h2 : q = z
  · subst h2
    rw [repl_eq, repl_ne x h1]
    exact ((ht p hp).mpr (G.symm _ _ hpq)).symm
  rw [repl_ne x h1, repl_ne x h2]
  exact hf p q hp hq hpq

/-- `f z` is a twin of `z` with respect to the replaced copy, provided `x` is a twin of `z` -/
theorem Tw.old (hf : G.Hom H f) (htf : TriFree H) {x : V} {z : ℕ} (hz : G.val z)
    (ht : G.Tw H f x z) : G.Tw H (repl f z x) (f z) z := by
  intro p hp
  by_cases h : p = z
  · subst h
    rw [repl_eq]
    exact ⟨fun h' => (ht.not_adj hp h'.symm).elim, fun h' => (G.irrefl _ h').elim⟩
  · rw [repl_ne x h]; exact hf.adj_iff htf hz hp

/-- the `F`-twin property -/
def TwinProp (G : NG) (H : SimpleGraph V) : Prop :=
  ∀ f, G.Hom H f → ∀ s t, G.val s → G.val t → G.adj s t → ∀ x y, G.Tw H f x s → G.Tw H f y t →
    H.Adj x y

/-- (T3*) -/
theorem Tw.trans (htp : TwinProp G H) (hf : G.Hom H f) (htf : TriFree H) {z' q' : V} {z s : ℕ}
    (hz : G.val z) (hs : G.val s) (hz' : G.Tw H f z' z) (hq : G.Tw H (repl f z z') q' s) :
    G.Tw H f q' s := by
  intro p hp
  by_cases hpz : p ≠ z
  · rw [← repl_ne (f := f) z' hpz]; exact hq p hp
  simp only [ne_eq, not_not] at hpz
  subst hpz
  by_cases hsz : s = p
  · -- (T3′)
    subst hsz
    refine ⟨fun h => ?_, fun h => (G.irrefl _ h).elim⟩
    obtain ⟨w, hw, hsw⟩ := G.nbr s hs
    have hws : w ≠ s := fun e => G.irrefl s (e ▸ hsw)
    have h1 := (hq w hw).mpr hsw
    rw [repl_ne z' hws] at h1
    exact (htf _ _ _ h (hf s w hs hw hsw) h1).elim
  · -- (T3)
    by_cases hadj : G.adj s p
    · refine ⟨fun _ => hadj, fun _ => ?_⟩
      exact htp _ (hf.repl hz') s p hs hp hadj q' (f p) hq (hz'.old hf htf hp)
    · refine ⟨fun h => ?_, fun h => (hadj h).elim⟩
      obtain ⟨w, hw, h1, h2⟩ := G.common s p hs hp hsz hadj
      have hwp : w ≠ p := fun e => G.irrefl p (e ▸ h2)
      have := (hq w hw).mpr h1
      rw [repl_ne z' hwp] at this
      exact (htf _ _ _ h (hf p w hp hw h2) this).elim

/-! ### Relabellings -/

/-- `g` is an isomorphism from `G` onto `G'` (on names) -/
structure Iso (G G' : NG) (g : ℕ → ℕ) : Prop where
  val : ∀ p, G.val p → G'.val (g p)
  adj : ∀ p q, G.val p → G.val q → (G'.adj (g p) (g q) ↔ G.adj p q)
  surj : ∀ p', G'.val p' → ∃ p, G.val p ∧ g p = p'

variable {G' : NG} {g : ℕ → ℕ}

theorem Hom.comp (hf : G'.Hom H f) (hg : Iso G G' g) : G.Hom H (f ∘ g) :=
  fun p q hp hq h => hf _ _ (hg.val p hp) (hg.val q hq) ((hg.adj p q hp hq).mpr h)

theorem Tw.comp {x : V} {z : ℕ} (hg : Iso G G' g) (hz : G.val z) (h : G'.Tw H f x (g z)) :
    G.Tw H (f ∘ g) x z := fun p hp => by
  rw [← hg.adj z p hz hp]; exact h _ (hg.val p hp)

theorem Tw.uncomp {x : V} {z : ℕ} (hg : Iso G G' g) (hz : G.val z) (h : G.Tw H (f ∘ g) x z) :
    G'.Tw H f x (g z) := fun p' hp' => by
  obtain ⟨p, hp, rfl⟩ := hg.surj p' hp'
  rw [hg.adj z p hz hp]; exact h p hp

theorem Iso.symm_adj (hg : Iso G G' g) {p : ℕ} (hp : G.val p) {q' : ℕ} (hq' : G'.val q') :
    ∃ q, G.val q ∧ g q = q' := hg.surj q' hq'

end NG

end ZoomN3
