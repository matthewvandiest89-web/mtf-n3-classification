/-
Theorem V1 (paper Theorem 7.1, proved in Appendix A.2; [LPR, Prop. 3.7]): a twin-free maximal
triangle-free graph with at least two vertices and without induced 6-cycle is an Andrásfai graph.
Corollary V1′ (paper Corollary 7.2): such a graph with `χ ≥ 4` has an induced 6-cycle.

Formalization.  A *copy* of `Γ_k` in `H` is a map `f : ℕ → V`, injective on `[0, n)`, `n = 3k − 1`,
with `f p ∼ f q ⇔ AN k p q` (adjacency of `Γ_k` on representatives, linear arithmetic).
Rotations and the reflection of `Γ_k` act on copies (`Copy.rot`, `Copy.refl`); an `Ω`-twin of `q` is
a vertex `x` with `x ∼ f p ⇔ AN k q p` for `p < n`.  The hexagon principle (HP) needs no
distinctness: six vertices with the cycle edges and two non-edges among the long diagonals *are* an
induced hexagon once the graph is triangle-free.
-/
import ZoomN3.Andrasfai

namespace ZoomN3
namespace V1

/-- adjacency of `Γ_k` on `[0, 3k − 1)` -/
def AN (k p q : ℕ) : Prop := (p + k ≤ q ∧ q + 1 ≤ p + 2 * k) ∨ (q + k ≤ p ∧ p + 1 ≤ q + 2 * k)

theorem AN.symm {k p q : ℕ} (h : AN k p q) : AN k q p := by unfold AN at *; omega

theorem AN_irrefl (k p : ℕ) (hk : 1 ≤ k) : ¬ AN k p p := by unfold AN; omega

/-- rotation of `[0, n)` -/
def rt (n j s : ℕ) : ℕ := if s + j < n then s + j else s + j - n

/-- reflection of `[0, n)` -/
def rf (n s : ℕ) : ℕ := if s = 0 then 0 else n - s

section Arith
variable {k : ℕ}

theorem rt_lt {n j s : ℕ} (hj : j < n) (hs : s < n) : rt n j s < n := by unfold rt; split_ifs <;> omega

theorem rf_lt {n s : ℕ} (hs : s < n) : rf n s < n := by unfold rf; split_ifs <;> omega

theorem AN_rt {j s t : ℕ} (hj : j < 3 * k - 1) (hs : s < 3 * k - 1) (ht : t < 3 * k - 1) :
    AN k (rt (3 * k - 1) j s) (rt (3 * k - 1) j t) ↔ AN k s t := by
  unfold rt AN; split_ifs <;> omega

theorem AN_rf {s t : ℕ} (hs : s < 3 * k - 1) (ht : t < 3 * k - 1) :
    AN k (rf (3 * k - 1) s) (rf (3 * k - 1) t) ↔ AN k s t := by
  unfold rf AN; split_ifs <;> omega

theorem rt_surj {n j p : ℕ} (hj : j < n) (hp : p < n) : ∃ s, s < n ∧ rt n j s = p := by
  by_cases h : j ≤ p
  · exact ⟨p - j, by omega, by unfold rt; split_ifs <;> omega⟩
  · exact ⟨p + n - j, by omega, by unfold rt; split_ifs <;> omega⟩

theorem rf_surj {n p : ℕ} (hp : p < n) : ∃ s, s < n ∧ rf n s = p := by
  by_cases h : p = 0
  · exact ⟨0, by omega, by unfold rf; simp [h]⟩
  · exact ⟨n - p, by omega, by unfold rf; split_ifs <;> omega⟩

/-- `Γ_k` is twin-free -/
theorem AN_twin (hk : 1 ≤ k) {p q : ℕ} (hp : p < 3 * k - 1) (hq : q < 3 * k - 1)
    (h : ∀ r, r < 3 * k - 1 → (AN k p r ↔ AN k q r)) : p = q := by
  have key := andrasfai_twinFree k hk ⟨p, hp⟩ ⟨q, hq⟩ (fun z => by
    rw [andrasfai_adj_nat hk, andrasfai_adj_nat hk]
    exact h z.val z.2)
  simpa using key

/-- common neighbours in `Γ_k` -/
theorem AN_common (hk : 1 ≤ k) {p q : ℕ} (hp : p < 3 * k - 1) (hq : q < 3 * k - 1) (hne : p ≠ q)
    (hn : ¬ AN k p q) : ∃ r, r < 3 * k - 1 ∧ AN k p r ∧ AN k q r := by
  obtain ⟨c, h1, h2⟩ := andrasfai_commonNbr k hk ⟨p, hp⟩ ⟨q, hq⟩ (by simpa using hne)
    (by rw [andrasfai_adj_nat hk]; exact hn)
  rw [andrasfai_adj_nat hk] at h1 h2
  exact ⟨c.val, c.2, h1, h2⟩

/-- index map of the insertion `Γ_k → Γ_{k+1}` (Step 2 (b)) -/
def dec (k t : ℕ) : ℕ := if t = 0 then 0 else if t ≤ k then t - 1 else if t ≤ 2 * k + 1 then t - 2 else t - 3

/-- old indices: not `1`, `k + 1`, `2k + 2` -/
def Old (k t : ℕ) : Prop := t ≠ 1 ∧ t ≠ k + 1 ∧ t ≠ 2 * k + 2

theorem dec_lt {k t : ℕ} (hk : 1 ≤ k) (ht : t < 3 * (k + 1) - 1) (ho : Old k t) : dec k t < 3 * k - 1 := by
  unfold dec Old at *; split_ifs <;> omega

theorem dec_inj {k p q : ℕ} (hp : p < 3 * (k + 1) - 1) (hq : q < 3 * (k + 1) - 1) (hop : Old k p)
    (hoq : Old k q) (h : dec k p = dec k q) : p = q := by
  unfold dec Old at *; split_ifs at h <;> omega

theorem dec_AN {k p q : ℕ} (hk : 1 ≤ k) (hp : p < 3 * (k + 1) - 1) (hq : q < 3 * (k + 1) - 1)
    (hop : Old k p) (hoq : Old k q) (h : AN (k + 1) p q) : AN k (dec k p) (dec k q) := by
  unfold dec Old AN at *; split_ifs <;> omega

theorem dec_x {k q : ℕ} (hk : 1 ≤ k) (hq : q < 3 * (k + 1) - 1) (hoq : Old k q)
    (h : AN (k + 1) 1 q) : AN k 0 (dec k q) := by
  unfold dec Old AN at *; split_ifs <;> omega

theorem dec_y {k q : ℕ} (hk : 1 ≤ k) (hq : q < 3 * (k + 1) - 1) (hoq : Old k q)
    (h : AN (k + 1) (k + 1) q) : AN k k (dec k q) := by
  unfold dec Old AN at *; split_ifs <;> omega

theorem dec_r {k q : ℕ} (hk : 1 ≤ k) (hq : q < 3 * (k + 1) - 1) (hoq : Old k q)
    (h : AN (k + 1) (2 * k + 2) q) : 1 ≤ dec k q ∧ dec k q + 1 ≤ k := by
  unfold dec Old AN at *; split_ifs <;> omega

end Arith

variable {V : Type} {H : SimpleGraph V}

/-- (HP) hexagon principle -/
theorem hexP (hno : ¬ HasInducedHexagon H) (htf : TriFree H) {v0 v1 v2 v3 v4 v5 : V}
    (e01 : H.Adj v0 v1) (e12 : H.Adj v1 v2) (e23 : H.Adj v2 v3) (e34 : H.Adj v3 v4)
    (e45 : H.Adj v4 v5) (e50 : H.Adj v5 v0) (n14 : ¬ H.Adj v1 v4) (n25 : ¬ H.Adj v2 v5) :
    H.Adj v0 v3 := by
  by_contra n03
  apply hno
  refine ⟨![v0, v1, v2, v3, v4, v5], fun i j => ?_⟩
  have t := fun a b c => htf a b c
  fin_cases i <;> fin_cases j <;>
    simp only [hexAdj, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.mk_one, Fin.reduceFinMk] <;>
    norm_num <;>
    first
    | exact H.loopless.irrefl _
    | assumption
    | exact SimpleGraph.Adj.symm ‹_›
    | exact fun h => n03 h.symm
    | exact fun h => n14 h.symm
    | exact fun h => n25 h.symm
    | exact fun h => t _ _ _ e01 e12 h
    | exact fun h => t _ _ _ e01 e12 h.symm
    | exact fun h => t _ _ _ e12 e23 h
    | exact fun h => t _ _ _ e12 e23 h.symm
    | exact fun h => t _ _ _ e23 e34 h
    | exact fun h => t _ _ _ e23 e34 h.symm
    | exact fun h => t _ _ _ e34 e45 h
    | exact fun h => t _ _ _ e34 e45 h.symm
    | exact fun h => t _ _ _ e45 e50 h
    | exact fun h => t _ _ _ e45 e50 h.symm
    | exact fun h => t _ _ _ e50 e01 h
    | exact fun h => t _ _ _ e50 e01 h.symm

/-! ### Copies of `Γ_k` -/

/-- a copy of `Γ_k` in `H` (induced: adjacency is exactly `AN k`) -/
structure Copy (H : SimpleGraph V) (k : ℕ) where
  f : ℕ → V
  adj : ∀ p q, p < 3 * k - 1 → q < 3 * k - 1 → (H.Adj (f p) (f q) ↔ AN k p q)
  inj : ∀ p q, p < 3 * k - 1 → q < 3 * k - 1 → f p = f q → p = q

/-- `x` is an `Ω`-twin of `q` -/
def Tw {k : ℕ} (C : Copy H k) (x : V) (q : ℕ) : Prop :=
  ∀ p, p < 3 * k - 1 → (H.Adj x (C.f p) ↔ AN k q p)

namespace Copy
variable {k : ℕ} (C : Copy H k)

theorem tw_self {q : ℕ} (hq : q < 3 * k - 1) : Tw C (C.f q) q := fun p hp => C.adj q p hq hp

/-- an `Ω`-twin of `q` lying in `Ω` is `f q` -/
theorem tw_in (hk : 1 ≤ k) {p q : ℕ} (hp : p < 3 * k - 1) (hq : q < 3 * k - 1) (h : Tw C (C.f p) q) :
    p = q :=
  AN_twin hk hp hq fun r hr => (C.adj p r hp hr).symm.trans (h r hr)

/-- the twin of a vertex is unique -/
theorem tw_unique (hk : 1 ≤ k) {x : V} {p q : ℕ} (hp : p < 3 * k - 1) (hq : q < 3 * k - 1)
    (h1 : Tw C x p) (h2 : Tw C x q) : p = q :=
  AN_twin hk hp hq fun r hr => (h1 r hr).symm.trans (h2 r hr)

open Classical in
/-- `Ω(x)`: `x` in the role of `q` -/
noncomputable def repl (hk : 1 ≤ k) (q : ℕ) (hq : q < 3 * k - 1) (x : V) (hx : Tw C x q) : Copy H k where
  f p := if p = q then x else C.f p
  adj p r hp hr := by
    by_cases h1 : p = q <;> by_cases h2 : r = q
    · subst h1 h2
      simp only [ite_true]
      exact ⟨fun h => absurd h (H.loopless.irrefl _), fun h => absurd h (AN_irrefl k _ hk)⟩
    · subst h1
      simp only [ite_true, h2, ite_false]
      exact hx r hr
    · subst h2
      simp only [ite_true, h1, ite_false]
      exact ⟨fun h => AN.symm ((hx p hp).mp h.symm), fun h => ((hx p hp).mpr h.symm).symm⟩
    · simp only [h1, h2, ite_false]
      exact C.adj p r hp hr
  inj p r hp hr he := by
    by_cases h1 : p = q <;> by_cases h2 : r = q
    · rw [h1, h2]
    · subst h1
      simp only [h2, ite_true, ite_false] at he
      rw [he] at hx
      exact absurd (C.tw_in hk hr hp hx) h2
    · subst h2
      simp only [h1, ite_true, ite_false] at he
      rw [← he] at hx
      exact absurd (C.tw_in hk hp hr hx) h1
    · simp only [h1, h2, ite_false] at he
      exact C.inj p r hp hr he

theorem repl_f_ne (hk : 1 ≤ k) {q : ℕ} (hq : q < 3 * k - 1) {x : V} (hx : Tw C x q) {p : ℕ}
    (hp : p ≠ q) : (C.repl hk q hq x hx).f p = C.f p := by
  simp [repl, hp]

theorem repl_f_eq (hk : 1 ≤ k) {q : ℕ} (hq : q < 3 * k - 1) {x : V} (hx : Tw C x q) :
    (C.repl hk q hq x hx).f q = x := by
  simp [repl]

/-- rotation -/
def rot (j : ℕ) (hj : j < 3 * k - 1) : Copy H k where
  f s := C.f (rt (3 * k - 1) j s)
  adj p q hp hq := by rw [C.adj _ _ (rt_lt hj hp) (rt_lt hj hq), AN_rt hj hp hq]
  inj p q hp hq he := by
    have := C.inj _ _ (rt_lt hj hp) (rt_lt hj hq) he
    unfold rt at this; split_ifs at this <;> omega

/-- reflection -/
def refl : Copy H k where
  f s := C.f (rf (3 * k - 1) s)
  adj p q hp hq := by rw [C.adj _ _ (rf_lt hp) (rf_lt hq), AN_rf hp hq]
  inj p q hp hq he := by
    have := C.inj _ _ (rf_lt hp) (rf_lt hq) he
    unfold rf at this; split_ifs at this <;> omega

theorem tw_rot {j : ℕ} (hj : j < 3 * k - 1) {x : V} {s : ℕ} (hs : s < 3 * k - 1) :
    Tw (C.rot j hj) x s ↔ Tw C x (rt (3 * k - 1) j s) := by
  constructor
  · intro h p hp
    obtain ⟨t, ht, rfl⟩ := rt_surj hj hp
    rw [AN_rt hj hs ht]; exact h t ht
  · intro h p hp
    show H.Adj x (C.f (rt _ j p)) ↔ _
    rw [h _ (rt_lt hj hp), AN_rt hj hs hp]

theorem tw_refl {x : V} {s : ℕ} (hs : s < 3 * k - 1) :
    Tw C.refl x s ↔ Tw C x (rf (3 * k - 1) s) := by
  constructor
  · intro h p hp
    obtain ⟨t, ht, rfl⟩ := rf_surj hp
    rw [AN_rf hs ht]; exact h t ht
  · intro h p hp
    show H.Adj x (C.f (rf _ p)) ↔ _
    rw [h _ (rf_lt hp), AN_rf hs hp]

end Copy

/-! ### Step 1 (Claim A) -/

section Steps
variable (hno : ¬ HasInducedHexagon H) (htf : TriFree H)
include hno htf

theorem claimA0 {k : ℕ} (hk : 2 ≤ k) (C : Copy H k) {q : V} (h0 : H.Adj q (C.f 0))
    (h2 : H.Adj q (C.f (2 * k))) : Tw C q k := by
  have E : ∀ a b, a < 3 * k - 1 → b < 3 * k - 1 → AN k a b → H.Adj (C.f a) (C.f b) :=
    fun a b ha hb h => (C.adj a b ha hb).mpr h
  have NE : ∀ a b, a < 3 * k - 1 → b < 3 * k - 1 → ¬ AN k a b → ¬ H.Adj (C.f a) (C.f b) :=
    fun a b ha hb h h' => h ((C.adj a b ha hb).mp h')
  intro p hp
  constructor
  · intro hqp
    by_contra hn
    by_cases hkp : k ≤ p
    · exact htf q (C.f 0) (C.f p) h0 (E 0 p (by omega) hp (by unfold AN at *; omega)) hqp
    · exact htf q (C.f p) (C.f (2 * k)) hqp (E p (2 * k) hp (by omega) (by unfold AN at *; omega)) h2
  · intro hA
    by_cases hp0 : p = 0
    · subst hp0; exact h0
    by_cases hp2 : p = 2 * k
    · subst hp2; exact h2
    have hm : 2 * k + 1 ≤ p ∧ p ≤ 3 * k - 2 := by unfold AN at hA; omega
    exact hexP hno htf h0 (E 0 (p - k) (by omega) (by omega) (by unfold AN; omega))
      (E (p - k) p (by omega) hp (by unfold AN; omega))
      (E p (p - 2 * k + 1) hp (by omega) (by unfold AN; omega))
      (E (p - 2 * k + 1) (2 * k) (by omega) (by omega) (by unfold AN; omega)) h2.symm
      (NE 0 (p - 2 * k + 1) (by omega) (by omega) (by unfold AN; omega))
      (NE (p - k) (2 * k) (by omega) (by omega) (by unfold AN; omega))

omit hno in
theorem claimA1 (C : Copy H 1) {q : V} (h0 : H.Adj q (C.f 0)) : Tw C q 1 := by
  intro p hp
  have hp' : p = 0 ∨ p = 1 := by omega
  rcases hp' with rfl | rfl
  · simp only [h0, true_iff]; unfold AN; omega
  · simp only [AN]
    constructor
    · intro h
      exact (htf q (C.f 0) (C.f 1) h0 ((C.adj 0 1 (by omega) (by omega)).mpr (by unfold AN; omega))
        h).elim
    · omega

/-- **Claim A**: a vertex adjacent to `f (j − k)` and `f (j + k)` is an `Ω`-twin of `j`. -/
theorem claimA {k : ℕ} (hk : 1 ≤ k) (C : Copy H k) {j : ℕ} (hj : j < 3 * k - 1) {q : V}
    (h1 : H.Adj q (C.f (rt (3 * k - 1) (3 * k - 1 - k) j)))
    (h2 : H.Adj q (C.f (rt (3 * k - 1) k j))) : Tw C q j := by
  set J := rt (3 * k - 1) (3 * k - 1 - k) j with hJ
  have hJl : J < 3 * k - 1 := rt_lt (by omega) hj
  have key : rt (3 * k - 1) J k = j := by rw [hJ]; unfold rt; split_ifs <;> omega
  rw [← key, ← (C.tw_rot hJl (by omega))]
  by_cases hk2 : 2 ≤ k
  · refine claimA0 hno htf hk2 _ ?_ ?_
    · show H.Adj q (C.f (rt _ J 0))
      have : rt (3 * k - 1) J 0 = J := by unfold rt; split_ifs <;> omega
      rw [this]; exact h1
    · show H.Adj q (C.f (rt _ J (2 * k)))
      have : rt (3 * k - 1) J (2 * k) = rt (3 * k - 1) k j := by rw [hJ]; unfold rt; split_ifs <;> omega
      rw [this]; exact h2
  · obtain rfl : k = 1 := by omega
    refine claimA1 htf _ ?_
    show H.Adj q (C.f (rt _ J 0))
    have : rt (3 * 1 - 1) J 0 = J := by unfold rt; split_ifs <;> omega
    rw [this]; exact h1

omit hno in
/-- an injective homomorphism from `Γ_m` is a copy (H triangle-free) -/
def copyOfHom {m : ℕ} (hm : 1 ≤ m) (g : ℕ → V)
    (hom : ∀ p q, p < 3 * m - 1 → q < 3 * m - 1 → AN m p q → H.Adj (g p) (g q))
    (inj : ∀ p q, p < 3 * m - 1 → q < 3 * m - 1 → g p = g q → p = q) : Copy H m where
  f := g
  adj p q hp hq := by
    refine ⟨fun h => ?_, hom p q hp hq⟩
    by_contra hn
    have hne : p ≠ q := by rintro rfl; exact H.loopless.irrefl _ h
    obtain ⟨r, hr, h1, h2⟩ := AN_common hm hp hq hne hn
    exact htf _ _ _ h (hom q r hq hr h2) (hom p r hp hr h1)
  inj := inj

omit hno in
/-- admissible triples (Step 2) -/
theorem adm {k : ℕ} (C : Copy H k) {x y r : V} {j : ℕ} (hx : Tw C x 0) (hy : Tw C y j)
    (hrx : H.Adj r x) (hry : H.Adj r y) {A B D : ℕ} (hA : A < 3 * k - 1) (hB : B < 3 * k - 1)
    (hD : D < 3 * k - 1) (h1 : AN k j A) (h2 : ¬ AN k 0 A) (h3 : AN k 0 D) (h4 : ¬ AN k j D)
    (h5 : AN k A B) (h6 : AN k B D) (hno : ¬ HasInducedHexagon H) : H.Adj r (C.f B) :=
  hexP hno htf hry ((hy A hA).mpr h1) ((C.adj A B hA hB).mpr h5) ((C.adj B D hB hD).mpr h6)
    ((hx D hD).mpr h3).symm hrx.symm (fun h => h4 ((hy D hD).mp h))
    (fun h => h2 ((hx A hA).mp h.symm))

omit hno in
/-- Step 2 (b): the copy of `Γ_{k+1}` -/
theorem insertCopy {k : ℕ} (hk : 1 ≤ k) (C : Copy H k) {x y r : V} (hx : Tw C x 0) (hy : Tw C y k)
    (hxy : ¬ H.Adj x y) (hrx : H.Adj r x) (hry : H.Adj r y)
    (hrs : ∀ s, 1 ≤ s → s + 1 ≤ k → H.Adj r (C.f s)) : Nonempty (Copy H (k + 1)) := by
  classical
  let g : ℕ → V := fun t => if t = 1 then x else if t = k + 1 then y else if t = 2 * k + 2 then r
    else C.f (dec k t)
  have g1 : g 1 = x := by simp [g]
  have gy : g (k + 1) = y := by simp [g]; omega
  have gr : g (2 * k + 2) = r := by simp [g]; omega
  have gold : ∀ t, Old k t → g t = C.f (dec k t) := fun t ⟨h1, h2, h3⟩ => by simp [g, h1, h2, h3]
  have hxf : ∀ p, p < 3 * k - 1 → x ≠ C.f p := by
    intro p hp he
    have h0 := C.tw_in hk hp (by omega) (he ▸ hx)
    rw [h0] at he
    have := (hy 0 (by omega)).mpr (by unfold AN; omega)
    rw [← he] at this
    exact hxy this.symm
  have hyf : ∀ p, p < 3 * k - 1 → y ≠ C.f p := by
    intro p hp he
    have h0 := C.tw_in hk hp (by omega) (he ▸ hy)
    rw [h0] at he
    have := (hx k (by omega)).mpr (by unfold AN; omega)
    rw [← he] at this
    exact hxy this
  have hrf : ∀ p, p < 3 * k - 1 → r ≠ C.f p := by
    intro p hp he
    have h1 := (hx p hp).mp (he ▸ hrx.symm)
    have h2 := (hy p hp).mp (he ▸ hry.symm)
    unfold AN at h1 h2; omega
  have hxy' : x ≠ y := fun h => by
    have := (hx k (by omega)).mpr (by unfold AN; omega)
    have h2 := (hy k (by omega)).mp (h ▸ this)
    exact AN_irrefl k k hk h2
  have hrx' : r ≠ x := fun h => H.loopless.irrefl _ (h ▸ hrx)
  have hry' : r ≠ y := fun h => H.loopless.irrefl _ (h ▸ hry)
  have cls : ∀ t, t = 1 ∨ t = k + 1 ∨ t = 2 * k + 2 ∨ Old k t := fun t => by
    unfold Old; omega
  have nA : ∀ p q, AN (k + 1) p q → p ≠ q := fun p q h e => by subst e; exact AN_irrefl _ _ (by omega) h
  refine ⟨copyOfHom htf (by omega : 1 ≤ k + 1) g ?_ ?_⟩
  · intro p q hp hq h
    rcases cls p with rfl | rfl | rfl | hop <;> rcases cls q with rfl | rfl | rfl | hoq
    · exact absurd rfl (nA _ _ h)
    · exact absurd h (by unfold AN; omega)
    · rw [g1, gr]; exact hrx.symm
    · rw [g1, gold _ hoq]; exact (hx _ (dec_lt hk hq hoq)).mpr (dec_x hk hq hoq h)
    · exact absurd h (by unfold AN; omega)
    · exact absurd rfl (nA _ _ h)
    · rw [gy, gr]; exact hry.symm
    · rw [gy, gold _ hoq]; exact (hy _ (dec_lt hk hq hoq)).mpr (dec_y hk hq hoq h)
    · rw [g1, gr]; exact hrx
    · rw [gy, gr]; exact hry
    · exact absurd rfl (nA _ _ h)
    · rw [gr, gold _ hoq]
      have := dec_r hk hq hoq h
      exact hrs _ this.1 this.2
    · rw [g1, gold _ hop]; exact ((hx _ (dec_lt hk hp hop)).mpr (dec_x hk hp hop h.symm)).symm
    · rw [gy, gold _ hop]; exact ((hy _ (dec_lt hk hp hop)).mpr (dec_y hk hp hop h.symm)).symm
    · rw [gr, gold _ hop]
      have := dec_r hk hp hop h.symm
      exact (hrs _ this.1 this.2).symm
    · rw [gold _ hop, gold _ hoq]
      exact (C.adj _ _ (dec_lt hk hp hop) (dec_lt hk hq hoq)).mpr (dec_AN hk hp hq hop hoq h)
  · intro p q hp hq he
    rcases cls p with rfl | rfl | rfl | hop <;> rcases cls q with rfl | rfl | rfl | hoq
    · rfl
    · rw [g1, gy] at he; exact absurd he hxy'
    · rw [g1, gr] at he; exact absurd he.symm hrx'
    · rw [g1, gold _ hoq] at he; exact absurd he (hxf _ (dec_lt hk hq hoq))
    · rw [g1, gy] at he; exact absurd he.symm hxy'
    · rfl
    · rw [gy, gr] at he; exact absurd he.symm hry'
    · rw [gy, gold _ hoq] at he; exact absurd he (hyf _ (dec_lt hk hq hoq))
    · rw [g1, gr] at he; exact absurd he hrx'
    · rw [gy, gr] at he; exact absurd he hry'
    · rfl
    · rw [gr, gold _ hoq] at he; exact absurd he (hrf _ (dec_lt hk hq hoq))
    · rw [g1, gold _ hop] at he; exact absurd he.symm (hxf _ (dec_lt hk hp hop))
    · rw [gy, gold _ hop] at he; exact absurd he.symm (hyf _ (dec_lt hk hp hop))
    · rw [gr, gold _ hop] at he; exact absurd he.symm (hrf _ (dec_lt hk hp hop))
    · rw [gold _ hop, gold _ hoq] at he
      exact dec_inj hp hq hop hoq (C.inj _ _ (dec_lt hk hp hop) (dec_lt hk hq hoq) he)

/-- Step 2, normalised: the edge is `{0, j}`, `k ≤ j ≤ 2k − 2`. -/
theorem twin_norm (hcn : CommonNbr H) {k : ℕ} (hk : 1 ≤ k) (hmax : Copy H (k + 1) → False)
    (C : Copy H k) {j : ℕ} (hj1 : k ≤ j) (hj2 : j = k ∨ j + 2 ≤ 2 * k) {x y : V} (hx : Tw C x 0)
    (hy : Tw C y j) : H.Adj x y := by
  by_contra hxy
  have hne : x ≠ y := by
    rintro rfl
    have := C.tw_unique hk (by omega) (by omega) hx hy
    omega
  obtain ⟨r, hrx, hry⟩ := hcn x y hne hxy
  have hrx' := hrx.symm
  have hry' := hry.symm
  by_cases hlong : k < j
  · have hj2 : j + 2 ≤ 2 * k := by omega
    have hB1 := adm htf C hx hy hrx' hry' (A := j - k) (B := 2 * k) (D := k) (by omega) (by omega)
      (by omega) (by unfold AN; omega) (by unfold AN; omega) (by unfold AN; omega)
      (by unfold AN; omega) (by unfold AN; omega) (by unfold AN; omega) hno
    have hB2 := adm htf C hx hy hrx' hry' (A := j + k) (B := k - 1) (D := 2 * k - 1) (by omega)
      (by omega) (by omega) (by unfold AN; omega) (by unfold AN; omega) (by unfold AN; omega)
      (by unfold AN; omega) (by unfold AN; omega) (by unfold AN; omega) hno
    exact htf _ _ _ hB1 ((C.adj _ _ (by omega) (by omega)).mpr (by unfold AN; omega)) hB2
  · obtain rfl : j = k := by omega
    have hrs : ∀ s, 1 ≤ s → s + 1 ≤ j → H.Adj r (C.f s) := fun s h1 h2 =>
      adm htf C hx hy hrx' hry' (A := s + 2 * j - 1) (B := s) (D := s + j) (by omega) (by omega)
        (by omega) (by unfold AN; omega) (by unfold AN; omega) (by unfold AN; omega)
        (by unfold AN; omega) (by unfold AN; omega) (by unfold AN; omega) hno
    obtain ⟨C'⟩ := insertCopy htf hk C hx hy hxy hrx' hry' hrs
    exact hmax C'

/-- **Step 2 (twin property)** -/
theorem twin_prop (hcn : CommonNbr H) {k : ℕ} (hk : 1 ≤ k) (hmax : Copy H (k + 1) → False)
    (C : Copy H k) {p p' : ℕ} (hp : p < 3 * k - 1) (hp' : p' < 3 * k - 1) (he : AN k p p')
    {x y : V} (hx : Tw C x p) (hy : Tw C y p') : H.Adj x y := by
  obtain ⟨s, hs, hsp⟩ := rt_surj hp hp'
  have hx1 : Tw (C.rot p hp) x 0 := by
    rw [C.tw_rot hp (by omega)]; convert hx using 1; unfold rt; split_ifs <;> omega
  have hy1 : Tw (C.rot p hp) y s := by rw [C.tw_rot hp hs, hsp]; exact hy
  have h0s : AN k 0 s := by
    have := (AN_rt (k := k) hp (by omega : 0 < 3 * k - 1) hs).mp
    rw [hsp] at this
    exact this (by convert he using 2; unfold rt; split_ifs <;> omega)
  by_cases hs2 : s + 2 ≤ 2 * k
  · exact twin_norm hno htf hcn hk hmax _ (by unfold AN at h0s; omega) (Or.inr hs2) hx1 hy1
  · have hx2 : Tw (C.rot p hp).refl x 0 := by
      rw [Copy.tw_refl _ (by omega)]; convert hx1 using 1; unfold rf; simp
    have hy2 : Tw (C.rot p hp).refl y k := by
      rw [Copy.tw_refl _ (by omega)]; convert hy1 using 1; unfold rf; split_ifs <;> unfold AN at h0s <;> omega
    exact twin_norm hno htf hcn hk hmax _ le_rfl (Or.inl rfl) hx2 hy2

/-- **Step 3 (exchange)** -/
theorem exchange (hcn : CommonNbr H) {k : ℕ} (hk : 1 ≤ k) (hmax : Copy H (k + 1) → False)
    (C : Copy H k) {z : ℕ} (hz : z < 3 * k - 1) {z' : V} (hz' : Tw C z' z) {q : ℕ}
    (hq : q < 3 * k - 1) (hqz : q ≠ z) {q' : V} (h : Tw (C.repl hk z hz z' hz') q' q) :
    Tw C q' q := by
  intro p hp
  by_cases hpz : p = z
  · subst hpz
    by_cases hA : AN k q p
    · simp only [hA, iff_true]
      have hz2 : Tw (C.repl hk p hz z' hz') (C.f p) p := by
        intro t ht
        by_cases htp : t = p
        · subst htp
          rw [C.repl_f_eq hk hz hz', SimpleGraph.adj_comm]
          exact hz' t ht
        · rw [C.repl_f_ne hk hz hz' htp]; exact C.adj p t hz ht
      exact twin_prop hno htf hcn hk hmax _ hq hz hA h hz2
    · simp only [hA, iff_false]
      intro hadj
      obtain ⟨t, ht, h1, h2⟩ := AN_common hk hq hz hqz hA
      have htp : t ≠ p := fun e => AN_irrefl k p hk (e ▸ h2)
      have := (h t ht).mpr h1
      rw [C.repl_f_ne hk hz hz' htp] at this
      exact htf _ _ _ this ((C.adj t p ht hz).mpr h2.symm) hadj
  · have := h p hp
    rwa [C.repl_f_ne hk hz hz' hpz] at this

omit hno htf in
/-- a boundary point of the neighbourhood trace -/
theorem exists_boundary {n : ℕ} (S : ℕ → Prop) (hp : ∃ p, p < n ∧ S p) (hu : ∃ u, u < n ∧ ¬ S u) :
    ∃ t, t < n ∧ S t ∧ ¬ S (rt n (n - 1) t) := by
  classical
  obtain ⟨p, hpn, hpS⟩ := hp
  have hex : ∃ t, S t := ⟨p, hpS⟩
  let t0 := Nat.find hex
  have ht0 : S t0 := Nat.find_spec hex
  have ht0p : t0 ≤ p := Nat.find_min' hex hpS
  by_cases h0 : t0 = 0
  · obtain ⟨u, hun, huS⟩ := hu
    have hP : ∃ u, u < n ∧ ¬ S u := ⟨u, hun, huS⟩
    let u0 := Nat.findGreatest (fun u => u < n ∧ ¬ S u) n
    have hu0 : u0 < n ∧ ¬ S u0 := Nat.findGreatest_spec (P := fun u => u < n ∧ ¬ S u)
      (m := u) (by omega) ⟨hun, huS⟩
    have hu0a := hu0.1
    by_cases hlast : u0 + 1 = n
    · refine ⟨0, by omega, h0 ▸ ht0, ?_⟩
      have : rt n (n - 1) 0 = u0 := by unfold rt; split_ifs <;> omega
      rw [this]; exact hu0.2
    · have hS : S (u0 + 1) := by
        by_contra hc
        have h1 : u0 + 1 ≤ n := by omega
        have h2 : u0 + 1 < n := by omega
        have := Nat.le_findGreatest (P := fun u => u < n ∧ ¬ S u) h1 ⟨h2, hc⟩
        omega
      refine ⟨u0 + 1, by omega, hS, ?_⟩
      have : rt n (n - 1) (u0 + 1) = u0 := by unfold rt; split_ifs <;> omega
      rw [this]; exact hu0.2
  · refine ⟨t0, by omega, ht0, ?_⟩
    have : rt n (n - 1) t0 = t0 - 1 := by unfold rt; split_ifs <;> omega
    rw [this]
    exact Nat.find_min hex (by omega)

/-- **Step 4 (Claim B)**: a vertex with a neighbour in `Ω` is an `Ω`-twin. -/
theorem claimB (hcn : CommonNbr H) {k : ℕ} (hk : 1 ≤ k) (hmax : Copy H (k + 1) → False)
    (C : Copy H k) {q : V} (hq : ∃ p, p < 3 * k - 1 ∧ H.Adj q (C.f p)) :
    ∃ i, i < 3 * k - 1 ∧ Tw C q i := by
  have hu : ∃ u, u < 3 * k - 1 ∧ ¬ H.Adj q (C.f u) := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact htf _ _ _ (hc 0 (by omega)) ((C.adj 0 k (by omega) (by omega)).mpr (by unfold AN; omega))
      (hc k (by omega))
  obtain ⟨t, ht, hS, hnS⟩ := exists_boundary (fun p => H.Adj q (C.f p)) hq hu
  set J := rt (3 * k - 1) (3 * k - 1 - k) t with hJ
  have hJl : J < 3 * k - 1 := rt_lt (by omega) ht
  let C' := C.rot J hJl
  have hk' : C'.f k = C.f t := by
    show C.f (rt _ J k) = _
    congr 1; rw [hJ]; unfold rt; split_ifs <;> omega
  have hk1 : C'.f (k - 1) = C.f (rt (3 * k - 1) (3 * k - 1 - 1) t) := by
    show C.f (rt _ J (k - 1)) = _
    congr 1; rw [hJ]; unfold rt; split_ifs <;> omega
  suffices hs : ∃ i, i < 3 * k - 1 ∧ Tw C' q i by
    obtain ⟨i, hi, hti⟩ := hs
    exact ⟨_, rt_lt hJl hi, (C.tw_rot hJl hi).mp hti⟩
  have hqk : H.Adj q (C'.f k) := hk' ▸ hS
  have hqk1 : ¬ H.Adj q (C'.f (k - 1)) := hk1 ▸ hnS
  have E : ∀ a b, a < 3 * k - 1 → b < 3 * k - 1 → AN k a b → H.Adj (C'.f a) (C'.f b) :=
    fun a b ha hb h => (C'.adj a b ha hb).mpr h
  by_cases hk2 : k = 1
  · subst hk2
    refine ⟨0, by omega, fun p hp => ?_⟩
    have : p = 0 ∨ p = 1 := by omega
    rcases this with rfl | rfl
    · simp only [hqk1, false_iff]; unfold AN; omega
    · simp only [hqk, true_iff]; unfold AN; omega
  have r0 : rt (3 * k - 1) (3 * k - 1 - k) 0 = 2 * k - 1 := by unfold rt; split_ifs <;> omega
  have r1 : rt (3 * k - 1) k 0 = k := by unfold rt; split_ifs <;> omega
  by_cases h2k : H.Adj q (C'.f (2 * k - 1))
  · exact ⟨0, by omega, claimA hno htf hk C' (by omega) (by rw [r0]; exact h2k) (by rw [r1]; exact hqk)⟩
  have hne : q ≠ C'.f (k - 1) := by
    intro e
    rw [e] at hqk
    exact absurd ((C'.adj _ _ (by omega) (by omega)).mp hqk) (by unfold AN; omega)
  obtain ⟨z, hqz, hz1⟩ := hcn _ _ hne hqk1
  have hz0 : H.Adj z (C'.f 0) :=
    hexP hno htf hqz.symm hqk (E k 0 (by omega) (by omega) (by unfold AN; omega))
      (E 0 (2 * k - 1) (by omega) (by omega) (by unfold AN; omega))
      (E (2 * k - 1) (k - 1) (by omega) (by omega) (by unfold AN; omega)) hz1 h2k
      (fun h => absurd ((C'.adj _ _ (by omega) (by omega)).mp h) (by unfold AN; omega))
  have s0 : rt (3 * k - 1) (3 * k - 1 - k) (2 * k - 1) = k - 1 := by unfold rt; split_ifs <;> omega
  have s1 : rt (3 * k - 1) k (2 * k - 1) = 0 := by unfold rt; split_ifs <;> omega
  have hzT : Tw C' z (2 * k - 1) :=
    claimA hno htf hk C' (by omega) (by rw [s0]; exact hz1.symm) (by rw [s1]; exact hz0)
  let C'' := C'.repl hk (2 * k - 1) (by omega) z hzT
  have hqT : Tw C'' q 0 := by
    refine claimA hno htf hk C'' (by omega) ?_ ?_
    · rw [r0, C'.repl_f_eq]; exact hqz
    · rw [r1, C'.repl_f_ne hk (by omega) hzT (by omega)]; exact hqk
  exact ⟨0, by omega, exchange hno htf hcn hk hmax C' (by omega) hzT (by omega) (by omega) hqT⟩

/-- **Step 5**: every vertex is an `Ω`-twin. -/
theorem allTwin (hcn : CommonNbr H) {k : ℕ} (hk : 1 ≤ k) (hmax : Copy H (k + 1) → False)
    (C : Copy H k) (q : V) : ∃ i, i < 3 * k - 1 ∧ Tw C q i := by
  by_cases hq : ∃ p, p < 3 * k - 1 ∧ H.Adj q (C.f p)
  · exact claimB hno htf hcn hk hmax C hq
  simp only [not_exists, not_and] at hq
  have hne : q ≠ C.f 0 := by
    rintro rfl
    exact hq k (by omega) ((C.adj 0 k (by omega) (by omega)).mpr (by unfold AN; omega))
  obtain ⟨z, hqz, hz0⟩ := hcn q (C.f 0) hne (hq 0 (by omega))
  obtain ⟨j, hj, hzj⟩ := claimB hno htf hcn hk hmax C ⟨0, by omega, hz0.symm⟩
  let C' := C.repl hk j hj z hzj
  obtain ⟨i, hi, hqi⟩ := claimB hno htf hcn hk hmax C' ⟨j, hj, by rw [C.repl_f_eq]; exact hqz⟩
  have hij : i ≠ j := by
    rintro rfl
    have := (hqi i hi).mp (by rw [C.repl_f_eq]; exact hqz)
    exact AN_irrefl k i hk this
  exact ⟨i, hi, exchange hno htf hcn hk hmax C hj hzj hi hij hqi⟩

/-- **Step 6**: `H ≅ Γ_k`. -/
theorem iso_of_max (htw : TwinFree H) (hcn : CommonNbr H) {k : ℕ} (hk : 1 ≤ k)
    (hmax : Copy H (k + 1) → False) (C : Copy H k) : Nonempty (H ≃g andrasfai k) := by
  classical
  choose π hπ using fun v => allTwin hno htf hcn hk hmax C v
  have hπf : ∀ p, p < 3 * k - 1 → π (C.f p) = p := fun p hp =>
    C.tw_unique hk (hπ _).1 hp (hπ _).2 (C.tw_self hp)
  have key : ∀ u v, H.Adj u v ↔ AN k (π u) (π v) := by
    intro u v
    refine ⟨fun h => ?_, fun h => twin_prop hno htf hcn hk hmax C (hπ u).1 (hπ v).1 h (hπ u).2 (hπ v).2⟩
    by_contra hn
    by_cases he : π u = π v
    · have ht := rt_lt (by omega : k < 3 * k - 1) (hπ u).1
      have hA : AN k (π u) (rt (3 * k - 1) k (π u)) := by unfold rt AN; split_ifs <;> omega
      have h1 := ((hπ u).2 _ ht).mpr hA
      have h2 := ((hπ v).2 _ ht).mpr (he ▸ hA)
      exact htf _ _ _ h h2 h1
    · obtain ⟨t, ht, h1, h2⟩ := AN_common hk (hπ u).1 (hπ v).1 he hn
      exact htf _ _ _ h (((hπ v).2 _ ht).mpr h2) (((hπ u).2 _ ht).mpr h1)
  have hsurj : ∀ v, C.f (π v) = v := by
    intro v
    refine htw _ _ fun w => ?_
    rw [key, key, hπf _ (hπ v).1]
  let e : Fin (3 * k - 1) → V := fun i => C.f i.val
  have hbij : Function.Bijective e := by
    refine ⟨fun a b h => Fin.ext (C.inj _ _ a.2 b.2 h), fun v => ⟨⟨π v, (hπ v).1⟩, hsurj v⟩⟩
  let E := Equiv.ofBijective e hbij
  have hE : ∀ a b : Fin (3 * k - 1), H.Adj (E a) (E b) ↔ (andrasfai k).Adj a b := by
    intro a b
    show H.Adj (C.f a.val) (C.f b.val) ↔ _
    rw [C.adj _ _ a.2 b.2, andrasfai_adj_nat hk]; rfl
  exact ⟨SimpleGraph.Iso.symm { toEquiv := E, map_rel_iff' := fun {a b} => hE a b }⟩

end Steps

/-- **Theorem V1**: twin-free MTF, at least two vertices, no induced 6-cycle ⇒ Andrásfai. -/
theorem theoremV1 {V : Type} [Fintype V] (H : SimpleGraph V) (htw : TwinFree H) (hm : IsMTF H)
    (hV : 2 ≤ Fintype.card V) (hno : ¬ HasInducedHexagon H) :
    ∃ k, 1 ≤ k ∧ Nonempty (H ≃g andrasfai k) := by
  classical
  have hbound : ∀ k, Nonempty (Copy H k) → 3 * k - 1 ≤ Fintype.card V := by
    rintro k ⟨C⟩
    have := Fintype.card_le_of_injective (fun i : Fin (3 * k - 1) => C.f i.val)
      (fun a b h => Fin.ext (C.inj _ _ a.2 b.2 h))
    simpa using this
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a⟩ : Nonempty V := inferInstance
  obtain ⟨b, hab⟩ := hm.exists_adj a
  have c1 : Copy H 1 :=
    { f := fun p => if p = 0 then a else b
      adj := fun p q hp hq => by
        have : p = 0 ∨ p = 1 := by omega
        have : q = 0 ∨ q = 1 := by omega
        rcases ‹p = 0 ∨ p = 1› with rfl | rfl <;> rcases ‹q = 0 ∨ q = 1› with rfl | rfl <;>
          simp [AN, hab, hab.symm]
      inj := fun p q hp hq h => by
        have hne : a ≠ b := fun e => H.loopless.irrefl _ (e ▸ hab)
        have : p = 0 ∨ p = 1 := by omega
        have : q = 0 ∨ q = 1 := by omega
        rcases ‹p = 0 ∨ p = 1› with rfl | rfl <;> rcases ‹q = 0 ∨ q = 1› with rfl | rfl <;>
          simp_all }
  let P : ℕ → Prop := fun k => 1 ≤ k ∧ Nonempty (Copy H k)
  let k0 := Nat.findGreatest P (Fintype.card V)
  have hk0 : P k0 := Nat.findGreatest_spec (P := P) (m := 1) (by omega) ⟨le_rfl, ⟨c1⟩⟩
  have hmax : Copy H (k0 + 1) → False := fun C => by
    have h1 := hbound _ ⟨C⟩
    have h2 : k0 + 1 ≤ Fintype.card V := by omega
    have := Nat.le_findGreatest (P := P) h2 ⟨by omega, ⟨C⟩⟩
    omega
  obtain ⟨hk1, ⟨C⟩⟩ := hk0
  exact ⟨k0, hk1, iso_of_max hno hm.1 htw hm.2 hk1 hmax C⟩

/-- **Corollary V1′**: twin-free MTF, at least two vertices, not 3-colourable ⇒ an induced
6-cycle. -/
theorem corollaryV1' {V : Type} [Fintype V] (H : SimpleGraph V) (htw : TwinFree H) (hm : IsMTF H)
    (hV : 2 ≤ Fintype.card V) (hcol : ¬ H.Colorable 3) : HasInducedHexagon H := by
  by_contra hno
  obtain ⟨k, hk, ⟨e⟩⟩ := theoremV1 H htw hm hV hno
  exact hcol (SimpleGraph.Colorable.of_hom e.toHom (andrasfai_colorable k hk))

end V1
end ZoomN3
