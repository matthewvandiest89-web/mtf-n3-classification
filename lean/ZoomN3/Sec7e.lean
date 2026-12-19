/-
Paper §5.3: "the word and the labels determine the graph" (used in Propositions 7.6, 7.8):
in the setting `S7` with a staircase at every position, `H` is isomorphic to the fat word graph
whose word lists the groups with their classes and label sets.
-/
import ZoomN3.Sec7d

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ZoomN3

/-! ### The vertex list of a fat word graph -/

def portList (groups : List (ℕ × List ℕ)) : List FWV :=
  groups.zipIdx.flatMap fun g => g.1.2.map fun l => FWV.P g.1.1 g.2 l

theorem mem_portList (groups : List (ℕ × List ℕ)) (x : FWV) :
    x ∈ portList groups ↔ ∃ k g l, x = .P k g l ∧ ∃ h : g < groups.length,
      groups[g].1 = k ∧ l ∈ groups[g].2 := by
  unfold portList
  simp only [List.mem_flatMap, List.mem_map, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨k, L, g, hg, l, hl, rfl⟩
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp hg
    exact ⟨k, g, l, rfl, h, by rw [e], by rw [e]; exact hl⟩
  · rintro ⟨k, g, l, rfl, h, e1, e2⟩
    exact ⟨groups[g].1, groups[g].2, g, List.getElem?_eq_getElem h, l, e2, by rw [e1]⟩

theorem portList_nodup (groups : List (ℕ × List ℕ)) (h : ∀ p ∈ groups, p.2.Nodup) :
    (portList groups).Nodup := by
  unfold portList
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨⟨k, L⟩, g⟩ hp
    have : (k, L) ∈ groups := (List.mem_zipIdx hp).2.2 ▸ List.getElem_mem _
    exact (h _ this).map (fun l l' e => by simpa using e)
  · have hp : (groups.zipIdx).Pairwise (fun p q => p.2 ≠ q.2) := by
      have : (groups.zipIdx.map Prod.snd).Nodup := by
        rw [List.zipIdx_map_snd]; exact List.nodup_range'
      exact List.pairwise_map.mp this
    refine hp.imp ?_
    rintro ⟨⟨k, L⟩, g⟩ ⟨⟨k', L'⟩, g'⟩ hne
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro x ⟨l, -, rfl⟩ ⟨l', -, e⟩
    simp at e
    exact hne e.2.1.symm

/-- membership in the vertex list -/
def InFW (r : ℕ × ℕ × ℕ) (groups : List (ℕ × List ℕ)) : FWV → Prop
  | .A k i => (k = 1 ∧ i ≤ sel3 r 1) ∨ (k = 2 ∧ i ≤ sel3 r 2) ∨ (k = 3 ∧ i ≤ sel3 r 3)
  | .U k j => 1 ≤ j ∧ ((k = 1 ∧ j ≤ sel3 r 1 + 1) ∨ (k = 2 ∧ j ≤ sel3 r 2 + 1) ∨
      (k = 3 ∧ j ≤ sel3 r 3 + 1))
  | .P k g l => ∃ h : g < groups.length, groups[g].1 = k ∧ l ∈ groups[g].2

theorem fwVerts_eq (r : ℕ × ℕ × ℕ) (groups : List (ℕ × List ℕ)) :
    fwVerts r groups =
      [.A 1 0, .A 2 0, .A 3 0, .U 1 (sel3 r 1 + 1), .U 2 (sel3 r 2 + 1), .U 3 (sel3 r 3 + 1)] ++
      ([1, 2, 3].flatMap fun k =>
        ((List.range (sel3 r k)).map fun i => FWV.A k (i + 1)) ++
        ((List.range (sel3 r k)).map fun j => FWV.U k (j + 1))) ++ portList groups := rfl

theorem mem_fwVerts (r : ℕ × ℕ × ℕ) (groups : List (ℕ × List ℕ)) (x : FWV) :
    x ∈ fwVerts r groups ↔ InFW r groups x := by
  have e : ∀ (n c k i : ℕ), (∃ a < n, c = k ∧ a + 1 = i) ↔ (k = c ∧ 1 ≤ i ∧ i ≤ n) :=
    fun n c k i => ⟨by rintro ⟨a, h1, h2, h3⟩; omega, fun h => ⟨i - 1, by omega, by omega, by omega⟩⟩
  rw [fwVerts_eq]
  rcases x with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, g, l⟩
  · simp [InFW, mem_portList, e]; omega
  · simp [InFW, mem_portList, e]; omega
  · simp [InFW, mem_portList]
    constructor
    · rintro ⟨g', h, ⟨rfl, rfl⟩, hl⟩; exact ⟨h, rfl, hl⟩
    · rintro ⟨h, rfl, hl⟩; exact ⟨g, h, ⟨rfl, rfl⟩, hl⟩

theorem fwVerts_nodup (r : ℕ × ℕ × ℕ) (groups : List (ℕ × List ℕ))
    (h : ∀ p ∈ groups, p.2.Nodup) : (fwVerts r groups).Nodup := by
  rw [fwVerts_eq, List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, portList_nodup groups h, ?_⟩
  · simp
  · simp [List.nodup_append, List.nodup_range, List.Nodup.map_on]
    repeat' constructor
    all_goals (intro a ha b hb e; subst e; simp at hb)
  · simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro b hb e
      subst e
      simp at hb
  · intro x hx y hy e
    subst e
    rw [mem_portList] at hy
    obtain ⟨k, g, l, rfl, -⟩ := hy
    simp at hx

/-! ### Isomorphism from a naming -/

theorem iso_of_naming {V : Type} (H : SimpleGraph V) (l : List FWV) (hl : l.Nodup)
    (nm : V → FWV) (hmem : ∀ y, nm y ∈ l) (hinj : Function.Injective nm)
    (hsurj : ∀ x ∈ l, ∃ y, nm y = x) (hadj : ∀ y y', H.Adj y y' ↔ FA (nm y) (nm y')) :
    Nonempty (H ≃g FG l) := by
  have hbij : Function.Bijective fun y => ixOf l (nm y) (hmem y) := by
    constructor
    · intro y y' e
      have := congrArg (fun i => nmOf l i.val) e
      simp only [nm_ix] at this
      exact hinj this
    · intro i
      obtain ⟨y, hy⟩ := hsurj _ (nm_mem l i)
      exact ⟨y, nm_inj hl (by rw [nm_ix]; exact hy)⟩
  refine ⟨⟨Equiv.ofBijective _ hbij, ?_⟩⟩
  intro y y'
  simp only [Equiv.ofBijective_apply]
  rw [FG_adj, nm_ix, nm_ix, hadj]

/-! ### `FA` on names -/

@[simp] theorem FA_AA (k i k' i' : ℕ) : FA (.A k i) (.A k' i') ↔ False := by simp [FA, fwAdj]
@[simp] theorem FA_UU (k i k' i' : ℕ) : FA (.U k i) (.U k' i') ↔ False := by simp [FA, fwAdj]
@[simp] theorem FA_AU (k i k' j : ℕ) : FA (.A k i) (.U k' j) ↔ (k ≠ k' ∨ j ≤ i) := by
  simp [FA, fwAdj]
@[simp] theorem FA_UA (k i k' j : ℕ) : FA (.U k' j) (.A k i) ↔ (k ≠ k' ∨ j ≤ i) := by
  simp [FA, fwAdj]
@[simp] theorem FA_PA (k g l k' i : ℕ) : FA (.P k g l) (.A k' i) ↔ (k = k' ∧ i ≤ l) := by
  simp [FA, fwAdj]
@[simp] theorem FA_AP (k g l k' i : ℕ) : FA (.A k' i) (.P k g l) ↔ (k = k' ∧ i ≤ l) := by
  simp [FA, fwAdj]
@[simp] theorem FA_PU (k g l k' j : ℕ) : FA (.P k g l) (.U k' j) ↔ (k = k' ∧ l + 1 ≤ j) := by
  simp [FA, fwAdj]
@[simp] theorem FA_UP (k g l k' j : ℕ) : FA (.U k' j) (.P k g l) ↔ (k = k' ∧ l + 1 ≤ j) := by
  simp [FA, fwAdj]
theorem FA_PP (k g l k' g' l' : ℕ) : FA (.P k g l) (.P k' g' l') ↔
    ((g < g' ∧ k' = k % 3 + 1) ∨ (g' < g ∧ k = k' % 3 + 1)) := by
  simp [FA, fwAdj]

theorem fin3_next : ∀ c0 k k' : Fin 3, ((k' - c0).val + 1 = ((k - c0).val + 1) % 3 + 1 ↔ k' = k + 1) := by
  decide
theorem fin3_dich : ∀ k k' : Fin 3, k ≠ k' → (k' = k + 1 ∧ k ≠ k' + 1) ∨ (k = k' + 1 ∧ k' ≠ k + 1) := by
  decide

/-! ### The naming of the vertices of `H` -/

open Classical

variable {V : Type} [Fintype V] {H : SimpleGraph V} {a u : Fin 3 → V}

/-- the name of a vertex -/
noncomputable def vname (H : SimpleGraph V) (a u : Fin 3 → V) (iv ix lab : Fin 3 → V → ℕ)
    (grp : V → ℕ) (c0 : Fin 3) (y : V) : FWV :=
  if h : ∃ k, ACl H a u k y then .A ((h.choose - c0).val + 1) (iv h.choose y)
  else if h : ∃ k, UCl H a u k y then .U ((h.choose - c0).val + 1) (ix h.choose y)
  else if h : ∃ k, PCl H a u k y then .P ((h.choose - c0).val + 1) (grp y) (lab h.choose y)
  else .A 0 0

variable {iv ix lab : Fin 3 → V → ℕ} {grp : V → ℕ} {c0 : Fin 3}

theorem vname_A {k : Fin 3} {y : V} (h : ACl H a u k y) :
    vname H a u iv ix lab grp c0 y = .A ((k - c0).val + 1) (iv k y) := by
  have h' : ∃ k, ACl H a u k y := ⟨k, h⟩
  unfold vname
  rw [dif_pos h', h'.choose_spec.idx h]

theorem vname_U {k : Fin 3} {y : V} (h : UCl H a u k y) :
    vname H a u iv ix lab grp c0 y = .U ((k - c0).val + 1) (ix k y) := by
  have h' : ∃ k, UCl H a u k y := ⟨k, h⟩
  unfold vname
  rw [dif_neg (fun ⟨j, hj⟩ => hj.not_UCl h), dif_pos h', h'.choose_spec.idx h]

theorem vname_P {k : Fin 3} {y : V} (h : PCl H a u k y) :
    vname H a u iv ix lab grp c0 y = .P ((k - c0).val + 1) (grp y) (lab k y) := by
  have h' : ∃ k, PCl H a u k y := ⟨k, h⟩
  unfold vname
  rw [dif_neg (fun ⟨j, hj⟩ => hj.not_PCl h), dif_neg (fun ⟨j, hj⟩ => hj.not_PCl h), dif_pos h',
    h'.choose_spec.idx h]

/-- **The word and the labels determine the graph.**  Normalisation: the class of the first group
gets the number 1, so group `g` has class number `g % 3 + 1` and the sizes are
`(r c0, r (c0+1), r (c0+2))`. -/
theorem S7.iso_fatWord {f : V → ℕ} {N : ℕ} (S : S7 H a u f grp N c0)
    {r : Fin 3 → ℕ} (hst : ∀ k, Staircase H a u k (r k) (iv k) (ix k) (lab k))
    (groups : List (ℕ × List ℕ)) (hlen : groups.length = N)
    (hg : ∀ g (h : g < groups.length), groups[g].1 = g % 3 + 1 ∧ groups[g].2.Nodup ∧
      ∀ l, l ∈ groups[g].2 ↔ ∃ k z, PCl H a u k z ∧ grp z = g ∧ lab k z = l) :
    Nonempty (H ≃g fatWord (r c0, r (c0 + 1), r (c0 + 1 + 1)) groups) := by
  have hc := S.hn.2.1.2
  rw [fatWord_eq]
  have hv3 : ∀ c0 k : Fin 3, (k - c0).val + 1 = 1 ∧ k = c0 ∨ (k - c0).val + 1 = 2 ∧ k = c0 + 1 ∨
      (k - c0).val + 1 = 3 ∧ k = c0 + 1 + 1 := by decide
  have hval : ∀ c0 : Fin 3, (c0 - c0).val + 1 = 1 ∧ (c0 + 1 - c0).val + 1 = 2 ∧
      (c0 + 1 + 1 - c0).val + 1 = 3 := by decide
  have hinj3' : ∀ c0 k k' : Fin 3, (k - c0).val + 1 = (k' - c0).val + 1 ↔ k = k' := by decide
  have hinj3 := hinj3' c0
  have hc3 : ∀ g : ℕ, (c0 + c3 g - c0).val + 1 = g % 3 + 1 := by
    intro g; rw [add_sub_cancel_left]; rfl
  apply iso_of_naming H _ (fwVerts_nodup _ _ fun p hp => by
    obtain ⟨g, hg', rfl⟩ := List.getElem_of_mem hp
    exact (hg g hg').2.1) (vname H a u iv ix lab grp c0)
  · -- names lie in the list
    intro y
    rw [mem_fwVerts]
    rcases S.hQ.cls y with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [vname_A hk]
      have := (hst k).iv_le y hk
      rcases hv3 c0 k with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [e] <;> simp [InFW, sel3] <;>
        exact this
    · rw [vname_U hk]
      have := (hst k).ix_bd y hk
      rcases hv3 c0 k with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [e] <;> simp [InFW, sel3] <;>
        exact this
    · rw [vname_P hk]
      have hlt : grp y < groups.length := by rw [hlen]; exact S.grp_lt_N hk
      refine ⟨hlt, ?_, ?_⟩
      · rw [(hg _ hlt).1, S.g_cls k y hk, hc3]
      · exact ((hg _ hlt).2.2 _).mpr ⟨k, y, hk, rfl, rfl⟩
  · -- injective
    intro y y' e
    rcases S.hQ.cls y with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      rcases S.hQ.cls y' with ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
      first
        | (rw [vname_A hk, vname_A hk'] at e
           injection e with e1 e2
           have := (hinj3 k k').mp e1
           subst this
           exact (hst k).iv_inj y y' hk hk' e2)
        | (rw [vname_U hk, vname_U hk'] at e
           injection e with e1 e2
           have := (hinj3 k k').mp e1
           subst this
           exact (hst k).ix_inj y y' hk hk' e2)
        | (rw [vname_P hk, vname_P hk'] at e
           injection e with e1 e2 e3
           have := (hinj3 k k').mp e1
           subst this
           exact S.port_unique (hst k) hk hk' e2 e3)
        | (first | rw [vname_A hk] at e | rw [vname_U hk] at e | rw [vname_P hk] at e
           first | rw [vname_A hk'] at e | rw [vname_U hk'] at e | rw [vname_P hk'] at e
           exact absurd e (by simp))
  · -- surjective onto the list
    intro x hx
    rw [mem_fwVerts] at hx
    rcases x with ⟨k, i⟩ | ⟨k, j⟩ | ⟨k, g, l⟩
    · simp only [InFW, sel3] at hx
      rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · obtain ⟨y, hy, e⟩ := (hst c0).iv_surj i (by simpa using h)
        exact ⟨y, by rw [vname_A hy, e, (hval c0).1]⟩
      · obtain ⟨y, hy, e⟩ := (hst (c0 + 1)).iv_surj i (by simpa using h)
        exact ⟨y, by rw [vname_A hy, e, (hval c0).2.1]⟩
      · obtain ⟨y, hy, e⟩ := (hst (c0 + 1 + 1)).iv_surj i (by simpa using h)
        exact ⟨y, by rw [vname_A hy, e, (hval c0).2.2]⟩
    · simp only [InFW, sel3] at hx
      obtain ⟨h1, hx⟩ := hx
      rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · obtain ⟨y, hy, e⟩ := (hst c0).ix_surj j h1 (by simpa using h)
        exact ⟨y, by rw [vname_U hy, e, (hval c0).1]⟩
      · obtain ⟨y, hy, e⟩ := (hst (c0 + 1)).ix_surj j h1 (by simpa using h)
        exact ⟨y, by rw [vname_U hy, e, (hval c0).2.1]⟩
      · obtain ⟨y, hy, e⟩ := (hst (c0 + 1 + 1)).ix_surj j h1 (by simpa using h)
        exact ⟨y, by rw [vname_U hy, e, (hval c0).2.2]⟩
    · obtain ⟨hlt, e1, e2⟩ := hx
      obtain ⟨k', z, hz, ez, el⟩ := ((hg g hlt).2.2 l).mp e2
      refine ⟨z, ?_⟩
      rw [vname_P hz, ez, el, ← e1, (hg g hlt).1, S.g_cls k' z hz, hc3, ez]
  · -- adjacency
    intro y y'
    rcases S.hQ.cls y with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      rcases S.hQ.cls y' with ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨k', hk'⟩
    · rw [vname_A hk, vname_A hk', FA_AA]
      exact iff_false_intro (S.hQ.AA hk hk')
    · rw [vname_A hk, vname_U hk', FA_AU, Ne, hinj3]
      by_cases e : k = k'
      · subst e
        simp only [not_true_eq_false, false_or]
        exact (hst k).adj_vx y y' hk hk'
      · simp only [e, not_false_eq_true, true_or, iff_true]
        exact S.hQ.F4 hc hk hk' e
    · rw [vname_A hk, vname_P hk', FA_AP, hinj3]
      by_cases e : k' = k
      · subst e
        simp only [true_and]
        exact (hst k').adj_vz y y' hk hk'
      · simp only [e, false_and, iff_false]
        exact fun h => S.hQ.PA hk' hk (Ne.symm e) h.symm
    · rw [vname_U hk, vname_A hk', FA_UA, Ne, hinj3, SimpleGraph.adj_comm]
      by_cases e : k' = k
      · subst e
        simp only [not_true_eq_false, false_or]
        exact (hst k').adj_vx y' y hk' hk
      · simp only [e, not_false_eq_true, true_or, iff_true]
        exact S.hQ.F4 hc hk' hk e
    · rw [vname_U hk, vname_U hk', FA_UU]
      exact iff_false_intro (S.hQ.UU hk hk')
    · rw [vname_U hk, vname_P hk', FA_UP, hinj3]
      by_cases e : k' = k
      · subst e
        simp only [true_and]
        rw [(hst k').adj_xz y y' hk hk']
        omega
      · simp only [e, false_and, iff_false]
        exact fun h => S.hQ.PU hk' hk (Ne.symm e) h.symm
    · rw [vname_P hk, vname_A hk', FA_PA, hinj3, SimpleGraph.adj_comm]
      by_cases e : k = k'
      · subst e
        simp only [true_and]
        exact (hst k).adj_vz y' y hk' hk
      · simp only [e, false_and, iff_false]
        exact fun h => S.hQ.PA hk hk' (Ne.symm e) h.symm
    · rw [vname_P hk, vname_U hk', FA_PU, hinj3, SimpleGraph.adj_comm]
      by_cases e : k = k'
      · subst e
        simp only [true_and]
        rw [(hst k).adj_xz y' y hk' hk]
        omega
      · simp only [e, false_and, iff_false]
        exact fun h => S.hQ.PU hk hk' (Ne.symm e) h.symm
    · rw [vname_P hk, vname_P hk', FA_PP, fin3_next, fin3_next]
      by_cases e : k = k'
      · subst e
        have h1 : k ≠ k + 1 := (fin3_s1 k).symm
        simp only [h1, and_false, or_self, iff_false]
        exact S.hQ.PP hk hk'
      · rcases fin3_dich k k' e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · subst e1
          simp only [and_true, e2, and_false, or_false]
          exact S.adjP hk hk'
        · subst e1
          simp only [and_true, e2, and_false, false_or]
          rw [SimpleGraph.adj_comm]
          exact S.adjP hk' hk

end ZoomN3
