/-
`F_r(0120)`, `F_r(01201)` for all `r ≥ 1`, part 2: hexagon frame, weights, non-regularity,
assembly.
-/
import ZoomN3.FamiliesAll
import ZoomN3.CertsFamilies

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ZoomN3

/-- The hexagon `a_1 u_3 a_2 u_1 a_3 u_2`. -/
def Fhex (r : ℕ) : Fin 6 → FWV := ![.A 1 0, .U 3 (r + 1), .A 2 0, .U 1 1, .A 3 0, .U 2 1]

/-- The 6-cycle `d a_2 u_1 c_2 a_1 u_2` used for Proposition 11.1. -/
def Fhex' : Fin 6 → FWV := ![.P 2 1 0, .A 2 0, .U 1 1, .P 1 3 0, .A 1 0, .U 2 1]

theorem Fhex_val (t : Bool) (r : ℕ) (i : Fin 6) : FVal t r (Fhex r i) := by
  fin_cases i <;> simp [Fhex, FVal]

theorem Fhex'_val (t : Bool) (r : ℕ) (i : Fin 6) : FVal t r (Fhex' i) := by
  fin_cases i <;> simp [Fhex', FVal]

theorem F_hex2 (t : Bool) (r : ℕ) (x : FWV) (hx : FVal t r x) :
    ∑ i : Fin 6, (if FA x (Fhex r i) then 1 else 0) = 2 := by
  rw [Fin.sum_univ_six]
  rcases FVal_cases hx with rfl | rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨i, hi, hi', rfl⟩ | rfl | rfl |
    ⟨i, hi, rfl⟩ | rfl | ⟨ht, rfl⟩ <;>
  simp [Fhex, FA, fwAdj] <;> (try split_ifs) <;> omega

theorem F_hex'2 (t : Bool) (r : ℕ) (x : FWV) (hx : FVal t r x) :
    2 ≤ ∑ i : Fin 6, (if FA x (Fhex' i) then 1 else 0) := by
  rw [Fin.sum_univ_six]
  rcases FVal_cases hx with rfl | rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨i, hi, hi', rfl⟩ | rfl | rfl |
    ⟨i, hi, rfl⟩ | rfl | ⟨ht, rfl⟩ <;>
  simp [Fhex', FA, fwAdj] <;> (try split_ifs) <;> omega

theorem F_hex'3 : ∑ i : Fin 6, (if FA (.P 1 0 0) (Fhex' i) then 1 else 0) = 3 := by
  rw [Fin.sum_univ_six]
  simp [Fhex', FA, fwAdj]

/-! ### Weights (Step 4 (3) of the proof of Theorem A, paper §8) -/

/-- The integer weights of Step 4 (3): total `9r + 6` resp. `18(r + 1)`. -/
def Fmu (t : Bool) (r : ℕ) : FWV → ℕ
  | .A k _ => if k = 3 then (if t then 2 else 1) else
      (if t then 2 * (r + 1) else (if k = 1 then r + 1 else r))
  | .U k _ => if k = 3 then (if t then 2 else 1) else
      (if t then 2 * (r + 1) else (if k = 1 then r + 1 else r))
  | .P k g _ => if k = 3 then (if t then 2 else 1) else
      (if t then (if g = 0 ∨ g = 4 then 1 else 2 * r + 1) else (if g = 0 then 1 else r))

theorem lsum_const (n c : ℕ) : ((List.range n).map fun _ => c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ]; ring

theorem lsum_lt (n a c : ℕ) (h : a ≤ n) :
    ((List.range n).map fun i => if i < a then c else 0).sum = a * c := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    by_cases h' : a ≤ n
    · rw [ih h', if_neg (by omega)]; rfl
    · have : a = n + 1 := by omega
      subst this
      have e : ((List.range n).map fun i => if i < n + 1 then c else 0) =
          (List.range n).map fun _ => c :=
        List.map_congr_left fun i hi => by rw [if_pos (by have := List.mem_range.mp hi; omega)]
      rw [e, lsum_const, if_pos (by omega)]; ring

theorem lsum_ge (n a c : ℕ) (h : a ≤ n) :
    ((List.range n).map fun i => if a ≤ i then c else 0).sum = (n - a) * c := by
  have h1 := lsum_lt n a c h
  have h2 := lsum_const n c
  have e : ∀ i, (if a ≤ i then c else 0) + (if i < a then c else 0) = c := fun i => by
    split_ifs <;> omega
  have h3 : ((List.range n).map fun i => if a ≤ i then c else 0).sum +
      ((List.range n).map fun i => if i < a then c else 0).sum = n * c := by
    rw [← h2, ← List.sum_map_add]
    simp only [e]
  have : (n - a) * c + a * c = n * c := by rw [← add_mul]; congr 1; omega
  omega

theorem lsum_ge1 (n a c : ℕ) (h1 : 1 ≤ a) (h : a ≤ n + 1) :
    ((List.range n).map fun i => if a ≤ i + 1 then c else 0).sum = (n + 1 - a) * c := by
  have e : ((List.range n).map fun i => if a ≤ i + 1 then c else 0) =
      (List.range n).map fun i => if a - 1 ≤ i then c else 0 :=
    List.map_congr_left fun i _ => by split_ifs <;> first | rfl | omega
  rw [e, lsum_ge n (a - 1) c (by omega)]
  congr 1; omega

theorem F_total (t : Bool) (r : ℕ) :
    ((FL t r).map (Fmu t r)).sum = if t then 18 * (r + 1) else 9 * r + 6 := by
  cases t <;> simp [FL, Fmu, Function.comp_def] <;> ring

theorem F_adm (t : Bool) (r : ℕ) (x : FWV) (hx : FVal t r x) :
    (if t then 18 * (r + 1) else 9 * r + 6) ≤
      3 * ((FL t r).map fun y => if FA x y then Fmu t r y else 0).sum := by
  cases t <;>
  rcases FVal_cases hx with rfl | rfl | ⟨i, hi, rfl⟩ | rfl | rfl | ⟨i, hi, hi', rfl⟩ | rfl | rfl |
    ⟨i, hi, rfl⟩ | rfl | ⟨ht, rfl⟩ <;>
  simp [FL, Fmu, FA, fwAdj, lsum_const, Function.comp_def] <;>
  (repeat (first | rw [lsum_lt _ _ _ (by omega)] | rw [lsum_ge _ _ _ (by omega)] |
    rw [lsum_ge1 _ _ _ (by omega) (by omega)])) <;>
  (try split_ifs) <;> first | omega | exact absurd ht (by decide)

/-! ### No regular weighting: the general principle -/

/-- A positive weighting with all weighted degrees equal to `1/3` (an `n/3`-regular blow-up). -/
def HasRegularPoint {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ w : V → ℚ, (∀ v, 0 < w v) ∧ ∑ v, w v = 1 ∧ ∀ v, wdeg G w v = 1 / 3

/-- If an integer vector `c` with `Σ c = 3m` has `A c ≥ m` everywhere and `> m` somewhere, there
is no positive weighting with all degrees `1/3` (identity (C) of paper §2, read upwards). -/
theorem no_regular_of_above {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → ℕ) (m : ℕ)
    (hc : ∑ v, c v = 3 * m) (h2 : ∀ y, m ≤ wdeg G c y) (v0 : V) (h3 : m < wdeg G c v0) :
    ¬ HasRegularPoint G := by
  rintro ⟨w, hpos, hsum, hreg⟩
  have h := wdeg_comm G (fun x => (c x : ℚ)) w
  simp only [hreg] at h
  rw [← Finset.sum_mul, ← Nat.cast_sum, hc] at h
  have e : ∀ y, wdeg G (fun x => (c x : ℚ)) y = ((wdeg G c y : ℕ) : ℚ) := fun y =>
    (wdeg_natCast G c y).symm
  simp only [e] at h
  have hlt : ∑ y, w y * (m : ℚ) < ∑ y, w y * ((wdeg G c y : ℕ) : ℚ) := by
    refine Finset.sum_lt_sum (fun y _ => ?_) ⟨v0, Finset.mem_univ _, ?_⟩
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2 y) (hpos y).le
    · exact mul_lt_mul_of_pos_left (by exact_mod_cast h3) (hpos v0)
  rw [← Finset.sum_mul, hsum] at hlt
  push_cast at h
  linarith

theorem sum_cnt' {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] (h : ι → V) :
    ∑ v, cnt h v = Fintype.card ι := by
  unfold cnt
  rw [Finset.sum_comm]
  simp

open Classical in
theorem wdeg_cnt' {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] (H : SimpleGraph V)
    (h : ι → V) (y : V) :
    wdeg H (cnt h) y = (Finset.univ.filter fun i => H.Adj y (h i)).card := by
  convert wdeg_cnt H h y

/-! ### Assembly -/

section Assembly
variable (t : Bool) (r : ℕ)

theorem FG_F_isMTF : IsMTF (FG (FL t r)) :=
  ⟨FG_triFree _ fun x y z hx hy hz =>
      F_triFree t r x y z ((mem_FL t r x).mp hx) ((mem_FL t r y).mp hy) ((mem_FL t r z).mp hz),
    FG_common (FL_nodup t r) fun x y hx hy hne hna => by
      obtain ⟨z, hz, h⟩ := F_common t r x y ((mem_FL t r x).mp hx) ((mem_FL t r y).mp hy) hne hna
      exact ⟨z, (mem_FL t r z).mpr hz, h⟩⟩

theorem FG_F_twinFree : TwinFree (FG (FL t r)) :=
  FG_twinFree (FL_nodup t r) fun x y hx hy h =>
    F_twin t r x y ((mem_FL t r x).mp hx) ((mem_FL t r y).mp hy)
      fun z hz => h z ((mem_FL t r z).mpr hz)

theorem FG_F_colorable4 : (FG (FL t r)).Colorable 4 :=
  FG_colorable _ Fcol fun x y hx hy h =>
    F_col t r x y ((mem_FL t r x).mp hx) ((mem_FL t r y).mp hy) h

theorem FG_F_not3_of_one (hr : 1 ≤ r) (h1 : ¬ (FG (FL t 1)).Colorable 3) :
    ¬ (FG (FL t r)).Colorable 3 := fun h =>
  h1 (FG_colorable_of_map (FL t r) (FL t 1) (Fphi r)
    (fun x hx => (mem_FL t r _).mpr (Fphi_val t r x ((mem_FL t 1 x).mp hx)))
    (fun x y hx hy => Fphi_adj t r hr x y ((mem_FL t 1 x).mp hx) ((mem_FL t 1 y).mp hy)) h)

theorem FG_congr {l l' : List FWV} (h : l = l') {k : ℕ} (hc : (FG l).Colorable k) :
    (FG l').Colorable k := h ▸ hc

theorem FG_F_one_not3 : ¬ (FG (FL t 1)).Colorable 3 := by
  intro h
  cases t
  · exact not_colorable3_of C.F0120_1_not3 (FG_congr (fwVerts_FL false 1).symm h)
  · exact not_colorable3_of C.F01201_1_not3 (FG_congr (fwVerts_FL true 1).symm h)

theorem FG_F_chi (hr : 1 ≤ r) : (FG (FL t r)).chromaticNumber = 4 := by
  have := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := FG (FL t r))
    (n := 3)).mpr ⟨FG_F_colorable4 t r, FG_F_not3_of_one t r hr (FG_F_one_not3 t)⟩
  exact this.trans (by norm_num)

theorem Fmu_pos (hr : 1 ≤ r) (x : FWV) : 0 < Fmu t r x := by
  rcases x with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, g, i⟩ <;> simp only [Fmu] <;> split_ifs <;> omega

theorem FG_F_adm : IntAdmissible (FG (FL t r)) (fun i => Fmu t r (nmOf (FL t r) i)) := by
  intro v
  rw [FG_sum (FL t r) (Fmu t r), FG_wdeg (FL t r) (Fmu t r) v, F_total]
  exact F_adm t r _ ((mem_FL t r _).mp (nm_mem _ v))

theorem FL_length : (FL t r).length = if t then 3 * r + 11 else 3 * r + 10 := by
  cases t <;> simp [FL] <;> omega

/-- The hexagon as vertices. -/
def FhexIx : Fin 6 → Fin (FL t r).length :=
  fun i => ixOf (FL t r) (Fhex r i) ((mem_FL t r _).mpr (Fhex_val t r i))

theorem FG_F_frame : IsFrame (FG (FL t r)) 2 (cnt (FhexIx t r)) := by
  refine ⟨by rw [sum_cnt']; rfl, fun y => ?_⟩
  rw [wdeg_cnt']
  exact (FG_card6 (FL t r) (Fhex r) _ y).trans (F_hex2 t r _ ((mem_FL t r _).mp (nm_mem _ y)))

theorem FG_F_boundary4 (hr : 1 ≤ r) : IsBoundary4 (FG (FL t r)) := by
  have hne : Nonempty (Fin (FL t r).length) := ⟨⟨0, by rw [FL_length]; split_ifs <;> omega⟩⟩
  exact ⟨FG_F_isMTF t r, FG_F_twinFree t r, FG_F_chi t r hr,
    ⟨_, posPoint_of_int _ _ (fun v => Fmu_pos t r hr _) (FG_F_adm t r)⟩,
    fun w hw => exists_wdeg_eq_third _ (by norm_num : 0 < 2) (FG_F_frame t r).isNearFrame hw⟩

/-- **Proposition 11.1**: no positive weighting with all degrees `1/3`, for every `r`. -/
theorem FG_F_no_regular : ¬ HasRegularPoint (FG (FL t r)) := by
  let h' : Fin 6 → Fin (FL t r).length :=
    fun i => ixOf (FL t r) (Fhex' i) ((mem_FL t r _).mpr (Fhex'_val t r i))
  have hc1 : FWV.P 1 0 0 ∈ FL t r := (mem_FL t r _).mpr (by simp [FVal])
  refine no_regular_of_above _ (cnt h') 2 (by rw [sum_cnt']; rfl) (fun y => ?_)
    (ixOf _ _ hc1) ?_
  · rw [wdeg_cnt', FG_card6 (FL t r) Fhex' _ y]
    exact F_hex'2 t r _ ((mem_FL t r _).mp (nm_mem _ y))
  · rw [wdeg_cnt', FG_card6 (FL t r) Fhex' _ _, nm_ix, F_hex'3]
    norm_num

end Assembly

/-! ### The statements for `F_r(0120)` and `F_r(01201)` -/

theorem F0120_eq (r : ℕ) : F0120 r = FG (fwVerts (0, 0, r) (FWord false r)) := rfl
theorem F01201_eq (r : ℕ) : F01201 r = FG (fwVerts (0, 0, r) (FWord true r)) := rfl

theorem F0120_card (r : ℕ) : (fwVerts (0, 0, r) (F0120w r)).length = 3 * r + 10 := by
  have := FL_length false r
  rw [← fwVerts_FL] at this
  exact this

theorem F01201_card (r : ℕ) : (fwVerts (0, 0, r) (F01201w r)).length = 3 * r + 11 := by
  have := FL_length true r
  rw [← fwVerts_FL] at this
  exact this

/-- `F_r(0120)` is a boundary graph with `χ = 4`, for every `r ≥ 1`. -/
theorem F0120_boundary4 (r : ℕ) (hr : 1 ≤ r) : IsBoundary4 (F0120 r) := by
  have := FG_F_boundary4 false r hr
  rw [← fwVerts_FL] at this
  exact this

/-- `F_r(01201)` is a boundary graph with `χ = 4`, for every `r ≥ 1`. -/
theorem F01201_boundary4 (r : ℕ) (hr : 1 ≤ r) : IsBoundary4 (F01201 r) := by
  have := FG_F_boundary4 true r hr
  rw [← fwVerts_FL] at this
  exact this

theorem F0120_no_regular (r : ℕ) : ¬ HasRegularPoint (F0120 r) := by
  have := FG_F_no_regular false r
  rw [← fwVerts_FL] at this
  exact this

theorem F01201_no_regular (r : ℕ) : ¬ HasRegularPoint (F01201 r) := by
  have := FG_F_no_regular true r
  rw [← fwVerts_FL] at this
  exact this

end ZoomN3
