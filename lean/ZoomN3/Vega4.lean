/-
Vega graphs for all `i ≥ 2`: assembly (MTF, twin-free, `χ = 4`).
-/
import ZoomN3.Vega3

set_option linter.deprecated false

namespace ZoomN3

section
variable (i : ℕ) (μ ν : Bool) (hi : 2 ≤ i)
include hi

theorem vega_isMTF : IsMTF (vega i μ ν) := by
  have h1 : 1 ≤ i := by omega
  refine ⟨LG_triFree _ (vegaKeep_nodup i μ ν) fun x y z hx hy hz a b c => ?_,
    LG_common _ (vegaKeep_nodup i μ ν) fun x y hx hy hne hna => ?_⟩
  · rw [mem_vegaKeep] at hx hy hz
    rw [BA_vega h1] at a b c
    exact V_triFree i hi x y z hx.1 hy.1 hz.1 a b c
  · rw [mem_vegaKeep] at hx hy
    rw [BA_vega h1] at hna
    obtain ⟨z, hz, h⟩ := V_common i μ ν hi x y hx hy hne hna
    exact ⟨z, (mem_vegaKeep i μ ν z).mpr hz, by rw [BA_vega h1, BA_vega h1]; exact h⟩

theorem vega_twinFree : TwinFree (vega i μ ν) := by
  have h1 : 1 ≤ i := by omega
  refine LG_twinFree _ (vegaKeep_nodup i μ ν) fun x y hx hy h => ?_
  rw [mem_vegaKeep] at hx hy
  refine V_twin i μ ν hi x y hx hy fun z hz => ?_
  have := h z ((mem_vegaKeep i μ ν z).mpr hz)
  rwa [BA_vega h1, BA_vega h1] at this

theorem vega_colorable4 : (vega i μ ν).Colorable 4 := by
  have h1 : 1 ≤ i := by omega
  refine LG_colorable _ (vegaKeep_nodup i μ ν) (Vcol i) fun x y hx hy h => ?_
  rw [mem_vegaKeep] at hx hy
  rw [BA_vega h1] at h
  exact V_col i hi x y hx.1 hy.1 h

theorem vega_not_colorable3 : ¬ (vega i μ ν).Colorable 3 := by
  have h1 : 1 ≤ i := by omega
  intro hc
  have h2 : (vega 2 μ ν).Colorable 3 := by
    refine LG_colorable_of_map (vega00B i) (vegaKeep_nodup i μ ν) (vegaKeep_nodup 2 μ ν)
      (Vphi i) (fun x hx => ?_) (fun x y hx hy h => ?_) hc
    · rw [mem_vegaKeep] at hx ⊢
      exact Vphi_val i μ ν hi x hx
    · rw [mem_vegaKeep] at hx hy
      rw [BA_vega (by norm_num)] at h
      rw [BA_vega h1]
      exact Vphi_adj i hi x y hx.1 hy.1 h
  revert h2
  cases μ <;> cases ν
  · exact not_colorable3_of C.vega2_00_not3
  · exact not_colorable3_of C.vega2_01_not3
  · exact not_colorable3_of C.vega2_10_not3
  · exact not_colorable3_of C.vega2_11_not3

theorem vega_chromaticNumber : (vega i μ ν).chromaticNumber = 4 := by
  have := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := vega i μ ν)
    (n := 3)).mpr ⟨vega_colorable4 i μ ν hi, vega_not_colorable3 i μ ν hi⟩
  exact this.trans (by norm_num)

end

end ZoomN3
