/-
Small extras: the 9-vertex tower `T(P_3)` of Corollary D as an instance of the general theorem,
the two edges among the new vertices of `X16`, and the graph6 strings as strings.
-/
import ZoomN3.ThreeColourable
import ZoomN3.CertsSporadic
import ZoomN3.CertsFamilies
import ZoomN3.CertsX16

set_option linter.deprecated false

namespace ZoomN3

open Finset Sum

/-! ### `T(P_3)`, `p = (0, 1, 2)` along the path: 9 vertices, χ = 3, δ = n/3 -/

/-- the path `0 – 1 – 2` -/
def pathP3 : SimpleGraph (Fin 3) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance : DecidableRel pathP3.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

theorem P3_datum : IsTowerDatum pathP3 id where
  triFree := by unfold TriFree; decide
  proper := by decide
  onto := Function.surjective_id
  t3 := by decide
  t4 := fun _ _ h _ => h

theorem P3_admissible : Admissible pathP3 id (fun _ : Fin 3 => (1 / 9 : ℚ)) := by
  have hadj : ∀ a b : Fin 3, pathP3.Adj a b ↔ (a.val + 1 = b.val ∨ b.val + 1 = a.val) :=
    fun _ _ => Iff.rfl
  refine ⟨fun _ => by norm_num, ?_, ?_⟩
  · intro k hk
    interval_cases k <;> simp [muCls, Fin.sum_univ_three] <;> norm_num
  · intro m
    fin_cases m <;> simp [muCls, wdeg, Fin.sum_univ_three, hadj] <;> norm_num

/-- `T(P_3)` is a strict tower; hence (by `strict_tower_converse`) it is twin-free, MTF, has
χ = 3 and min weighted degree exactly 1/3. -/
theorem P3_strictTower : IsStrictTower (tower pathP3 id) :=
  ⟨Fin 3, inferInstance, pathP3, id, P3_datum, ⟨_, P3_admissible⟩, ⟨SimpleGraph.Iso.refl⟩⟩

theorem P3_tower_facts :
    TwinFree (tower pathP3 id) ∧ IsMTF (tower pathP3 id) ∧
      (tower pathP3 id).chromaticNumber = 3 ∧
      PosPoint (tower pathP3 id) (towerWeight id (fun _ : Fin 3 => (1 / 9 : ℚ))) :=
  let h := strict_tower_converse P3_datum P3_admissible
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### X16: the only edges among the four new vertices are `T_1 T_3` and `T_2 T_4` -/

theorem X16_new_edges :
    allB 16 (fun i => allB i fun j => !(Nat.ble 12 j) ||
      (symB x16B i j == ((i == 14 && j == 12) || (i == 15 && j == 13)))) = true := by
  decide +kernel

/-! ### The graph6 strings of Table 1 of the paper, as strings -/

theorem g6_strings :
    "Ks`IB?sL_u@[".toList.map Char.toNat = C.L1_g6 ∧
    "MsaAR@g[@cA{BU@{?".toList.map Char.toNat = C.L2_g6 ∧
    "MsaC?`?]BID{Ei@{?".toList.map Char.toNat = C.L3_g6 ∧
    "NsaCA@c\\boFwEwAK?xG".toList.map Char.toNat = C.L4_g6 ∧
    "OsaCA`a]BsN_JoFG?n?Ei".toList.map Char.toNat = C.L5_g6 ∧
    "OsaCAHcWB_FGEWE{@^?K{".toList.map Char.toNat = C.L6_g6 ∧
    "OsaCB@G[BoBwLGDw@YONo".toList.map Char.toNat = C.X16_g6 ∧
    "LsaAR@oK_m?{B[".toList.map Char.toNat = C.F0120_1_g6 ∧
    "OsaCAH_[BoFGEwA{?^?Lw".toList.map Char.toNat = C.F0120_2_g6 ∧
    "MsaABHoN_aBWBi@J?".toList.map Char.toNat = C.F01201_1_g6 ∧
    "PsaCA@c[BwFwCGEw@yOGe?}?".toList.map Char.toNat = C.F01201_2_g6 ∧
    "N?Kuf?MwMWCPCTCXX_W".toList.map Char.toNat = G15codes := by
  decide

end ZoomN3
