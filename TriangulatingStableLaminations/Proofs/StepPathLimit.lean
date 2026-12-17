/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import BGW.Laminations.CadlagAux
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Proofs: left limits of step paths

The left limit of the step path of an increment list at a positive time.
-/

public section

open Set Filter Topology MeasureTheory TopologicalSpace
open BGW BGW.Skorokhod BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

noncomputable section

/-- At a positive time, the left limit of the step path is the partial sum of the increments before the ceiling index. -/
theorem leftLim_stepPath_at_positive_time (x : List ℤ) (B : ℝ) (hx : 0 < x.length)
    {u : unitInterval} (hu : 0 < u) :
    Function.leftLim (stepPath x B) u =
      ((x.take (⌈(x.length : ℝ) * (u : ℝ)⌉ - 1).toNat).sum : ℝ) / B := by
  let a : unitInterval → ℝ := fun v => x.length * (v : ℝ)
  have ha : Continuous a := continuous_const.mul continuous_subtype_val
  have hmono : StrictMono a := fun _ _ h => mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr hx)
  have hlim : Tendsto a (𝓝[<] u) (𝓝[<] (a u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with v hv using hmono hv⟩
  let _ := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  apply leftLim_eq_of_tendsto
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one (a u)).comp hlim
  change Tendsto (fun v : unitInterval => ((x.take ⌊a v⌋₊).sum : ℝ) / B)
    (𝓝[<] u) (𝓝 (((x.take (⌈a u⌉ - 1).toNat).sum : ℝ) / B))
  simpa only [Function.comp_def, Int.floor_toNat] using
    (tendsto_pure_nhds (fun j : ℤ => ((x.take j.toNat).sum : ℝ) / B) _).comp hfloor

end

end TriangulatingStableLaminations.Proofs
