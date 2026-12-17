/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump

/-!
# The path of partial sums of a uniformly permuted vector
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TriangulatingStableLaminations.Proofs

/-- The law of the path `t ↦ a_{π(0)} + ⋯ + a_{π(⌊mt⌋-1)}`, for a uniform permutation `π` of
`{0, …, m-1}`. -/
noncomputable def permutedPathLaw {m : ℕ} (a : Fin m → ℝ) : Measure (BGW.Skorokhod.D 1 ℝ) :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹ •
    ∑ π : Equiv.Perm (Fin m),
      Measure.dirac (BGW.Probability.OneLargeJump.finStepPath m 1 (a ∘ π))

end TriangulatingStableLaminations.Proofs
