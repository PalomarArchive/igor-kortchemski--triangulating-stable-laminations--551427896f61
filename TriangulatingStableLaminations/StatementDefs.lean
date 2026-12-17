/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.Defs
public import BGW.StableTrees.ExactContourBasic

/-!
# Objects used by a single statement

Constants of the enumeration theorem, prescribed degrees, the mean of the root, the lamination of
Remark 3.3, rescaled trees and height functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.MetricMeasure BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations

/-- The number `gcd(A - 1)`: the largest common divisor of the integers `k - 1`, `k ∈ A`. -/
noncomputable def gcdPred (A : Set ℕ) : ℕ := sSup {d | ∀ k ∈ A, d ∣ k - 1}

open Classical in
/-- The sum `∑_{k ≥ 0, k+1 ∈ A} f(k)`. -/
noncomputable def sumPred (A : Set ℕ) (f : ℕ → ℝ) : ℝ := ∑' k : ℕ, if k + 1 ∈ A then f k else 0

/-- The constant `K_A = gcd(A-1) √(∑ (k+1) b^k / (2π ∑ (k+1)(k²-1) b^k)) ∑ (k+1) b^(k+1)`, the sums
being over `k ≥ 0` with `k + 1 ∈ A`. -/
noncomputable def enumConst (A : Set ℕ) (b : ℝ) : ℝ :=
  gcdPred A *
    √(sumPred A (fun k => ((k : ℝ) + 1) * b ^ k) /
      (2 * Real.pi * sumPred A fun k => ((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1) * b ^ k)) *
    sumPred A fun k => ((k : ℝ) + 1) * b ^ (k + 1)

/-- The noncrossing trees with `n` vertices whose shape has, for every `i`, `d i` vertices with `i`
children. -/
def prescribedDegrees (d : ℕ →₀ ℕ) (n : ℕ) : Set (NoncrossingTree n) :=
  {θ | ∀ i, (treeShape θ).degrees.count i = d i}

/-- The mean of the offspring law of the root. -/
noncomputable def rootMean (μ₀ : PMF ℕ) : ℝ := ∑' k : ℕ, (k : ℝ) * (μ₀ k).toReal

/-- The time `k/4`. -/
noncomputable def quarter (k : Fin 5) : unitInterval :=
  ⟨(k : ℝ) / 4, by positivity, by
    have h : ((k : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    linarith⟩

/-- The lamination of Remark 3.3: the square `1, e^{-iπ/2}, -1, e^{iπ/2}` and its diagonal `[-1,1]`. -/
def squareLamination : Set ClosedDisk :=
  chord (quarter 0) (quarter 1) ∪ chord (quarter 1) (quarter 2) ∪ chord (quarter 2) (quarter 3) ∪
    chord (quarter 3) (quarter 4) ∪ chord (quarter 2) (quarter 0)

/-- `L` is coded by a continuous function in the sense of Curien and Le Gall, or by a càdlàg path
satisfying (H0) to (H4). -/
def IsCoded (L : Set ClosedDisk) : Prop :=
  (∃ f : C(unitInterval, ℝ), (∀ t, 0 ≤ f t) ∧ f 0 = 0 ∧ f 1 = 0 ∧
      L = chordUnion (curienLeGallRelation f)) ∨
    ∃ Z : D 1 ℝ, IsCodingPath Z ∧ L = chordUnion (cadlagChordRelation Z)

/-- The finite plane tree `t` with its root, its graph distances multiplied by `c` and the uniform
probability measure on its vertices, up to isometry. For `c ≤ 0`, distances are not rescaled. -/
noncomputable def rescaledTree (c : ℝ) (t : PlaneTree) : RootedMeasuredGHSpace :=
  let T := toRootedMeasuredGHSpace (ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace t)
  if h : 0 < c then RootedMeasuredGHSpace.scale c h T else T

/-- The height process of a plane tree with `n` vertices, read at time `n s` for `s ∈ [0,1]`: the
linear interpolation of the heights of the vertices in lexicographical order, with value `0` at time
`n`. -/
noncomputable def heightFunction (t : PlaneTree) : C(unitInterval, ℝ) where
  toFun s := ∑ i ∈ Finset.range t.size, (t.heightSeq i : ℝ) * max 0 (1 - |(t.size : ℝ) * s - i|)
  continuous_toFun := by fun_prop

end TriangulatingStableLaminations
