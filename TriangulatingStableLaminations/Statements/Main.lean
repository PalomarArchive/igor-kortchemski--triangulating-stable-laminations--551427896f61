/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import TriangulatingStableLaminations.Proofs.Attraction
public import TriangulatingStableLaminations.Proofs.Enumeration
public import TriangulatingStableLaminations.Proofs.LongestChord
public import TriangulatingStableLaminations.Proofs.LongestChordDensity
public import TriangulatingStableLaminations.Proofs.MainTheorem

/-!
# Main results: limits, dimensions, longest chord, enumeration

The integers `n` are restricted to those for which the conditioned or weighted object exists.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations

/-! ## Domains of attraction -/

/-- A critical offspring law with finite variance, other than `μ(1) = 1`, is attracted with
index `2`. -/
theorem isAttracted_of_finiteVariance {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) : IsAttracted μ 2 := by
  exact Proofs.isAttracted_of_finiteVariance hc hne hvar

/-- A critical offspring law with `μ([n, ∞)) = g(n) n^{-α}` for `n ≥ 1`, `g` slowly varying, is
attracted with index `α`. -/
theorem isAttracted_of_tail {μ : PMF ℕ} {α : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hα : 1 < α ∧ α ≤ 2) {g : ℝ → ℝ} (hmeas : Measurable g) (hpos : ∀ x, 0 < x → 0 < g x)
    (hslow : ∀ c : ℝ, 0 < c → Tendsto (fun x => g (c * x) / g x) atTop (𝓝 1))
    (htail : ∀ n : ℕ, 1 ≤ n → μ.toMeasure.real (Ici n) = g n * (n : ℝ) ^ (-α)) :
    IsAttracted μ α := by
  exact Proofs.isAttracted_of_tail hc hne hα hmeas hpos hslow htail

/-! ## Simply generated noncrossing trees -/

/-- Theorem 1.1: the random compact set `L^U_α`, which is the uniform `α`-stable triangulation for
`α < 2` and the Brownian triangulation for `α = 2`, has Hausdorff dimension `1 + 1/α` almost surely,
and simply generated noncrossing trees converge in law to it. -/
theorem theorem1_1 {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    (∀ᵐ L : NonemptyCompacts ClosedDisk ∂(uniformTriangulationLaw α),
      dimH (L : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α)) ∧
    ∀ (w : ℕ → ℝ≥0) (b : ℝ), 0 < b → CriticalEquation w b →
      ∀ μ : PMF ℕ, IsNodeOffspring w b μ → IsAttracted μ α →
        ConvergesInLaw (fun n => (simplyGeneratedLaw w n).map noncrossingTreeCompacts)
          (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0) (uniformTriangulationLaw α) := by
  exact Proofs.theorem1_1 hα

/-- Under the assumptions of Theorem 1.1, `Z_n^w > 0` for infinitely many `n`. -/
theorem theorem1_1_sizes {α : ℝ} (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b) {μ : PMF ℕ}
    (hμ : IsNodeOffspring w b μ) (hatt : IsAttracted μ α) :
    ∃ᶠ n in atTop, partitionSum w n ≠ 0 := by
  exact Proofs.theorem1_1_sizes w hb hμ hatt

/-- Hausdorff dimensions of the limits of Theorem 1.1 and of the set of endpoints of their chords:
Theorem 3.4 with uniform labels for `α < 2`, and (3.6) for the Brownian triangulation, `α = 2`. -/
theorem dimH_uniformTriangulation {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    ∀ᵐ L ∂(uniformTriangulationLaw α),
      dimH (endpointSet L) = ENNReal.ofReal (1 / α) ∧
        dimH (L : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α) := by
  exact Proofs.dimH_uniformTriangulation hα

/-! ## Longest chord -/

/-- The longest chord of the compact set drawn by a noncrossing tree is its longest edge. -/
theorem longestChord_noncrossingTreeCompacts {n : ℕ} (hn : 2 ≤ n) (θ : NoncrossingTree n) :
    longestChord (noncrossingTreeCompacts θ) = treeLongestChord θ := by
  exact Proofs.longestChord_noncrossingTreeCompacts hn θ

/-- Corollary 1.2: under the assumptions of Theorem 1.1, the length of the longest chord converges
in law. -/
theorem corollary1_2 {α : ℝ} (hα : 1 < α ∧ α ≤ 2) (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b)
    (hcrit : CriticalEquation w b) {μ : PMF ℕ} (hμ : IsNodeOffspring w b μ)
    (hatt : IsAttracted μ α) :
    ConvergesInLaw (fun n => (simplyGeneratedLaw w n).map treeLongestChord)
      (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0)
      ((uniformTriangulationLaw α).map longestChord) := by
  exact Proofs.corollary1_2_of w (Proofs.ae_isGeodesicLamination_uniformTriangulationLaw hα)
    ((Proofs.theorem1_1 hα).2 w b hb hcrit μ hμ hatt)

/-- The length of the longest chord of the Brownian triangulation has density
`(1/π) (3x-1) / (x²(1-x)²√(1-2x))` on `[1/3, 1/2]`. -/
theorem longestChord_brownianTriangulation :
    (uniformTriangulationLaw 2).map longestChord = longestChordLaw := by
  exact Proofs.longestChord_brownianTriangulation

/-- Corollary 1.3: if `A ≠ {1,2}`, uniform noncrossing trees with degrees in `A` converge in law to
the Brownian triangulation. The paper does not exclude `A = {1,2}`, for which the trees are
noncrossing paths and the result fails. If `A = {1}` or `1 ∉ A`, no size larger than `2` is
admissible and the statement is empty. -/
theorem corollary1_3 {A : Set ℕ} (h0 : 0 ∉ A) (h12 : A ≠ {1, 2}) :
    ConvergesInLaw (fun n => (uniformOn (degreeConstrained A n)).map noncrossingTreeCompacts)
      (along fun n => (degreeConstrained A n).Nonempty) (uniformTriangulationLaw 2) := by
  exact Proofs.corollary1_3 h0 h12

/-- The consequence of Corollaries 1.2 and 1.3: the length of the longest chord converges to a law
that does not depend on `A`. -/
theorem corollary1_3_longestChord {A : Set ℕ} (h0 : 0 ∉ A) (h12 : A ≠ {1, 2}) :
    ConvergesInLaw (fun n => (uniformOn (degreeConstrained A n)).map treeLongestChord)
      (along fun n => (degreeConstrained A n).Nonempty) longestChordLaw := by
  exact Proofs.corollary1_3_longestChord_of h0 h12 Proofs.longestChord_brownianTriangulation

/-! ## Enumeration of degree-constrained noncrossing trees -/

open Classical in
/-- The equation defining `b` in Theorem 1.4 has exactly one positive solution, and it is less than
`1`. -/
theorem theorem1_4_root {A : Set ℕ} (h0 : 0 ∉ A) (h1 : 1 ∈ A) (hA1 : A ≠ {1}) (hA : A ≠ {1, 2}) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ x : ℝ, 0 < x →
      (HasSum (fun k : ℕ => if k + 1 ∈ A then ((k : ℝ) + 1) * ((k : ℝ) - 1) * x ^ k else 0) 0 ↔
        x = b) := by
  exact Proofs.theorem1_4_root h0 h1 hA1 hA

open Classical in
/-- Theorem 1.4. For a set `A` of positive integers, assume the sizes `n` admitting a noncrossing
tree with degrees in `A` are unbounded. Along these sizes, the number of such trees is asymptotic to
`K_A (∑_{k+1 ∈ A} (k+1) b^(k-1))^(n-1) n^(-3/2)`, where
`b` is the solution of `∑_{k+1 ∈ A} (k+1)(k-1) b^k = 0` and `K_A` is `enumConst A b`. The existence
of `b` excludes `A = {1}` and `A = {1,2}`. -/
theorem theorem1_4 {A : Set ℕ} (h0 : 0 ∉ A) {b : ℝ} (hb : 0 < b)
    (hroot : HasSum
      (fun k : ℕ => if k + 1 ∈ A then ((k : ℝ) + 1) * ((k : ℝ) - 1) * b ^ k else 0) 0)
    (hsizes : (along fun n => (degreeConstrained A n).Nonempty).NeBot) :
    Tendsto (fun n : ℕ => ((degreeConstrained A n).ncard : ℝ) /
        (enumConst A b * (sumPred A (fun k => ((k : ℝ) + 1) * b ^ ((k : ℤ) - 1))) ^ (n - 1) *
          (n : ℝ) ^ (-(3 / 2) : ℝ)))
      (along fun n => (degreeConstrained A n).Nonempty) (𝓝 1) := by
  exact Proofs.theorem1_4 h0 hb hroot hsizes

end TriangulatingStableLaminations
