/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import TriangulatingStableLaminations.Proofs.BrownianLimit
public import TriangulatingStableLaminations.Proofs.Coding
public import TriangulatingStableLaminations.Proofs.CriticalTilt
public import TriangulatingStableLaminations.Proofs.Dimension
public import TriangulatingStableLaminations.Proofs.ModifiedTree
public import TriangulatingStableLaminations.Proofs.PlaneTreeWeights
public import TriangulatingStableLaminations.Proofs.ShapeLaw
public import BGW.StableTrees.ExactContourBasic

/-!
# The claims of the remarks
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.MetricMeasure BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations

/-- Remark 3.2: for the labelling `ℓ = 0`, the special vertex of the face of a jump time `s` is its
leftmost vertex `s`, and it is joined to all the other vertices of the face. -/
theorem remark3_2 (Z : D 1 ℝ) :
    triangulatedChordRelation Z (fun _ => 0) = cadlagChordRelation Z ∪
      {p | ∃ s, 0 < pathJump Z s ∧ ∃ r ∈ faceBoundary Z s, p = (s, r) ∨ p = (r, s)} := by
  exact Proofs.remark3_2 Z

/-- Remark 3.3, first claim: the square with its diagonal is not coded by a function, with or
without the unit circle added. -/
theorem remark3_3_square :
    ¬ IsCoded squareLamination ∧ ¬ IsCoded (squareLamination ∪ range boundaryPoint) := by
  exact Proofs.remark3_3_square

/-- Remark 3.3, second claim: for `α ∈ (1,2)`, almost surely, `L(X^ex_α, ℓ)` is not coded by a
function, for any jumps labelling `ℓ`. -/
theorem remark3_3_triangulated {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)), ∀ ℓ : unitInterval → unitInterval,
      ¬ IsCoded (triangulatedCompacts Z ℓ : Set ClosedDisk) := by
  exact Proofs.remark3_3_triangulated hα

/-- Remark 3.5, convergence as `α ↑ 2` of the stable laminations to the Brownian triangulation. -/
theorem remark3_5_stable {a : ℕ → ℝ} (ha : ∀ k, 1 < a k ∧ a k < 2)
    (hlim : Tendsto a atTop (𝓝 2)) :
    ConvergesInLaw (fun k => (stableLaminationLaw (a k) : Measure (NonemptyCompacts ClosedDisk)))
      atTop (uniformTriangulationLaw 2) := by
  exact Proofs.remark3_5_stable ha hlim

/-- Remark 3.5, convergence as `α ↑ 2` of any triangulated stable laminations to the Brownian
triangulation: the jumps labelling may be random and depend on the excursion. -/
theorem remark3_5_triangulated {a : ℕ → ℝ} (ha : ∀ k, 1 < a k ∧ a k < 2)
    (hlim : Tendsto a atTop (𝓝 2)) {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (Z : ℕ → Ω → D 1 ℝ) (hZ : ∀ k, AEMeasurable (Z k) (P k))
    (hlaw : ∀ k, (P k).map (Z k) = (levyExcLaw (a k) : Measure (D 1 ℝ)))
    (ℓ : ℕ → Ω → unitInterval → unitInterval)
    (hmeas : ∀ k, AEMeasurable (fun ω => triangulatedCompacts (Z k ω) (ℓ k ω)) (P k)) :
    ConvergesInLaw (fun k => (P k).map fun ω => triangulatedCompacts (Z k ω) (ℓ k ω))
      atTop (uniformTriangulationLaw 2) := by
  exact Proofs.remark3_5_triangulated ha hlim P Z hZ hlaw ℓ hmeas

/-- Remark 3.5, limits of the dimensions: those of `A(L(X))` and `A(L(X,ℓ))`, and those of `L(X)`
and `L(X,ℓ)`, have the same limit as `α ↑ 2`, and `(dim L(X), dim L(X,ℓ)) → (1,2)` as `α ↓ 1`. -/
theorem remark3_5_dimensions :
    (∀ α : ℝ, 1 < α → α < 2 →
      ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)), ∀ ℓ : unitInterval → unitInterval,
        dimH (endpointSet (cadlagCompacts Z)) = ENNReal.ofReal (1 - 1 / α) ∧
        dimH (cadlagCompacts Z : Set ClosedDisk) = ENNReal.ofReal (2 - 1 / α) ∧
        dimH (endpointSet (triangulatedCompacts Z ℓ)) = ENNReal.ofReal (1 / α) ∧
        dimH (triangulatedCompacts Z ℓ : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α)) ∧
      Tendsto (fun α : ℝ => (1 - 1 / α, 1 / α)) (𝓝[<] 2) (𝓝 (1 / 2, 1 / 2)) ∧
      Tendsto (fun α : ℝ => (2 - 1 / α, 1 + 1 / α)) (𝓝[<] 2) (𝓝 (3 / 2, 3 / 2)) ∧
      Tendsto (fun α : ℝ => (2 - 1 / α, 1 + 1 / α)) (𝓝[>] 1) (𝓝 (1, 2)) := by
  exact Proofs.remark3_5_dimensions

/-- Remark 5.2: the equation on `b` says that the offspring law `μ` is critical. -/
theorem remark5_2_critical (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b) {μ : PMF ℕ}
    (hμ : IsNodeOffspring w b μ) : IsCritical μ ↔ CriticalEquation w b := by
  exact Proofs.remark5_2_critical w hb hμ

/-- Remark 5.2: the function `Ψ` is null at `0`, continuous and increasing on `[0,ρ)`, if `w(1) > 0`
and `w(k) > 0` for some `k ≥ 2`. -/
theorem remark5_2_Psi (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) (h2 : ∃ k, 2 ≤ k ∧ w k ≠ 0) :
    Psi w 0 = 0 ∧ ContinuousOn (Psi w) {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} ∧
      StrictMonoOn (Psi w) {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} := by
  exact Proofs.remark5_2_Psi w h1 h2

/-- Remark 5.2: for every `m` in the interior of the range of `Ψ`, exactly one `b ∈ (0,ρ)` gives an
offspring law `μ` with mean `m`. -/
theorem remark5_2_mean (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {m : ℝ} (hm : 0 < m)
    (hm' : ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w ∧ m < Psi w x) :
    ∃! b : ℝ, 0 < b ∧ ENNReal.ofReal b < weightRadius w ∧ ∃ μ : PMF ℕ, IsNodeOffspring w b μ ∧
      HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) m := by
  exact Proofs.remark5_2_mean w h1 hm hm'

/-- Remark 5.2: if `w(1) > 0`, `w(k) > 0` for some `k ≥ 3` and `ρ > 0`, the equation on `b` has a
positive solution if and only if `lim_{x ↑ ρ} Ψ(x) ≥ 1`, and the solution is unique. -/
theorem remark5_2_exists (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) (h3 : ∃ k, 3 ≤ k ∧ w k ≠ 0)
    (hρ : weightRadius w ≠ 0) :
    ((∃ b : ℝ, 0 < b ∧ CriticalEquation w b) ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w ∧ 1 - ε < Psi w x) ∧
      ∀ b b' : ℝ, 0 < b → 0 < b' → CriticalEquation w b → CriticalEquation w b' → b = b' := by
  exact Proofs.remark5_2_exists w h1 h3 hρ

/-- Remark 5.3: for uniform noncrossing trees, `b = 1/3`, and the offspring laws are `μ(k) = 4(k+1)
3^{-(k+2)}` and `μ_∅(k) = 2 · 3^{-k}`. -/
theorem remark5_3 :
    CriticalEquation (fun _ => 1) (1 / 3) ∧
      ∃ μ₀ μ : PMF ℕ, (∀ k, (μ k).toReal = 4 * ((k : ℝ) + 1) * (3 : ℝ)⁻¹ ^ (k + 2)) ∧ μ₀ 0 = 0 ∧
        (∀ k, 1 ≤ k → (μ₀ k).toReal = 2 * (3 : ℝ)⁻¹ ^ k) ∧
        ∀ n, 2 ≤ n →
          (uniformOn (univ : Set (NoncrossingTree n))).map treeShape = condModifiedLaw μ₀ μ n := by
  exact Proofs.remark5_3

/-- Remark 5.5: if `k ↦ w(k+1)` is a critical law `ν` in the domain of attraction of a stable law of
index `α ∈ (1,2)`, then noncrossing trees with weights `w` converge to the Brownian triangulation,
while plane trees with the same weights, that is, conditioned trees with offspring law `ν`, embedded
uniformly, converge to the uniform `α`-stable triangulation. -/
theorem remark5_5 (w : ℕ → ℝ≥0) {ν : PMF ℕ} (hν : ∀ k, ν k = w (k + 1)) {α : ℝ} (hα : α < 2)
    (hatt : IsAttracted ν α) :
    ConvergesInLaw (fun n => (simplyGeneratedLaw w n).map noncrossingTreeCompacts)
        (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0) (uniformTriangulationLaw 2) ∧
      ConvergesInLaw
        (fun n => ((condBgwLaw ν n).bind (uniformEmbedding n)).map noncrossingTreeCompacts)
        (along fun n => bgwLaw ν (sizeSet n) ≠ 0) (uniformTriangulationLaw α) := by
  exact Proofs.remark5_5 w hν hα hatt

/-- Remark 5.5, the trees. Under the same assumptions, the shape of noncrossing trees with weights
`w`, with distances divided by a constant times `√n`, converges to the Brownian CRT, while plane
trees with weights `w` converge to the `α`-stable tree, the tree coded by `H^ex_α`. The convergence
is for the rooted Gromov–Hausdorff–Prokhorov topology. -/
theorem remark5_5_trees (w : ℕ → ℝ≥0) {ν : PMF ℕ} (hν : ∀ k, ν k = w (k + 1)) {α : ℝ} (hα : α < 2)
    {B : ℕ → ℝ} (h : StableDomain ν α B) :
    (∃ c : ℝ, 0 < c ∧
      ConvergesInLaw
        (fun n => (simplyGeneratedLaw w n).map fun θ => rescaledTree (c / √n) (treeShape θ))
        (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0)
        (ContinuumTrees.VervaatBridge.treeLaw : Measure RootedMeasuredGHSpace)) ∧
      ConvergesInLaw (fun n => (condBgwLaw ν n).map (rescaledTree (B n / n)))
        (along fun n => bgwLaw ν (sizeSet n) ≠ 0)
        ((excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))).map
          fun p => ContinuumTrees.Coding.rootedMeasuredGHSpace p.2) := by
  exact Proofs.remark5_5_trees w hν hα h

/-- Remark 5.8: given the degree `k` of the root, `BGW_n^{μ_∅,μ}` and `BGW_n^μ` are the same law if
`k` is in the supports of both `μ_∅` and `μ`. -/
theorem remark5_8 (μ₀ μ : PMF ℕ) (n k : ℕ) (h0 : μ₀ k ≠ 0) (h1 : μ k ≠ 0) :
    (condModifiedLaw μ₀ μ n)[|{t | t.rootDegree = k}] =
      (condBgwLaw μ n)[|{t | t.rootDegree = k}] := by
  exact Proofs.remark5_8 μ₀ μ n k h0 h1

/-- Remark 5.9: joint convergence of the rescaled Łukasiewicz path, height process and contour
process of modified Bienaymé–Galton–Watson trees to `(X^ex, H^ex, H^ex)`. `excLaw α` is the joint
law of `(X^ex_α, H^ex_α)`. -/
theorem remark5_9 {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    ConvergesInLaw (fun n => (condModifiedLaw μ₀ μ n).map fun t =>
        (lukPath t (B n), (B n / n) • heightFunction t, (B n / n) • t.contourFunction))
      (along fun n => modifiedLaw μ₀ μ (sizeSet n) ≠ 0)
      ((excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))).map fun p => (p.1, p.2, p.2)) := by
  exact Proofs.remark5_9 h h0 hmean

/-- Remark 5.9: the height of the shape is of order `n / B_n`; rescaled, it converges in law to the
maximum of `H^ex_α`, which is almost surely positive and finite. -/
theorem remark5_9_height {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B)
    (h0 : μ₀ 0 = 0) (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    ConvergesInLaw (fun n => (condModifiedLaw μ₀ μ n).map fun t =>
        B n / n * (t.treeHeight : ℝ))
      (along fun n => modifiedLaw μ₀ μ (sizeSet n) ≠ 0)
      ((excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))).map fun p => ⨆ s, p.2 s) ∧
      ∀ᵐ p ∂(excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))), 0 < ⨆ s, p.2 s := by
  exact Proofs.remark5_9_height h h0 hmean

end TriangulatingStableLaminations
