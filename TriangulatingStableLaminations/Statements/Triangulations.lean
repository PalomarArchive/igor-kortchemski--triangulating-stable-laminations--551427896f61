/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import TriangulatingStableLaminations.Proofs.Bijection
public import TriangulatingStableLaminations.Proofs.CadlagInvariance
public import TriangulatingStableLaminations.Proofs.CodingPath
public import TriangulatingStableLaminations.Proofs.ContinuousInvariance
public import TriangulatingStableLaminations.Proofs.Dimension
public import TriangulatingStableLaminations.Proofs.PrescribedDegrees
public import TriangulatingStableLaminations.Proofs.UniformEmbedding

/-!
# The bijection, triangulated laminations and deterministic invariance principles
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations

/-! ## Noncrossing trees and decorated plane trees -/

/-- Proposition 2.1: `θ ↦ (S(θ), C(θ))` is a bijection from the noncrossing trees with `n` vertices
to the decorated plane trees with `n` vertices. -/
theorem proposition2_1 (n : ℕ) :
    Function.Bijective (decoration : NoncrossingTree n → DecoratedPlaneTree n) := by
  exact Proofs.proposition2_1 n

/-- The shape in Proposition 2.1: `S(θ)` is the only plane tree carried onto `θ` by a labelling, and
`vertexPos θ` is that labelling. -/
theorem proposition2_1_shape {n : ℕ} (θ : NoncrossingTree n) (τ : PlaneTree) (ψ : Fin n → Fin n) :
    IsShapeLabelling θ τ ψ ↔ τ = treeShape θ ∧ ψ = vertexPos θ := by
  exact Proofs.proposition2_1_shape θ τ ψ

/-- The labels in Proposition 2.1: for `i ≥ 1`, `L_i(θ)` is the number of children of `u(i)` whose
position on the circle, read clockwise from `1`, comes before that of `u(i)`. -/
theorem proposition2_1_left {n : ℕ} (θ : NoncrossingTree n) (i : Fin n) (hi : (i : ℕ) ≠ 0) :
    numLeft θ i = {j : Fin n | ∃ (u : List ℕ) (k : ℕ),
      (treeShape θ).vertices[(i : ℕ)]? = some u ∧
        (treeShape θ).vertices[(j : ℕ)]? = some (u ++ [k]) ∧
        vertexPos θ j < vertexPos θ i}.ncard := by
  exact Proofs.proposition2_1_left θ i hi

/-! ## Triangulated laminations -/

/-- Proposition 3.1: for a path satisfying (H0) to (H4) and any jumps labelling `ℓ`, the chords of
`L(Z,ℓ)` form a triangulation, and `L(Z,ℓ)` is their union. -/
theorem proposition3_1 {Z : D 1 ℝ} (hZ : IsCodingPath Z) (ℓ : unitInterval → unitInterval) :
    IsTriangulation (triangulatedChordRelation Z ℓ) ∧
      (triangulatedCompacts Z ℓ : Set ClosedDisk) =
        chordUnion (triangulatedChordRelation Z ℓ) := by
  exact Proofs.proposition3_1 hZ ℓ

/-- The excursion `X^ex_α` almost surely satisfies the assumptions of Proposition 3.1. -/
theorem ae_isCodingPath {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)), IsCodingPath Z := by
  exact Proofs.ae_isCodingPath hα

/-- Theorem 3.4: almost surely, for every jumps labelling `ℓ`, the endpoint set of `L(X^ex_α, ℓ)` has
Hausdorff dimension `1/α` and `L(X^ex_α, ℓ)` has Hausdorff dimension `1 + 1/α`. The exceptional event
does not depend on `ℓ`. -/
theorem theorem3_4 {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)), ∀ ℓ : unitInterval → unitInterval,
      dimH (endpointSet (triangulatedCompacts Z ℓ)) = ENNReal.ofReal (1 / α) ∧
        dimH (triangulatedCompacts Z ℓ : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α) := by
  exact Proofs.theorem3_4 hα

/-! ## Invariance principles -/

/-- Proposition 4.1: the continuous invariance principle. The tree `θ k` has `N k` vertices. -/
theorem proposition4_1 (f : C(unitInterval, ℝ)) (hf : ∀ t, 0 ≤ f t) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hmin : DistinctLocalMinima f) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (θ : (k : ℕ) → NoncrossingTree (N k))
    (hheight : Tendsto (fun k => ((treeShape (θ k)).treeHeight : ℝ) / N k) atTop (𝓝 0))
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hwalk : TendstoUniformly
      (fun (k : ℕ) (s : unitInterval) => lukPath (treeShape (θ k)) (B k) s) f atTop) :
    Tendsto (fun k => noncrossingTreeCompacts (θ k)) atTop (𝓝 (continuousCompacts f)) := by
  exact Proofs.proposition4_1 f hf hf0 hf1 hmin hN θ hheight hB hwalk

/-- Corollary 4.2: noncrossing trees whose shape is a critical conditioned Bienaymé–Galton–Watson
tree with finite variance converge in law to the Brownian triangulation, whatever the embeddings. -/
theorem corollary4_2 {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal)
    (P : (n : ℕ) → Measure (NoncrossingTree n))
    (hP : ∀ n, bgwLaw μ (sizeSet n) ≠ 0 → (P n).map treeShape = condBgwLaw μ n) :
    ConvergesInLaw (fun n => (P n).map noncrossingTreeCompacts)
      (along fun n => bgwLaw μ (sizeSet n) ≠ 0) (uniformTriangulationLaw 2) := by
  exact Proofs.corollary4_2 hc hne hvar P hP

/-- Corollary 4.3: uniform noncrossing trees with prescribed degree sequences converge in law to the
Brownian triangulation. The `n`-th tree has `N n` vertices, of which `d n i` have `i` children. -/
theorem corollary4_3 (d : ℕ → ℕ →₀ ℕ) (N : ℕ → ℕ) (hsize : ∀ n, N n = (d n).sum fun _ m => m)
    (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m) (hN : Tendsto N atTop atTop)
    (hmax : Tendsto (fun n => (((d n).support.sup id : ℕ) : ℝ) / √(N n)) atTop (𝓝 0))
    {p : ℕ → ℝ} (hp : ∀ i, Tendsto (fun n => (d n i : ℝ) / N n) atTop (𝓝 (p i)))
    (hsum : HasSum p 1) (hmean : HasSum (fun i : ℕ => (i : ℝ) * p i) 1) {v : ℝ} (hv : 0 < v)
    (hvar : HasSum (fun i : ℕ => (i : ℝ) ^ 2 * p i) (v + 1))
    (hvarlim : Tendsto (fun n => (d n).sum (fun i m => (i : ℝ) ^ 2 * ((m : ℝ) / N n)) - 1)
      atTop (𝓝 v)) :
    ConvergesInLaw
      (fun n => (uniformOn (prescribedDegrees (d n) (N n))).map noncrossingTreeCompacts)
      atTop (uniformTriangulationLaw 2) := by
  exact Proofs.corollary4_3 d N hsize htree hN hmax hp hsum hmean hv hvar hvarlim

/-- Lemma 4.5, (i): a vertex with few descendants is close to `e^{-2πi k/n}`, `k` being its index in
lexicographical order. `descendantCount` is the number `S_k` of strict descendants. -/
theorem lemma4_5_i {n : ℕ} (θ : NoncrossingTree n) (k : Fin n) {ε η : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hheight : ((treeShape θ).treeHeight : ℝ) / n ≤ ε)
    (hS : (descendantCount (decoration θ) k : ℝ) ≤ η * n) :
    ‖circlePoint ((k : ℝ) / n) - circlePoint ((vertexPos θ k : ℝ) / n)‖ ≤ 7 * (ε + η) := by
  exact Proofs.lemma4_5_i θ k hε hη hheight hS

/-- Lemma 4.5, (ii): a vertex with few descendants outside the largest subtree grafted on one of its
children is close to `e^{-2πi k/n}` or to `e^{-2πi (k+S_k)/n}`. -/
theorem lemma4_5_ii {n : ℕ} (θ : NoncrossingTree n) (k : Fin n) {ε η : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hheight : ((treeShape θ).treeHeight : ℝ) / n ≤ ε)
    (hS : (descendantCount (decoration θ) k : ℝ) - maxChildSubtreeSize (decoration θ) k ≤ η * n) :
    min ‖circlePoint ((k : ℝ) / n) - circlePoint ((vertexPos θ k : ℝ) / n)‖
        ‖circlePoint (((k : ℝ) + descendantCount (decoration θ) k) / n) -
          circlePoint ((vertexPos θ k : ℝ) / n)‖ ≤ 7 * (ε + η) := by
  exact Proofs.lemma4_5_ii θ k hε hη hheight hS

/-- Proposition 4.6: the càdlàg invariance principle. The tree `θ k` has `N k` vertices. -/
theorem proposition4_6 {Z : D 1 ℝ} (hZ : IsCodingPath Z) (ℓ : unitInterval → unitInterval)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (θ : (k : ℕ) → NoncrossingTree (N k))
    (hheight : Tendsto (fun k => ((treeShape (θ k)).treeHeight : ℝ) / N k) atTop (𝓝 0))
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hwalk : Tendsto (fun k => lukPath (treeShape (θ k)) (B k)) atTop (𝓝 Z))
    (hleft : ∀ s : unitInterval, 0 < s → s < 1 →
      ∀ (i : (k : ℕ) → Fin (N k)) (c : ℝ), 0 < c →
        Tendsto (fun k => (numChildren (θ k) (i k) : ℝ) / B k) atTop (𝓝 c) →
        Tendsto (fun k => ((i k : ℕ) : ℝ) / N k) atTop (𝓝 (s : ℝ)) →
        Tendsto (fun k => (numLeft (θ k) (i k) : ℝ) / numChildren (θ k) (i k)) atTop
          (𝓝 (ℓ s : ℝ)))
    (hspecial : ∀ s, 0 < pathJump Z s → ¬ IsLocalMin Z (jumpLabelPoint Z s (ℓ s))) :
    Tendsto (fun k => noncrossingTreeCompacts (θ k)) atTop (𝓝 (triangulatedCompacts Z ℓ)) := by
  exact Proofs.proposition4_6 hZ ℓ hN θ hheight hB hwalk hleft hspecial

/-- Theorem 4.7: a conditioned critical Bienaymé–Galton–Watson tree in the domain of attraction of a
stable law of index `α ∈ (1,2)`, embedded uniformly, converges in law to the uniform `α`-stable
triangulation. -/
theorem theorem4_7 {μ : PMF ℕ} {α : ℝ} (hα : α < 2) (hatt : IsAttracted μ α) :
    ConvergesInLaw
      (fun n => ((condBgwLaw μ n).bind (uniformEmbedding n)).map noncrossingTreeCompacts)
      (along fun n => bgwLaw μ (sizeSet n) ≠ 0) (uniformTriangulationLaw α) := by
  exact Proofs.theorem4_7 hα hatt

end TriangulatingStableLaminations
