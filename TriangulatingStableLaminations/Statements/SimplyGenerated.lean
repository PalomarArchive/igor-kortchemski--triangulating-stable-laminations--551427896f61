/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import TriangulatingStableLaminations.Proofs.ModifiedTree
public import TriangulatingStableLaminations.Proofs.RootDegree
public import TriangulatingStableLaminations.Proofs.ShapeLaw
public import BGW.StableTrees.Attraction.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Simply generated noncrossing trees and modified Bienaymé–Galton–Watson trees

`StableDomain μ α B` says that `μ` is critical with `μ(1) ≠ 1`, that `1 < α ≤ 2`, and that the walk
with steps `μ(· + 1)`, divided by `B_n`, converges in law to `X_α(1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations

/-- Theorem 5.1: the shape of a simply generated noncrossing tree is a modified
Bienaymé–Galton–Watson tree conditioned on its size. Here `b` is any positive number for which the
two series converge, `b = ρ` included. -/
theorem theorem5_1 (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b) {μ₀ μ : PMF ℕ}
    (hμ₀ : IsRootOffspring w b μ₀) (hμ : IsNodeOffspring w b μ) {n : ℕ} (hn : 2 ≤ n)
    (hZ : partitionSum w n ≠ 0) :
    (simplyGeneratedLaw w n).map treeShape = condModifiedLaw μ₀ μ n := by
  exact Proofs.theorem5_1 w hb hμ₀ hμ hn hZ

/-- The offspring laws of Theorem 5.1 exist for every `b ∈ (0, ρ)`, as soon as `w` is not zero. -/
theorem theorem5_1_exists (w : ℕ → ℝ≥0) (hw : ∃ k, 1 ≤ k ∧ w k ≠ 0) {b : ℝ} (hb : 0 < b)
    (hbρ : ENNReal.ofReal b < weightRadius w) :
    ∃ μ₀ μ : PMF ℕ, IsRootOffspring w b μ₀ ∧ IsNodeOffspring w b μ := by
  exact Proofs.theorem5_1_exists w hw hb hbρ

/-- Theorem 5.4: the rescaled Łukasiewicz path of a modified Bienaymé–Galton–Watson tree conditioned
on its size converges in law to `X^ex_α`. -/
theorem theorem5_4 {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    ConvergesInLaw (fun n => (condModifiedLaw μ₀ μ n).map fun t => lukPath t (B n))
      (along fun n => modifiedLaw μ₀ μ (sizeSet n) ≠ 0)
      (levyExcLaw α : Measure (D 1 ℝ)) := by
  exact Proofs.theorem5_4 h h0 hmean

/-- Proposition 5.6: joint limit of the number of vertices outside the largest subtree grafted on
the root, the root excluded, and of the degree of the root. -/
theorem proposition5_6 {μ₀ μ : PMF ℕ} {α : ℝ} (hatt : IsAttracted μ α)
    (hap : Attraction.Aperiodic μ) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) (k L : ℕ) (hL : 1 ≤ L) :
    Tendsto (fun n => (condModifiedLaw μ₀ μ n).real
        {t | n - 1 - maxRootSubtree t = k ∧ t.rootDegree = L}) atTop
      (𝓝 ((forestLaw μ (L - 1)).real (forestSizeSet (L - 1) k) *
        (L * (μ₀ L).toReal / rootMean μ₀))) := by
  exact Proofs.proposition5_6 hatt hap h0 hmean k L hL

/-- Lemma 5.7, (i): asymptotic probability that a modified tree has `n` vertices. -/
theorem lemma5_7_i {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B)
    (hap : Attraction.Aperiodic μ) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    Tendsto (fun n : ℕ => (modifiedLaw μ₀ μ).real (sizeSet n) * (n * B n)) atTop
      (𝓝 (|Real.Gamma (-1 / α)|⁻¹ * rootMean μ₀)) := by
  exact Proofs.lemma5_7_i h hap h0 hmean

/-- Lemma 5.7, (ii): the degree of the root converges to the size-biased law, uniformly. -/
theorem lemma5_7_ii {μ₀ μ : PMF ℕ} {α : ℝ} (hatt : IsAttracted μ α)
    (hap : Attraction.Aperiodic μ) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    TendstoUniformly (fun n k => (condModifiedLaw μ₀ μ n).real {t | t.rootDegree = k})
      (fun k : ℕ => k * (μ₀ k).toReal / rootMean μ₀) atTop := by
  exact Proofs.lemma5_7_ii hatt hap h0 hmean

/-- Lemma 5.7, (iii): in a forest of `k` trees conditioned on having `n` vertices, the number of
vertices outside the largest tree converges in law to the size of a forest of `k - 1` trees. -/
theorem lemma5_7_iii {μ : PMF ℕ} {α : ℝ} (hatt : IsAttracted μ α)
    (hap : Attraction.Aperiodic μ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Tendsto (fun n => ((forestLaw μ k)[|forestSizeSet k n]).real
        {F | n - Finset.univ.sup (fun i => (F i).size) = m}) atTop
      (𝓝 ((forestLaw μ (k - 1)).real (forestSizeSet (k - 1) m))) := by
  exact Proofs.lemma5_7_iii hatt hap hk m

end TriangulatingStableLaminations
