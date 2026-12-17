/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import BGW.StableTrees.Scalar.FiniteVariance
public import BGW.StableTrees.Attraction.StableDomainTail

/-!
# Proofs: Criteria for the domain of attraction of a stable law
-/

public section

namespace TriangulatingStableLaminations.Proofs

open MeasureTheory ProbabilityTheory Filter Set
open BGW.StableTrees
open scoped ENNReal Topology

/-- A critical offspring law with finite second moment is attracted with index `2`. -/
public theorem isAttracted_of_finiteVariance {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) : IsAttracted μ 2 := by
  refine ⟨_, Scalar.stableDomain_of_finiteVariance hc hne ?_⟩
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
  have hi := integrable_sum_dirac (x := fun k : ℕ => k) (c := fun k => μ k)
    (f := fun k : ℕ => (k : ℝ) ^ 2) (fun k => PMF.apply_ne_top μ k)
    (hvar.congr fun k => by
      rw [Real.norm_of_nonneg (by positivity)]
      ring)
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

/-- A critical offspring law with the stated regularly varying tail is attracted with index `α`. -/
public theorem isAttracted_of_tail {μ : PMF ℕ} {α : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hα : 1 < α ∧ α ≤ 2) {g : ℝ → ℝ} (hmeas : Measurable g) (hpos : ∀ x, 0 < x → 0 < g x)
    (hslow : ∀ c : ℝ, 0 < c → Tendsto (fun x => g (c * x) / g x) atTop (𝓝 1))
    (htail : ∀ n : ℕ, 1 ≤ n → μ.toMeasure.real (Ici n) = g n * (n : ℝ) ^ (-α)) :
    IsAttracted μ α := by
  refine Attraction.exists_stableDomain_of_tail hc hne hα hmeas
    (fun x hx => (hpos x hx).le) hslow ?_
  intro n hn
  change μ.toMeasure.real (Ici n) = _
  rw [htail n hn]
  ring

end TriangulatingStableLaminations.Proofs
