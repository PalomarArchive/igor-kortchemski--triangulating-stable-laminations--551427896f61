/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import BGW.Laminations.NoncrossingTreeCodingAuxConvergence
import BGW.Laminations.ConditionedDissectionBrownianAux
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.LocallyFinite.NongenericHeight

/-!
# Proofs: size-conditioned Bienaymé laws on plane trees

The Bienaymé law of plane trees, its restriction to a size, and its conditioning on the size, compared with the exact-size law of the BGW library.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

noncomputable section

/-- The Bienaymé law of the trees of size `n` is that of the library's size event. -/
theorem bgwLaw_sizeSet (μ : PMF ℕ) (n : ℕ) :
    bgwLaw μ (sizeSet n) = LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent n) := by
  have hA : MeasurableSet (sizeSet n) := MeasurableSet.of_discrete
  rw [bgwLaw, LocallyFinite.bienaymeLaw_sizeEvent, Measure.sum_apply _ hA]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases ht : t.size = n <;>
    simp [sizeSet, ht, PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]

/-- A size is admissible exactly when the Bienaymé law charges the trees of that size. -/
theorem admissible_iff_bgwLaw_sizeSet_ne_zero {μ : PMF ℕ} (n : ℕ) :
    Admissible μ n ↔ bgwLaw μ (sizeSet n) ≠ 0 := by
  rw [Admissible, bgwLaw_sizeSet]

/-- The Bienaymé law of a single plane tree is its weight. -/
theorem bgwLaw_singleton (μ : PMF ℕ) (t : PlaneTree) :
    bgwLaw μ {t} = PlaneTree.weight (fun k => μ k) t := by
  have hA : MeasurableSet ({t} : Set PlaneTree) := MeasurableSet.of_discrete
  rw [bgwLaw, Measure.sum_apply _ hA, tsum_eq_single t]
  · simp [Measure.smul_apply, Measure.dirac_apply' _ hA]
  · intro s hs
    simp [Measure.smul_apply, Measure.dirac_apply' _ hA, hs]

/-- For an admissible size, the conditioned Bienaymé law is the library's exact plane tree law. -/
theorem condBgwLaw_eq_exactPlaneTreeLaw {μ : PMF ℕ} {n : ℕ}
    (hn : Admissible μ n) :
    condBgwLaw μ n = (BGW.Looptrees.exactPlaneTreeLaw μ n : Measure PlaneTree) := by
  classical
  rw [BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    BGW.StableTrees.DiscreteForest.exactTreeLaw_toMeasure μ n hn,
    ← LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map]
  apply Measure.ext_of_singleton
  intro t
  have hA : MeasurableSet ({t} : Set PlaneTree) := MeasurableSet.of_discrete
  have hsize : MeasurableSet (sizeSet n) := MeasurableSet.of_discrete
  rw [condBgwLaw, cond_apply hsize, LocallyFinite.sizeConditionedPlaneTreeLaw,
    Measure.sum_apply _ hA]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases ht : t.size = n
  · rw [tsum_eq_single ⟨t, ht⟩]
    · have hinter : sizeSet n ∩ ({t} : Set PlaneTree) = {t} := by
        rw [Set.inter_eq_right]
        simpa only [Set.singleton_subset_iff, sizeSet, Set.mem_ofPred_eq] using ht
      rw [hinter]
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, mul_one,
        LocallyFinite.cond_sizeEvent_singleton, ht, ite_true, ENNReal.div_eq_inv_mul,
        PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _), ← bgwLaw_sizeSet,
        bgwLaw_singleton, Pi.one_apply]
    · intro s hs
      have hst : t ≠ s.1 := fun h => hs (Subtype.ext h.symm)
      simp [hst]
  · have hinter : sizeSet n ∩ ({t} : Set PlaneTree) = ∅ :=
      Set.inter_singleton_eq_empty.mpr ht
    rw [hinter]
    simp only [measure_empty, mul_zero]
    have hst (s : {s : PlaneTree // s.size = n}) : t ≠ s.1 := fun h => ht (h ▸ s.2)
    simp [hst]

/-- The exact plane tree law of size `n` is almost surely supported on trees of size `n`. -/
theorem ae_size_exactPlaneTreeLaw {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(BGW.Looptrees.exactPlaneTreeLaw μ n : Measure PlaneTree), τ.size = n := by
  rw [BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    MeasureTheory.ae_map_iff BGW.Looptrees.measurable_finiteTreeOrLeaf.aemeasurable
      MeasurableSet.of_discrete]
  filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size hn] with τ hτ
  exact hτ.2

end

end TriangulatingStableLaminations.Proofs
