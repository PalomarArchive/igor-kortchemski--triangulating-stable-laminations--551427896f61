/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import BGW.Laminations.RootModifiedResidualWalk

/-!
# Proofs: the modified plane tree law

The law of a modified plane tree, seen through the embedding of plane trees into locally finite trees, and its conditioning on the size.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.LocallyFinite BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

noncomputable section

/-- The modified law of a single plane tree is the root-modified law of its embedding. -/
theorem modifiedLaw_singleton (μ₀ μ : PMF ℕ) (t : PlaneTree) :
    modifiedLaw μ₀ μ {t} = rootModifiedLaw μ₀.toMeasure μ.toMeasure {t.toLocallyFinite} := by
  classical
  rw [modifiedLaw, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single t]
  · rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp only [smul_eq_mul, Set.indicator_of_mem (Set.mem_singleton t), Pi.one_apply, mul_one]
    rw [rootModifiedLaw_toLocallyFinite, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton _)]
    cases t with
    | node ts =>
      simp only [PlaneTree.degrees_node, List.tail_cons, PlaneTree.children_node,
        List.map_flatten, List.prod_flatten, List.map_map,
        Function.comp_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      rfl
  · intro u hu
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton t), hu]

/-- The modified law of a set of plane trees is the root-modified law of its image in the locally finite trees. -/
theorem modifiedLaw_image (μ₀ μ : PMF ℕ) (S : Set PlaneTree) :
    modifiedLaw μ₀ μ S = rootModifiedLaw μ₀.toMeasure μ.toMeasure (PlaneTree.toLocallyFinite '' S) := by
  have hunion {E : Type} (f : PlaneTree → E) :
      f '' S = ⋃ t : S, {f t.1} := by
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩, fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩⟩
  have hdisj {E : Type} {f : PlaneTree → E} (hf : Function.Injective f) :
      Pairwise (Function.onFun Disjoint (fun t : S => ({f t.1} : Set E))) :=
    fun _ _ hst => Set.disjoint_singleton.mpr (fun he => hst (Subtype.ext (hf he)))
  have hS : S = ⋃ t : S, {t.1} := (Set.image_id S).symm.trans (hunion id)
  conv_lhs => rw [hS]
  have hleft := measure_iUnion (μ := modifiedLaw μ₀ μ)
    (hdisj (f := fun t => t) Function.injective_id) (fun _ => measurableSet_singleton _)
  have hright := measure_iUnion (μ := rootModifiedLaw μ₀.toMeasure μ.toMeasure)
    (hdisj PlaneTree.toLocallyFinite_injective) (fun _ => measurableSet_singleton _)
  rw [hunion PlaneTree.toLocallyFinite, hleft, hright]
  exact tsum_congr fun t => modifiedLaw_singleton μ₀ μ t

/-- The modified law of the trees of size `n` is the root-modified law of the size event. -/
theorem modifiedLaw_size (μ₀ μ : PMF ℕ) (n : ℕ) :
    modifiedLaw μ₀ μ (sizeSet n) = rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) :=
  (modifiedLaw_image μ₀ μ _).trans (congrArg _ (sizeEvent_eq_image n).symm)

/-- When the size event is charged, the conditioned modified law is the root-modified plane tree law. -/
theorem condModifiedLaw_eq (μ₀ μ : PMF ℕ) (n : ℕ)
    (hn : rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0) :
    condModifiedLaw μ₀ μ n = (rootModifiedPlaneTreeLaw μ₀.toMeasure μ n : Measure PlaneTree) := by
  ext S hS
  rw [coe_rootModifiedPlaneTreeLaw μ n hn, Measure.map_apply
    BGW.Looptrees.measurable_finiteTreeOrLeaf hS]
  change ((modifiedLaw μ₀ μ)[|sizeSet n]) S =
    ((rootModifiedLaw μ₀.toMeasure μ.toMeasure)[|sizeEvent n]) (BGW.Looptrees.finiteTreeOrLeaf ⁻¹' S)
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    ProbabilityTheory.cond_apply (measurableSet_sizeEvent n), modifiedLaw_size, modifiedLaw_image]
  have he : PlaneTree.toLocallyFinite '' (sizeSet n ∩ S) =
      sizeEvent n ∩ BGW.Looptrees.finiteTreeOrLeaf ⁻¹' S := by
    ext T
    constructor
    · rintro ⟨t, ⟨htn, htS⟩, rfl⟩
      exact ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mpr htn,
        by simpa only [Set.mem_preimage, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using htS⟩
    · rintro ⟨hT, hS'⟩
      obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
      exact ⟨t, ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mp hT,
        by simpa only [Set.mem_preimage, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using hS'⟩, rfl⟩
  rw [he]

end

end TriangulatingStableLaminations.Proofs
