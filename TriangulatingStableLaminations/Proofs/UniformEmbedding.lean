/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.BgwLaw
import BGW.LocallyFinite.NongenericHeight

/-!
# Proofs: Theorem 4.7
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

noncomputable section

private theorem uniformEmbedding_eq_uniformEmbeddingLaw {n : ℕ} (hn : 0 < n)
    (t : PlaneTree) : uniformEmbedding n t = uniformEmbeddingLaw hn t := by
  classical
  apply Measure.ext_of_singleton
  intro θ
  have hset : {θ : NoncrossingTree n | treeShape θ = t} = (shapeFiber hn t : Set _) := by
    ext θ
    simp [shapeFiber, treeShape]
  change uniformOn {θ : NoncrossingTree n | treeShape θ = t} {θ} =
    Measure.uniformOfFinset (shapeFiber hn t) {θ}
  rw [hset]
  have hsingle : ({θ} : Set (NoncrossingTree n)) = (({θ} : Finset _) : Set _) := by simp
  rw [hsingle, uniformOn_apply_finset, Measure.uniformOfFinset_apply]
  simp only [Finset.coe_singleton, Set.mem_singleton_iff]
  have hinter : shapeFiber hn t ∩ {θ} = {x ∈ shapeFiber hn t | x = θ} := by
    ext x
    simp [and_comm]
  rw [← hinter]


private theorem map_uniformEmbedding_eq_uniformEmbeddingCompacts {n : ℕ} (hn : 0 < n)
    {t : PlaneTree} (ht : t.size = n) :
    (uniformEmbedding n t).map noncrossingTreeCompacts = uniformEmbeddingCompacts n t := by
  rw [uniformEmbedding_eq_uniformEmbeddingLaw hn, uniformEmbeddingCompacts, dite_eq_left ⟨hn, ht⟩]

private theorem image_condBgwLaw_eq_uniformlyEmbeddedTreeLaw {μ : PMF ℕ} {n : ℕ}
    (hn : Admissible μ n) :
    ((condBgwLaw μ n).bind (uniformEmbedding n)).map noncrossingTreeCompacts =
      (uniformlyEmbeddedTreeLaw μ n : Measure (NonemptyCompacts ClosedDisk)) := by
  have hae := ae_size_exactPlaneTreeLaw hn
  obtain ⟨t, ht⟩ := hae.exists
  have hnpos : 0 < n := ht ▸ t.size_pos
  rw [condBgwLaw_eq_exactPlaneTreeLaw hn, coe_uniformlyEmbeddedTreeLaw,
    Measure.map_bind measurable_from_top.aemeasurable measurable_from_top.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [hae] with t ht
  exact map_uniformEmbedding_eq_uniformEmbeddingCompacts hnpos ht

private theorem tendsto_along_of_tendsto_subseq {X : Type*} [TopologicalSpace X]
    {p : ℕ → Prop} {u : ℕ → X} {a : X}
    (h : ∀ q : ℕ → ℕ, StrictMono q → (∀ k, p (q k)) →
      Tendsto (fun k => u (q k)) atTop (𝓝 a)) :
    Tendsto u (atTop ⊓ 𝓟 {n | p n}) (𝓝 a) := by
  rw [tendsto_def]
  intro s hs
  by_contra hns
  have hf : ∃ᶠ n in atTop ⊓ 𝓟 {n | p n}, u n ∉ s :=
    Filter.not_eventually.mp hns
  rw [frequently_inf_principal] at hf
  obtain ⟨q, hq, hqu⟩ := extraction_of_frequently_atTop hf
  have hlim := h q hq (fun k => (hqu k).1)
  have hev : {k | u (q k) ∈ s} ∈ atTop := hlim hs
  have hev' : ∀ᶠ k in atTop, u (q k) ∈ s := hev
  obtain ⟨k, hk⟩ := hev'.exists
  exact (hqu k).2 hk

private theorem tendsto_uniformlyEmbeddedTreeLaw_along {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hα : α < 2) :
    Tendsto (uniformlyEmbeddedTreeLaw μ) (along fun n => Admissible μ n)
      (𝓝 (uniformStableTriangulationLaw α)) := by
  apply tendsto_along_of_tendsto_subseq
  intro q hq hqa
  exact tendsto_uniformlyEmbeddedTreeLaw h hα hq.tendsto_atTop hqa

/-- Theorem 4.7. -/
theorem theorem4_7 {μ : PMF ℕ} {α : ℝ} (hα : α < 2) (hatt : IsAttracted μ α) :
    ConvergesInLaw
      (fun n => ((condBgwLaw μ n).bind (uniformEmbedding n)).map noncrossingTreeCompacts)
      (along fun n => bgwLaw μ (sizeSet n) ≠ 0) (uniformTriangulationLaw α) := by
  obtain ⟨B, hB⟩ := hatt
  rw [uniformTriangulationLaw, ite_eq_left hα]
  intro f
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_uniformlyEmbeddedTreeLaw_along hB hα)) f
  have hfilters : (along fun n => Admissible μ n) = (along fun n => bgwLaw μ (sizeSet n) ≠ 0) := by
    congr 2
    ext n
    exact admissible_iff_bgwLaw_sizeSet_ne_zero n
  rw [hfilters] at hlim
  apply hlim.congr'
  filter_upwards [eventually_inf_principal.mpr (Filter.Eventually.of_forall fun n hn =>
    (admissible_iff_bgwLaw_sizeSet_ne_zero n).mpr hn)] with n hn
  rw [image_condBgwLaw_eq_uniformlyEmbeddedTreeLaw hn]

end

end TriangulatingStableLaminations.Proofs
