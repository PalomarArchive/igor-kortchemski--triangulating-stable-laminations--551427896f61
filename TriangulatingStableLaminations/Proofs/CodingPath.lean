/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import BGW.Laminations.StableDimensionAuxFaces

/-!
# Proofs: Proposition 3.1 and the regularity of the stable excursion
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

/-- Proposition 3.1: the decorated chord relation of a coding path is a triangulation, and
its compact carrier is the union of its chords. -/
public theorem proposition3_1 {Z : D 1 ℝ} (hZ : IsCodingPath Z)
    (ℓ : unitInterval → unitInterval) :
    IsTriangulation (triangulatedChordRelation Z ℓ) ∧
      (triangulatedCompacts Z ℓ : Set ClosedDisk) =
        chordUnion (triangulatedChordRelation Z ℓ) := by
  have hdiag : ∀ t : unitInterval, (t, t) ∈ triangulatedChordRelation Z ℓ :=
    fun _ => Or.inl (Or.inl rfl)
  have hcoe := coe_triangulatedCompacts Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg
    hZ.h1 hZ.h2 hZ.h3 hZ.h4 ℓ
  have hunion : chordUnion (triangulatedChordRelation Z ℓ) =
      codedSet (triangulatedChordRelation Z ℓ) := by
    ext z
    rw [StableLaminationDimension.mem_codedSet_iff hdiag]
    simp only [chordUnion, Set.mem_iUnion]
    constructor <;> rintro ⟨p, hp, hz⟩ <;> exact ⟨p, hp, hz⟩
  have hclosed : IsClosed (chordUnion (triangulatedChordRelation Z ℓ)) := by
    rw [hunion]
    exact (isCompact_codedSet_of_isClosed
      (isClosed_triangulatedChordRelation Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg
        hZ.h1 hZ.h2 hZ.h3 hZ.h4 ℓ)).isClosed
  have hnoncross := nonCrossingFamily_triangulatedChordRelation Z hZ.one hZ.pos
    hZ.jump_nonneg ℓ
  refine ⟨?_, hcoe.trans hunion.symm⟩
  refine { noncrossing := hnoncross, isClosed := hclosed, maximal := ?_ }
  intro p hcompat
  by_cases hdeg : boundaryPoint p.1 = boundaryPoint p.2
  · refine ⟨(p.1, p.1), hdiag p.1, ?_⟩
    simp only [chord, hdeg]
  · obtain ⟨w, hw⟩ := StableLaminationDimension.exists_mem_openChord p.1 p.2
    have hwK : w ∈ (triangulatedCompacts Z ℓ : Set ClosedDisk) :=
      triangulatedCompacts_maximal Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg
        hZ.h1 hZ.h2 hZ.h3 hZ.h4 ℓ p hcompat (openSegment_subset_segment ℝ _ _ hw)
    apply StableLaminationDimension.compatibleChord_eq_of_mem hdiag hdeg hcompat hw
    rwa [← hcoe]

/-- The normalized stable excursion almost surely satisfies the coding-path hypotheses
of Proposition 3.1. -/
public theorem ae_isCodingPath {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)), IsCodingPath Z := by
  filter_upwards [levyExcLaw_endpoints_pos ⟨hα.1, hα.2.le⟩,
    ae_leftLim_le_levyExcLaw ⟨hα.1, hα.2.le⟩,
    ae_stableLaminationRegularity_levyExcLaw hα] with Z he hj hr
  exact {
    zero := he.1
    one := he.2.2.1
    pos := he.2.1
    jump_nonneg := hj
    h1 := hr.2.1
    h2 := hr.2.2.1
    h3 := hr.2.2.2.1
    h4 := hr.2.2.2.2 }

end TriangulatingStableLaminations.Proofs
