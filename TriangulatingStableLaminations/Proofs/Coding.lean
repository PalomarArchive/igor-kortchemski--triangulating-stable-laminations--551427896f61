/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.CodingAux
import TriangulatingStableLaminations.Proofs.CodingPath
import TriangulatingStableLaminations.Proofs.Dimension

/-!
# Proofs: Remarks 3.2 and 3.3
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

open TriangulatingStableLaminations

set_option autoImplicit false

/-- Remark 3.2: for the zero labelling, every face is triangulated from its leftmost vertex. -/
public theorem remark3_2 (Z : D 1 ℝ) :
    triangulatedChordRelation Z (fun _ => 0) = cadlagChordRelation Z ∪
      {p | ∃ s, 0 < pathJump Z s ∧ ∃ r ∈ faceBoundary Z s, p = (s, r) ∨ p = (r, s)} := by
  ext p
  simp [triangulatedChordRelation, faceFanRelation, pathJump]


/-- Remark 3.3: the square with its diagonal is not coded, even after adding the circle. -/
public theorem remark3_3_square :
    ¬ IsCoded squareLamination ∧ ¬ IsCoded (squareLamination ∪ range boundaryPoint) :=
  CodingAux.square_not_coded

/-- Remark 3.3: almost surely, no jumps labelling of a stable excursion gives a coded lamination. -/
public theorem remark3_3_triangulated {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)), ∀ ℓ : unitInterval → unitInterval,
      ¬ IsCoded (triangulatedCompacts Z ℓ : Set ClosedDisk) := by
  filter_upwards [ae_isCodingPath hα, ae_stableFaceBoundary_dimH hα,
    ae_stableLaminationRegularity_levyExcLaw hα, theorem3_4 hα] with Z hZ hface hreg hdim ℓ
  obtain ⟨u, hu, _⟩ := hreg.1.exists_mem_open isOpen_univ
    (univ_nonempty (α := unitInterval))
  have hu' : 0 < pathJump Z u :=
    lt_of_le_of_ne (sub_nonneg.mpr (hZ.jump_nonneg u)) (Ne.symm hu)
  have hpos : 0 < dimH (boundaryPoint '' faceBoundary Z u) := by
    rw [hface u hu']
    exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr (zero_lt_one.trans hα.1))
  apply CodingAux.face_not_coded hZ ℓ hu' hpos
  apply CodingAux.interior_eq_empty_of_dimH_lt_two
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hdiv : 1 / α < 1 := (div_lt_iff₀ hα0).mpr (by simpa using hα.1)
  rw [(hdim ℓ).2, ← ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)

end TriangulatingStableLaminations.Proofs
