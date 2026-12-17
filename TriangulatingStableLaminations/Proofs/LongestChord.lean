/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import BGW.Laminations.ChordCrossing
public import BGW.Laminations.TreeDissectionBridgeAux

/-!
# Proofs: Continuity of the longest chord and Corollary 1.2
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

private lemma abs_clock_sub_le_one (s t : unitInterval) : |(t : ℝ) - s| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]

private lemma chordLength_nonneg (s t : unitInterval) : 0 ≤ chordLength s t := by
  rw [chordLength]
  exact le_min (abs_nonneg _) (sub_nonneg.mpr (abs_clock_sub_le_one s t))

private lemma chordLength_le_one (s t : unitInterval) : chordLength s t ≤ 1 := by
  exact (min_le_right _ _).trans (by linarith [abs_nonneg ((t : ℝ) - s)])

/-- Two times with the same boundary point are equal, or are the endpoints `0` and `1`. -/
lemma time_eq_or_zero_one_of_boundaryPoint_eq {s t : unitInterval}
    (h : boundaryPoint s = boundaryPoint t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have h0 : ((0 : unitInterval) : ℝ) < 1 := by norm_num
  by_cases hs : (s : ℝ) < 1
  · by_cases ht : (t : ℝ) < 1
    · exact Or.inl (BGW.Laminations.ConditionedDissection.boundaryPoint_injOn_lt_one hs ht h)
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      rw [ht1, ← boundaryPoint_zero_eq_one] at h
      exact Or.inr (Or.inl ⟨BGW.Laminations.ConditionedDissection.boundaryPoint_injOn_lt_one hs h0 h, ht1⟩)
  · have hs1 : s = 1 := Subtype.ext (le_antisymm s.2.2 (not_lt.mp hs))
    by_cases ht : (t : ℝ) < 1
    · rw [hs1, ← boundaryPoint_zero_eq_one] at h
      exact Or.inr (Or.inr ⟨hs1,
        (BGW.Laminations.ConditionedDissection.boundaryPoint_injOn_lt_one h0 ht h).symm⟩)
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      exact Or.inl (hs1.trans ht1.symm)

/-- The chord length is symmetric. -/
lemma chordLength_comm (s t : unitInterval) : chordLength s t = chordLength t s := by
  simp only [chordLength, abs_sub_comm]

/-- The chord length from `s` to `0` equals that from `s` to `1`. -/
lemma chordLength_zero_right (s : unitInterval) :
    chordLength s 0 = chordLength s 1 := by
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  change min |(0 : ℝ) - s| (1 - |(0 : ℝ) - s|) =
    min |(1 : ℝ) - s| (1 - |(1 : ℝ) - s|)
  rw [zero_sub, abs_neg, abs_of_nonneg hs0, abs_of_nonneg (sub_nonneg.mpr hs1), sub_sub_cancel]
  exact min_comm _ _

/-- The chord length from `0` to `s` equals that from `1` to `s`. -/
lemma chordLength_zero_left (s : unitInterval) :
    chordLength 0 s = chordLength 1 s := by
  calc
    chordLength 0 s = chordLength s 0 := chordLength_comm _ _
    _ = chordLength s 1 := chordLength_zero_right s
    _ = chordLength 1 s := chordLength_comm _ _

/-- The chord length depends only on the boundary points of its endpoints. -/
lemma chordLength_congr {s t u v : unitInterval}
    (hs : boundaryPoint s = boundaryPoint u) (ht : boundaryPoint t = boundaryPoint v) :
    chordLength s t = chordLength u v := by
  rcases time_eq_or_zero_one_of_boundaryPoint_eq hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases time_eq_or_zero_one_of_boundaryPoint_eq ht with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [chordLength_zero_right, chordLength_zero_left]

/-- Two equal chords between distinct boundary points have the same chord length. -/
lemma chordLength_eq_of_chord_eq {s t u v : unitInterval}
    (hst : boundaryPoint s ≠ boundaryPoint t)
    (h : chord s t = chord u v) : chordLength s t = chordLength u v := by
  have hs : (boundaryPoint s : ℂ) ∈ segment ℝ (boundaryPoint u : ℂ) (boundaryPoint v : ℂ) := by
    have hs' : boundaryPoint s ∈ chord s t := left_mem_segment ℝ _ _
    rw [h] at hs'
    exact hs'
  have ht : (boundaryPoint t : ℂ) ∈ segment ℝ (boundaryPoint u : ℂ) (boundaryPoint v : ℂ) := by
    have ht' : boundaryPoint t ∈ chord s t := right_mem_segment ℝ _ _
    rw [h] at ht'
    exact ht'
  rcases BrownianAux.endpoint_mem_segment_of_norm_one (BrownianAux.norm_boundaryPoint u)
      (BrownianAux.norm_boundaryPoint v) (BrownianAux.norm_boundaryPoint s) hs with hs | hs <;>
    rcases BrownianAux.endpoint_mem_segment_of_norm_one (BrownianAux.norm_boundaryPoint u)
      (BrownianAux.norm_boundaryPoint v) (BrownianAux.norm_boundaryPoint t) ht with ht | ht
  · exact (hst ((Subtype.ext hs).trans (Subtype.ext ht).symm)).elim
  · exact chordLength_congr (Subtype.ext hs) (Subtype.ext ht)
  · rw [chordLength_comm]
    exact chordLength_congr (Subtype.ext ht) (Subtype.ext hs)
  · exact (hst ((Subtype.ext hs).trans (Subtype.ext ht).symm)).elim

/-- A chord between two times with the same boundary point has length zero. -/
lemma chordLength_eq_zero_of_boundaryPoint_eq {s t : unitInterval}
    (h : boundaryPoint s = boundaryPoint t) : chordLength s t = 0 := by
  calc
    chordLength s t = chordLength s s := chordLength_congr rfl h.symm
    _ = 0 := by norm_num [chordLength]

/-- The longest chord of the compact set drawn by a noncrossing tree is its longest edge. -/
public theorem longestChord_noncrossingTreeCompacts {n : ℕ} (hn : 2 ≤ n) (θ : NoncrossingTree n) :
    longestChord (noncrossingTreeCompacts θ) = treeLongestChord θ := by
  classical
  let E := noncrossingTreeChordRelation θ
  have hE : E.Finite := by
    apply Set.Finite.subset (Set.finite_range
      (fun p : Fin n × Fin n => (clockTime p.1, clockTime p.2)))
    rintro p ⟨a, b, _, rfl⟩
    exact ⟨(a, b), rfl⟩
  have hedge_subset {a b : Fin n} (hab : s(a, b) ∈ θ.edges) :
      chord (clockTime a) (clockTime b) ⊆ (noncrossingTreeCompacts θ : Set ClosedDisk) := by
    rw [coe_noncrossingTreeCompacts]
    intro z hz
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨(clockTime a, clockTime b), ⟨a, b, hab, rfl⟩, hz⟩)
  have hnonempty : {x | ∃ a b : Fin n,
      s(a, b) ∈ θ.edges ∧ x = chordLength (clockTime a) (clockTime b)}.Nonempty := by
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    let v : Fin n := ⟨0, by omega⟩
    obtain ⟨u, huv⟩ := θ.isTree.connected.preconnected.exists_adj_of_nontrivial v
    have hedge : s(v, u) ∈ θ.edges := ((SimpleGraph.fromEdgeSet_adj _).mp huv).1
    exact ⟨chordLength (clockTime v) (clockTime u), ⟨v, u, hedge, rfl⟩⟩
  have hbdd : BddAbove {x | ∃ a b : Fin n,
      s(a, b) ∈ θ.edges ∧ x = chordLength (clockTime a) (clockTime b)} := by
    refine ⟨1, ?_⟩
    rintro x ⟨a, b, _, rfl⟩
    exact chordLength_le_one _ _
  have hsets : {x | ∃ s t : unitInterval,
      chord s t ⊆ (noncrossingTreeCompacts θ : Set ClosedDisk) ∧ x = chordLength s t} =
      insert 0 {x | ∃ a b : Fin n,
        s(a, b) ∈ θ.edges ∧ x = chordLength (clockTime a) (clockTime b)} := by
    ext x
    constructor
    · rintro ⟨s, t, hsub, rfl⟩
      by_cases hst : boundaryPoint s = boundaryPoint t
      · exact Set.mem_insert_iff.mpr (Or.inl (chordLength_eq_zero_of_boundaryPoint_eq hst))
      · obtain ⟨p, hp, heq⟩ :=
          BGW.Laminations.ConditionedDissection.exists_chord_eq_of_subset_codedCompactsOfRelation hE hst hsub
        rcases hp with ⟨a, b, hab, rfl⟩
        exact Set.mem_insert_iff.mpr (Or.inr ⟨a, b, hab, chordLength_eq_of_chord_eq hst heq⟩)
    · intro hx
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨a, b, hab, rfl⟩
      · refine ⟨0, 0, ?_, by norm_num [chordLength]⟩
        rw [coe_noncrossingTreeCompacts]
        exact fun _ hz => Or.inl hz
      · exact ⟨clockTime a, clockTime b, hedge_subset hab, rfl⟩
  change sSup _ = sSup _
  rw [hsets, csSup_insert hbdd hnonempty]
  apply sup_eq_right.mpr
  obtain ⟨x, hx⟩ := hnonempty
  have hx0 : 0 ≤ x := by
    rcases hx with ⟨a, b, _, rfl⟩
    exact chordLength_nonneg _ _
  exact hx0.trans (le_csSup hbdd hx)

open scoped RealInnerProductSpace

private lemma boundary_exp (x : ℝ) :
    Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) =
      (Real.cos (2 * Real.pi * x) : ℂ) - (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  rw [show (-(2 * Real.pi * Complex.I * (x : ℂ))) = (-(2 * Real.pi * x) : ℝ) * Complex.I by
    push_cast
    ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg]
  abel
  simp only [neg_smul, one_smul, neg_mul]

private lemma midpoint_exp_norm_sq (s t : ℝ) :
    ‖((Complex.exp (-(2 * Real.pi * Complex.I * (s : ℂ))) +
      Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))) / 2)‖ ^ 2 =
      Real.cos (Real.pi * (t - s)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [boundary_exp, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im,
    mul_zero, mul_one, sub_zero, zero_sub, add_zero]
  have h₁ := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  have h₂ := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  have hsum := Real.cos_add (2 * Real.pi * t) (-2 * Real.pi * s)
  have hdiff : 2 * Real.pi * t + -2 * Real.pi * s = 2 * (Real.pi * (t - s)) := by ring
  rw [hdiff, Real.cos_two_mul] at hsum
  rw [show -2 * Real.pi * s = -(2 * Real.pi * s) by ring, Real.cos_neg, Real.sin_neg] at hsum
  nlinarith

private lemma chordLength_le_half (s t : unitInterval) : chordLength s t ≤ 1 / 2 := by
  have h₁ := min_le_left |(t : ℝ) - s| (1 - |(t : ℝ) - s|)
  have h₂ := min_le_right |(t : ℝ) - s| (1 - |(t : ℝ) - s|)
  change min |(t : ℝ) - s| (1 - |(t : ℝ) - s|) ≤ 1 / 2
  linarith

private lemma cos_pi_chordLength (s t : unitInterval) :
    Real.cos (Real.pi * chordLength s t) = |Real.cos (Real.pi * ((t : ℝ) - s))| := by
  have hd0 : 0 ≤ |(t : ℝ) - s| := abs_nonneg _
  have hd1 := abs_clock_sub_le_one s t
  have hcosabs : Real.cos (Real.pi * |(t : ℝ) - s|) =
      Real.cos (Real.pi * ((t : ℝ) - s)) := by
    rw [← Real.cos_abs (Real.pi * ((t : ℝ) - s))]
    congr 1
    simp only [abs_mul, abs_of_pos Real.pi_pos]
  unfold chordLength
  by_cases h : |(t : ℝ) - s| ≤ 1 - |(t : ℝ) - s|
  · rw [min_eq_left h]
    have hc_abs : 0 ≤ Real.cos (Real.pi * |(t : ℝ) - s|) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by nlinarith [abs_nonneg ((t : ℝ) - s), Real.pi_pos]) (by
        nlinarith [Real.pi_pos])
    have hc : 0 ≤ Real.cos (Real.pi * ((t : ℝ) - s)) := by rwa [← hcosabs]
    rw [hcosabs, abs_of_nonneg hc]
  · rw [min_eq_right (le_of_not_ge h)]
    have hc_abs : Real.cos (Real.pi * |(t : ℝ) - s|) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, le_of_not_ge h])
        (by nlinarith [Real.pi_pos])
    rw [show Real.pi * (1 - |(t : ℝ) - s|) = Real.pi - Real.pi * |(t : ℝ) - s| by ring,
      Real.cos_pi_sub, hcosabs]
    have hc : Real.cos (Real.pi * ((t : ℝ) - s)) ≤ 0 := by rwa [← hcosabs]
    rw [abs_of_nonpos hc]

private lemma norm_midpoint_le_of_mem_segment {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hz : z ∈ segment ℝ a b) : ‖(1 / 2 : ℝ) • (a + b)‖ ≤ ‖z‖ := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨r, _, rfl⟩ := hz
  have horth : inner ℝ ((1 / 2 : ℝ) • (a + b)) (b - a) = 0 := by
    simp only [inner_sub_right, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a]
    ring
  have hz : AffineMap.lineMap a b r =
      (1 / 2 : ℝ) • (a + b) + (r - 1 / 2) • (b - a) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [hz]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real, real_inner_smul_right, horth]
  simp only [mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma average_eq_midpoint (a b : ℂ) :
    (1 / 2 : ℝ) • (a + b) = (a + b) / 2 := by
  simp only [Complex.real_smul]
  push_cast
  ring

private lemma average_eq_midpoint' (a b : ℂ) :
    (1 / 2 : ℝ) • (a + b) = midpoint ℝ a b := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  norm_num [one_div]

private lemma norm_chordMidpoint (s t : unitInterval) :
    ‖(1 / 2 : ℝ) • ((boundaryPoint s : ℂ) + (boundaryPoint t : ℂ))‖ =
      Real.cos (Real.pi * chordLength s t) := by
  have hsq := midpoint_exp_norm_sq (s : ℝ) (t : ℝ)
  rw [average_eq_midpoint, cos_pi_chordLength]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, ← hsq]
  congr 2
  simp only [boundaryPoint]
  congr 2 <;> ring

private lemma chordMidpoint_mem (s t : unitInterval) :
    (⟨midpoint ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ),
      (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint s).2 (boundaryPoint t).2
        (midpoint_mem_segment (𝕜 := ℝ) (boundaryPoint s : ℂ) (boundaryPoint t : ℂ))⟩ :
        ClosedDisk) ∈ chord s t := by
  exact midpoint_mem_segment (𝕜 := ℝ) _ _

private lemma closedDisk_zero_dist (z : ClosedDisk) : dist 0 z = ‖(z : ℂ)‖ := by
  rw [Subtype.dist_eq]
  change dist (0 : ℂ) (z : ℂ) = ‖(z : ℂ)‖
  exact dist_zero_left _

/-- On a geodesic lamination, the longest chord is determined by the distance from the centre. -/
public theorem longestChord_eq_arccos_infDist {L : NonemptyCompacts ClosedDisk}
    (hL : IsGeodesicLamination L) :
    longestChord L = Real.arccos (Metric.infDist 0 (L : Set ClosedDisk)) / Real.pi := by
  obtain ⟨E, _, hE⟩ := hL
  let U : Set ClosedDisk := ⋃ p ∈ E, chord p.1 p.2
  let A : Set ℝ := {x | ∃ s t : unitInterval,
    chord s t ⊆ (L : Set ClosedDisk) ∧ x = chordLength s t}
  change (L : Set ClosedDisk) = closure U at hE
  have hU_sub : ∀ p ∈ E, chord p.1 p.2 ⊆ (L : Set ClosedDisk) := by
    intro p hp
    rw [hE]
    exact fun _ hz => subset_closure (Set.mem_iUnion₂.mpr ⟨p, hp, hz⟩)
  have hA_nonempty : A.Nonempty := by
    have hUne : U.Nonempty := by
      by_contra h
      have hemp : U = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      have hLE : (L : Set ClosedDisk) = ∅ := by rw [hE, hemp, closure_empty]
      exact L.nonempty.ne_empty hLE
    obtain ⟨z, hz⟩ := hUne
    obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨chordLength p.1 p.2, ⟨p.1, p.2, hU_sub p hp, rfl⟩⟩
  have hA_bdd : BddAbove A := by
    refine ⟨1 / 2, ?_⟩
    rintro x ⟨s, t, _, rfl⟩
    exact chordLength_le_half s t
  have hΛ0 : 0 ≤ longestChord L := by
    obtain ⟨x, s, t, hsub, rfl⟩ := hA_nonempty
    exact (chordLength_nonneg s t).trans (le_csSup hA_bdd ⟨s, t, hsub, rfl⟩)
  have hΛhalf : longestChord L ≤ 1 / 2 := by
    apply csSup_le hA_nonempty
    rintro x ⟨s, t, _, rfl⟩
    exact chordLength_le_half s t
  have hπΛ0 : 0 ≤ Real.pi * longestChord L := mul_nonneg Real.pi_pos.le hΛ0
  have hπΛπ : Real.pi * longestChord L ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hcos_mem {s t : unitInterval} (hsub : chord s t ⊆ (L : Set ClosedDisk))
      {z : ClosedDisk} (hz : z ∈ chord s t) :
      Real.cos (Real.pi * longestChord L) ≤ ‖(z : ℂ)‖ := by
    have hst : chordLength s t ≤ longestChord L := le_csSup hA_bdd ⟨s, t, hsub, rfl⟩
    have hst0 := chordLength_nonneg s t
    calc
      Real.cos (Real.pi * longestChord L) ≤ Real.cos (Real.pi * chordLength s t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hst0) hπΛπ
          (mul_le_mul_of_nonneg_left hst Real.pi_pos.le)
      _ = ‖(1 / 2 : ℝ) • ((boundaryPoint s : ℂ) + (boundaryPoint t : ℂ))‖ :=
        (norm_chordMidpoint s t).symm
      _ ≤ ‖(z : ℂ)‖ := norm_midpoint_le_of_mem_segment (BrownianAux.norm_boundaryPoint s)
        (BrownianAux.norm_boundaryPoint t) hz
  have hclosed : IsClosed {z : ClosedDisk | Real.cos (Real.pi * longestChord L) ≤ ‖(z : ℂ)‖} :=
    isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  have hU_closed : U ⊆ {z : ClosedDisk | Real.cos (Real.pi * longestChord L) ≤ ‖(z : ℂ)‖} := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hz
    exact hcos_mem (hU_sub p hp) hzp
  have hcos_L (z : ClosedDisk) (hz : z ∈ (L : Set ClosedDisk)) :
      Real.cos (Real.pi * longestChord L) ≤ ‖(z : ℂ)‖ := by
    apply closure_minimal hU_closed hclosed
    exact hE ▸ hz
  have hupper : longestChord L ≤ Real.arccos (Metric.infDist 0 (L : Set ClosedDisk)) / Real.pi := by
    apply csSup_le hA_nonempty
    intro x hx
    obtain ⟨s, t, hsub, rfl⟩ := hx
    have hz : (⟨midpoint ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ),
        (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint s).2 (boundaryPoint t).2
          (midpoint_mem_segment (𝕜 := ℝ) (boundaryPoint s : ℂ) (boundaryPoint t : ℂ))⟩ :
          ClosedDisk) ∈ (L : Set ClosedDisk) := hsub (chordMidpoint_mem s t)
    have hi : Metric.infDist 0 (L : Set ClosedDisk) ≤ Real.cos (Real.pi * chordLength s t) := by
      calc
        Metric.infDist 0 (L : Set ClosedDisk) ≤ dist 0 _ := Metric.infDist_le_dist_of_mem hz
        _ = ‖(1 / 2 : ℝ) • ((boundaryPoint s : ℂ) + (boundaryPoint t : ℂ))‖ := by
          rw [closedDisk_zero_dist]
          simp only [average_eq_midpoint']
        _ = Real.cos (Real.pi * chordLength s t) := norm_chordMidpoint s t
    apply (le_div_iff₀ Real.pi_pos).mpr
    have ha := Real.arccos_le_arccos hi
    rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le (chordLength_nonneg s t))
      (by nlinarith [Real.pi_pos, chordLength_le_half s t])] at ha
    simpa [mul_comm] using ha
  have hlower : Real.arccos (Metric.infDist 0 (L : Set ClosedDisk)) / Real.pi ≤ longestChord L := by
    obtain ⟨z, hzL, hzdist⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty 0
    have hcosinf : Real.cos (Real.pi * longestChord L) ≤ Metric.infDist 0 (L : Set ClosedDisk) := by
      rw [hzdist, closedDisk_zero_dist]
      exact hcos_L z hzL
    apply (div_le_iff₀ Real.pi_pos).mpr
    have ha := Real.arccos_le_arccos hcosinf
    rw [Real.arccos_cos hπΛ0 hπΛπ] at ha
    simpa [mul_comm] using ha
  exact le_antisymm hupper hlower

/-- A globally continuous representative of `longestChord` on geodesic laminations. -/
@[expose] public noncomputable def longestChordContinuousMap : C(NonemptyCompacts ClosedDisk, ℝ) :=
  ⟨fun L => Real.arccos (Metric.infDist 0 (L : Set ClosedDisk)) / Real.pi,
    (Real.continuous_arccos.comp (NonemptyCompacts.lipschitz_infDist_const 0).continuous).div_const _⟩

@[simp] public theorem longestChordContinuousMap_apply (L : NonemptyCompacts ClosedDisk) :
    longestChordContinuousMap L = Real.arccos (Metric.infDist 0 (L : Set ClosedDisk)) / Real.pi := rfl

/-- The continuous representative agrees with `longestChord` on every geodesic lamination. -/
public theorem longestChordContinuousMap_eq {L : NonemptyCompacts ClosedDisk}
    (hL : IsGeodesicLamination L) : longestChordContinuousMap L = longestChord L :=
  (longestChord_eq_arccos_infDist hL).symm

/-- `longestChord` is continuous on the closed universe of geodesic laminations. -/
public theorem continuousOn_longestChord :
    ContinuousOn longestChord {L : NonemptyCompacts ClosedDisk | IsGeodesicLamination L} :=
  longestChordContinuousMap.continuous.continuousOn.congr fun _ hL => longestChord_eq_arccos_infDist hL

/-- Uniform triangulations are almost surely geodesic laminations. -/
public theorem ae_isGeodesicLamination_uniformTriangulationLaw {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    ∀ᵐ L ∂(uniformTriangulationLaw α), IsGeodesicLamination L := by
  classical
  by_cases hα2 : α < 2
  · rw [uniformTriangulationLaw, ite_eq_left hα2]
    filter_upwards [ae_uniformStableTriangulationLaw_maximal ⟨hα.1, hα2⟩] with L hL
    obtain ⟨Z, ℓ, _, hgeo, _⟩ := hL
    exact hgeo
  · rw [uniformTriangulationLaw, ite_eq_right hα2]
    filter_upwards [ae_brownianTriangulationLaw_good] with L hL
    obtain ⟨f, _, _, _, _, hgeo, _⟩ := hL
    exact hgeo

/-- Push forward convergence of embedded trees to convergence of their longest chords. -/
public theorem corollary1_2_of (w : ℕ → ℝ≥0) {Q : Measure (NonemptyCompacts ClosedDisk)}
    (hQ : ∀ᵐ L ∂Q, IsGeodesicLamination L)
    (hconv : ConvergesInLaw (fun n => (simplyGeneratedLaw w n).map noncrossingTreeCompacts)
      (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0) Q) :
    ConvergesInLaw (fun n => (simplyGeneratedLaw w n).map treeLongestChord)
      (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0) (Q.map longestChord) := by
  have hGmeas : Measurable (longestChordContinuousMap : NonemptyCompacts ClosedDisk → ℝ) :=
    longestChordContinuousMap.continuous.measurable
  have hconvG : ConvergesInLaw
      (fun n => ((simplyGeneratedLaw w n).map noncrossingTreeCompacts).map longestChordContinuousMap)
      (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0) (Q.map longestChordContinuousMap) := by
    intro f
    have hf := hconv (f.compContinuous longestChordContinuousMap)
    simpa only [integral_map hGmeas.aemeasurable f.continuous.aestronglyMeasurable,
      BoundedContinuousFunction.coe_compContinuous, Function.comp_apply] using hf
  have hQmap : Q.map longestChordContinuousMap = Q.map longestChord :=
    Measure.map_congr (hQ.mono fun _ hL => longestChordContinuousMap_eq hL)
  have hsource (n : ℕ) (hn : 2 ≤ n) :
      ((simplyGeneratedLaw w n).map noncrossingTreeCompacts).map longestChordContinuousMap =
        (simplyGeneratedLaw w n).map treeLongestChord := by
    rw [Measure.map_map hGmeas measurable_from_top]
    apply Measure.map_congr
    filter_upwards [] with θ
    have hgeo : IsGeodesicLamination (noncrossingTreeCompacts θ) :=
      isGeodesicLamination_codedCompactsOfRelation (nonCrossingFamily_noncrossingTreeChordRelation θ)
    exact (longestChordContinuousMap_eq hgeo).trans (longestChord_noncrossingTreeCompacts hn θ)
  have hp : ∀ᶠ n in along (fun n => 2 ≤ n ∧ partitionSum w n ≠ 0),
      2 ≤ n ∧ partitionSum w n ≠ 0 := by
    exact mem_inf_of_right (mem_principal_self _)
  rw [← hQmap]
  intro f
  refine Tendsto.congr' ?_ (hconvG f)
  filter_upwards [hp] with n hn
  rw [hsource n hn.1]


end TriangulatingStableLaminations.Proofs
