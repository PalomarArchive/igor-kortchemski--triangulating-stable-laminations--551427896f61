/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.CodingPath
import BGW.Laminations.ChordCrossing
import BGW.Laminations.StableDimensionAuxCover
import BGW.Laminations.StableHeightChordRelationAux
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Auxiliary arguments for Remarks 3.2 and 3.3
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations
open BGW.Laminations.StableLaminationDimension
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs.CodingAux

open TriangulatingStableLaminations

set_option autoImplicit false

/-- A disk subset of Hausdorff dimension below two has empty relative interior. -/
theorem interior_eq_empty_of_dimH_lt_two {S : Set ClosedDisk} (hS : dimH S < 2) :
    interior S = ∅ := by
  let B : Set ClosedDisk := (Subtype.val : ClosedDisk → ℂ) ⁻¹' Metric.ball 0 1
  have hdense : Dense B := by
    intro z
    rw [closure_subtype]
    have hB : (Subtype.val : ClosedDisk → ℂ) '' B = Metric.ball 0 1 := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe]
      exact inter_eq_left.mpr Metric.ball_subset_closedBall
    rw [hB, closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact z.2
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨w, hwB, hwS⟩ := hdense.exists_mem_open isOpen_interior ⟨z, hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hwS)
  have hw : (w : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hwB
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw)
  have hsub : Metric.ball (w : ℂ) (min ε δ) ⊆ (Subtype.val : ClosedDisk → ℂ) '' S := by
    intro y hy
    rw [Metric.mem_ball, lt_min_iff] at hy
    have hnorm : y ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall
      (hδB (Metric.mem_ball.mpr hy.2))
    exact ⟨⟨y, hnorm⟩, hball (Metric.mem_ball.mpr hy.1), rfl⟩
  have hle := dimH_mono hsub
  rw [Real.dimH_of_mem_nhds (Metric.ball_mem_nhds _ (lt_min hε hδ)),
    Complex.finrank_real_complex, isometry_subtype_coe.dimH_image] at hle
  exact hS.not_ge (by simpa using hle)

/-- Multiplying by the sign of `x` turns `y` into `|y|` when `x * y` is nonnegative. -/
theorem signed_eq_abs_of_mul_nonneg {x y : ℝ} (hx : x ≠ 0) (h : 0 ≤ x * y) :
    (if 0 ≤ x then 1 else -1) * y = |y| := by
  by_cases hp : 0 ≤ x
  · have hpos : 0 < x := lt_of_le_of_ne hp hx.symm
    have hy : 0 ≤ y := nonneg_of_mul_nonneg_right h hpos
    simp [hp, abs_of_nonneg hy]
  · have hneg : x < 0 := lt_of_not_ge hp
    have hy : y ≤ 0 := by
      by_contra! hy
      exact (mul_neg_of_neg_of_pos hneg hy).not_ge h
    simp [hp, abs_of_nonpos hy]

/-- At a crossing, a complementary component close to the crossing point would have to
reach the circle while staying on the same side of both chords. -/
theorem compatible_of_contained_chord_of_diagonal {K : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ K) (hK : IsCompact (codedSet K))
    (hnc : NonCrossingFamily K) (hempty : interior (codedSet K) = ∅)
    (p : unitInterval × unitInterval) (hp : chord p.1 p.2 ⊆ codedSet K) :
    ∀ q ∈ K, NonCrossingPair p q := by
  intro q hq
  by_cases hpne : boundaryPoint p.1 = boundaryPoint p.2
  · exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq hpne _
  by_cases hqne : boundaryPoint q.1 = boundaryPoint q.2
  · exact (BrownianAux.nonCrossingPair_of_boundaryPoint_eq hqne _).symm
  by_contra hcross
  obtain ⟨z, hzp, hzq⟩ := Set.not_disjoint_iff.mp (fun h => hcross (Or.inr h))
  let B := Metric.sphere (0 : ℂ) 1
  let F (x : ℂ) := |chordSide p x| + |chordSide q x|
  have hF : Continuous F := (continuous_chordSide p).abs.add (continuous_chordSide q).abs
  have hB : B.Nonempty := ⟨1, by simp [B]⟩
  obtain ⟨x, hxB, hx⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hB hF.continuousOn
  have hpos : 0 < F x := by
    by_contra! hx0
    have hxp : chordSide p x = 0 := abs_eq_zero.mp
      (le_antisymm (by dsimp [F] at hx0; linarith [abs_nonneg (chordSide q x)]) (abs_nonneg _))
    have hxq : chordSide q x = 0 := abs_eq_zero.mp
      (le_antisymm (by dsimp [F] at hx0; linarith [abs_nonneg (chordSide p x)]) (abs_nonneg _))
    let w : ClosedDisk := ⟨x, Metric.sphere_subset_closedBall hxB⟩
    have hwp := (chordSide_eq_zero_iff hpne w).mp hxp
    have hnorm : ‖x‖ = 1 := by simpa [B, Metric.mem_sphere, dist_zero_right] using hxB
    have he := BrownianAux.endpoint_mem_segment_of_norm_one
      (BrownianAux.norm_boundaryPoint p.1) (BrownianAux.norm_boundaryPoint p.2) hnorm hwp
    apply hcross ((nonCrossingPair_iff_chordSide hqne).2 ?_)
    rcases he with he | he
    · rw [← he, hxq, zero_mul]
    · rw [← he, hxq, mul_zero]
  let V : Set ClosedDisk := {w | F w < F x}
  have hV : IsOpen V := isOpen_lt (hF.comp continuous_subtype_val) continuous_const
  have hzV : z ∈ V := by
    dsimp [V, F]
    rw [(chordSide_eq_zero_iff hpne _).2 (openSegment_subset_segment ℝ _ _ hzp),
      (chordSide_eq_zero_iff hqne _).2 (openSegment_subset_segment ℝ _ _ hzq)]
    simpa using hpos
  obtain ⟨w, hw, hwV⟩ :=
    (interior_eq_empty_iff_dense_compl.mp hempty).exists_mem_open hV ⟨z, hzV⟩
  have hqsub : chord q.1 q.2 ⊆ codedSet K :=
    fun _ hz => Or.inr (mem_iUnion₂.mpr ⟨q, hq, hz⟩)
  have hpw : chordSide p w ≠ 0 := fun he => hw (hp ((chordSide_eq_zero_iff hpne _).mp he))
  have hqw : chordSide q w ≠ 0 := fun he => hw (hqsub ((chordSide_eq_zero_iff hqne _).mp he))
  let σ : ℝ := if 0 ≤ chordSide p w then 1 else -1
  let τ : ℝ := if 0 ≤ chordSide q w then 1 else -1
  let G (y : ℂ) := σ * chordSide p y + τ * chordSide q y
  have hG : Continuous G :=
    (continuous_const.mul (continuous_chordSide p)).add
      (continuous_const.mul (continuous_chordSide q))
  let S : Set ℂ := {y | F x ≤ G y}
  have hS : Convex ℝ S := by
    apply convex_iff_segment_subset.mpr
    intro y hy v hv a ha
    rw [segment_eq_image_lineMap] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    change F x ≤ G y at hy
    change F x ≤ G v at hv
    have h : G (AffineMap.lineMap y v t) = (1 - t) * G y + t * G v := by
      dsimp [G]
      rw [chordSide_lineMap, chordSide_lineMap]
      ring
    change F x ≤ G (AffineMap.lineMap y v t)
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hv ht.1]
  let U := closure (connectedComponentIn (codedSet K)ᶜ w)
  let C := (Subtype.val : ClosedDisk → ℂ) '' U
  have hGF (v : ClosedDisk) (hv : v ∈ U) : G v = F v := by
    dsimp only [G, F, σ, τ]
    rw [signed_eq_abs_of_mul_nonneg hpw
        (mul_chordSide_nonneg_of_mem_closure_component hw hv hp hpne),
      signed_eq_abs_of_mul_nonneg hqw
        (mul_chordSide_nonneg_of_mem_closure_component hw hv hqsub hqne)]
  have hCS : C ∩ B ⊆ S := by
    rintro y ⟨⟨v, hv, rfl⟩, hy⟩
    change F x ≤ G v
    rw [hGF v hv]
    exact (isMinOn_iff.mp hx) _ hy
  have hwC : (w : ℂ) ∈ C := ⟨w, subset_closure (mem_connectedComponentIn hw), rfl⟩
  have hCc : C ⊆ S := by
    have hHull : closure (convexHull ℝ (C ∩ B)) = C :=
      geomComponent_closure_eq_convexHull hdiag hK.isClosed hnc hw
    exact hHull.symm.le.trans
      (closure_minimal (convexHull_min hCS hS) (isClosed_le continuous_const hG))
  have hle : F x ≤ G w := hCc hwC
  rw [hGF w (subset_closure (mem_connectedComponentIn hw))] at hle
  exact (show F w < F x from hwV).not_ge hle


/-- The raw chord union of a relation containing the diagonal is its coded set. -/
theorem chordUnion_eq_codedSet {K : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ K) : chordUnion K = codedSet K := by
  ext z
  rw [StableLaminationDimension.mem_codedSet_iff hdiag]
  simp only [chordUnion, Set.mem_iUnion]
  constructor <;> rintro ⟨p, hp, hz⟩ <;> exact ⟨p, hp, hz⟩

/-- A nondegenerate chord contained in a compact noncrossing coded union is represented in the
relation. -/
theorem exists_relation_chord {K : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ K) (hnc : NonCrossingFamily K)
    {L : Set ClosedDisk} (hL : L = chordUnion K) (hLclosed : IsClosed L)
    (hempty : interior L = ∅) {a b : unitInterval} (hne : boundaryPoint a ≠ boundaryPoint b)
    (hp : chord a b ⊆ L) :
    ∃ q ∈ K, chord a b = chord q.1 q.2 := by
  have hcoded : L = codedSet K := hL.trans (chordUnion_eq_codedSet hdiag)
  have hcompact : IsCompact (codedSet K) := by
    rw [← hcoded]
    exact hLclosed.isCompact
  rw [hcoded] at hempty hp
  have hcompat := compatible_of_contained_chord_of_diagonal hdiag hcompact hnc
    hempty (a, b) hp
  obtain ⟨w, hw⟩ := StableLaminationDimension.exists_mem_openChord a b
  exact StableLaminationDimension.compatibleChord_eq_of_mem hdiag hne hcompat hw
    (hp (openSegment_subset_segment ℝ _ _ hw))

open BGW.Laminations.StableHeightChordRelationAux

private theorem continuous_values_eq {f : C(unitInterval, ℝ)} {a b : unitInterval}
    (hp : (a, b) ∈ continuousChordRelation f) : f a = f b := by
  rcases le_total a b with h | h
  · simpa [min_eq_left h, max_eq_right h] using hp.1
  · simpa [min_eq_right h, max_eq_left h] using hp.1.symm

/-- Membership in the selected continuous chord relation is symmetric. -/
theorem curienLeGallRelation_symm (f : C(unitInterval, ℝ)) {a b : unitInterval} :
    (a, b) ∈ curienLeGallRelation f ↔ (b, a) ∈ curienLeGallRelation f := by
  have forward {a b : unitInterval} (h : (a, b) ∈ curienLeGallRelation f) :
      (b, a) ∈ curienLeGallRelation f := by
    refine ⟨(continuousChordRelation_symm f).mp h.1, ?_⟩
    change (∀ r, min b a < r → r < max b a → f b < f r) ∨
      (∀ r, (b, r) ∈ continuousChordRelation f → min b a ≤ r ∧ r ≤ max b a)
    rcases h.2 with hstrict | hext
    · change ∀ r, min a b < r → r < max a b → f a < f r at hstrict
      left
      intro r h₁ h₂
      have heq := continuous_values_eq h.1
      rw [← heq]
      exact hstrict r (by simpa only [min_comm] using h₁)
        (by simpa only [max_comm] using h₂)
    · change ∀ r, (a, r) ∈ continuousChordRelation f → min a b ≤ r ∧ r ≤ max a b at hext
      right
      intro r hbr
      have hr := hext r (continuousChordRelation_trans f h.1 hbr)
      simpa only [min_comm, max_comm] using hr
  exact ⟨forward, forward⟩

private theorem false_of_alternating {f : C(unitInterval, ℝ)} {a b c d : unitInterval}
    (hp : (a, b) ∈ curienLeGallRelation f) (hq : (c, d) ∈ curienLeGallRelation f)
    (hac : a < c) (hcb : c < b) (hbd : b < d) : False := by
  have hab : a ≤ b := (hac.trans hcb).le
  have hcd : c ≤ d := (hcb.trans hbd).le
  have hab₁ := continuous_values_eq hp.1
  have h₁ : f a ≤ f c := height_le_of_mem_continuousChordRelation f hab hp.1 ⟨hac.le, hcb.le⟩
  have h₂ : f c ≤ f b := height_le_of_mem_continuousChordRelation f hcd hq.1 ⟨hcb.le, hbd.le⟩
  have hAC : f a = f c := le_antisymm h₁ (hab₁ ▸ h₂)
  have hacrel : (a, c) ∈ continuousChordRelation f :=
    mem_continuousChordRelation_of_le f hac.le hAC fun r hr =>
      height_le_of_mem_continuousChordRelation f hab hp.1 ⟨hr.1, hr.2.trans hcb.le⟩
  have hadrel : (a, d) ∈ continuousChordRelation f :=
    continuousChordRelation_trans f hacrel hq.1
  rcases hp.2 with hstrict | hext
  · have hlt := hstrict c (by simpa [min_eq_left hab, max_eq_right hab] using hac)
      (by simpa [min_eq_left hab, max_eq_right hab] using hcb)
    rw [hAC] at hlt
    exact (lt_irrefl _ hlt)
  · have hd := (hext d hadrel).2
    exact hbd.not_ge (by simpa only [min_eq_left hab, max_eq_right hab] using hd)

private theorem nonCrossingPair_of_lt {f : C(unitInterval, ℝ)} {a b c d : unitInterval}
    (hab : a < b) (hcd : c < d)
    (hp : (a, b) ∈ curienLeGallRelation f) (hq : (c, d) ∈ curienLeGallRelation f) :
    NonCrossingPair (a, b) (c, d) := by
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have hd1 : (d : ℝ) ≤ 1 := d.2.2
  have hc0 : (0 : ℝ) ≤ c := c.2.1
  by_cases hba : (b : ℝ) - a = 1
  · exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq
      (BrownianAux.boundaryPoint_eq_of_sub_eq_one hba) _
  by_cases hdc : (d : ℝ) - c = 1
  · exact BrownianAux.nonCrossingPair_comm
      (BrownianAux.nonCrossingPair_of_boundaryPoint_eq
        (BrownianAux.boundaryPoint_eq_of_sub_eq_one hdc) _)
  have hba' : (b : ℝ) - a < 1 := lt_of_le_of_ne (by linarith) hba
  have hdc' : (d : ℝ) - c < 1 := lt_of_le_of_ne (by linarith) hdc
  by_cases heq : chord a b = chord c d
  · exact Or.inl heq
  refine Or.inr (Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_)
  rcases BrownianAux.chord_eq_or_alternating_of_mem_openChord hab hba' hcd hdc' hz₁ hz₂ with
    h | h | h
  · exact heq h
  · exact false_of_alternating hp hq h.1 h.2.1 h.2.2
  · exact false_of_alternating hq hp h.1 h.2.1 h.2.2

/-- The Curien--Le Gall selected chords are noncrossing without any local-minimum hypothesis. -/
theorem nonCrossingFamily_curienLeGallRelation (f : C(unitInterval, ℝ)) :
    NonCrossingFamily (curienLeGallRelation f) := by
  have key : ∀ a b : unitInterval, a < b → (a, b) ∈ curienLeGallRelation f →
      ∀ q ∈ curienLeGallRelation f, NonCrossingPair (a, b) q := by
    rintro a b hab hp ⟨c, d⟩ hq
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact nonCrossingPair_of_lt hab hcd hp hq
    · exact BrownianAux.nonCrossingPair_comm (BrownianAux.nonCrossingPair_of_boundaryPoint_eq rfl _)
    · exact BrownianAux.nonCrossingPair_swap_right
        (nonCrossingPair_of_lt hab hdc hp ((curienLeGallRelation_symm f).mp hq))
  rintro ⟨a, b⟩ hp q hq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact key a b hab hp q hq
  · exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq rfl q
  · exact BrownianAux.nonCrossingPair_swap_left
      (key b a hba ((curienLeGallRelation_symm f).mp hp) q hq)


private theorem not_three_right {f : C(unitInterval, ℝ)} {s a b c : unitInterval}
    (hsa : s < a) (hab : a < b) (hbc : b < c)
    (ha : (s, a) ∈ curienLeGallRelation f) (hb : (s, b) ∈ curienLeGallRelation f)
    (hc : (s, c) ∈ curienLeGallRelation f) : False := by
  have hsb : s ≤ b := (hsa.trans hab).le
  have hsel := hb.2
  change (∀ r, min s b < r → r < max s b → f s < f r) ∨
    (∀ r, (s, r) ∈ continuousChordRelation f → min s b ≤ r ∧ r ≤ max s b) at hsel
  rcases hsel with hstrict | hext
  · have hlt := hstrict a (by simpa only [min_eq_left hsb] using hsa)
      (by simpa only [max_eq_right hsb] using hab)
    have heq := continuous_values_eq ha.1
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · have hc' := hext c hc.1
    have hle : c ≤ b := by
      simpa only [min_eq_left hsb, max_eq_right hsb] using hc'.2
    exact hbc.not_ge hle

private theorem not_three_left {f : C(unitInterval, ℝ)} {s a b c : unitInterval}
    (hab : a < b) (hbc : b < c) (hcs : c < s)
    (ha : (s, a) ∈ curienLeGallRelation f) (hb : (s, b) ∈ curienLeGallRelation f)
    (hc : (s, c) ∈ curienLeGallRelation f) : False := by
  have hbs : b ≤ s := (hbc.trans hcs).le
  have hsel := hb.2
  change (∀ r, min s b < r → r < max s b → f s < f r) ∨
    (∀ r, (s, r) ∈ continuousChordRelation f → min s b ≤ r ∧ r ≤ max s b) at hsel
  rcases hsel with hstrict | hext
  · have hlt := hstrict c (by simpa only [min_eq_right hbs] using hbc)
      (by simpa only [max_eq_left hbs] using hcs)
    have heq := continuous_values_eq hc.1
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · have ha' := hext a ha.1
    have hle : b ≤ a := by
      simpa only [min_eq_right hbs, max_eq_left hbs] using ha'.1
    exact hab.not_ge hle

private theorem six_orders {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨
      (b < c ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by
  rcases lt_trichotomy a b with hab' | heq | hab'
  · rcases lt_trichotomy a c with hac' | heq | hac'
    · rcases lt_trichotomy b c with hbc' | heq | hbc'
      · exact Or.inl ⟨hab', hbc'⟩
      · exact (hbc heq).elim
      · exact Or.inr (Or.inl ⟨hac', hbc'⟩)
    · exact (hac heq).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hac', hab'⟩))))
  · exact (hab heq).elim
  · rcases lt_trichotomy a c with hac' | heq | hac'
    · exact Or.inr (Or.inr (Or.inl ⟨hab', hac'⟩))
    · exact (hac heq).elim
    · rcases lt_trichotomy b c with hbc' | heq | hbc'
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc', hac'⟩)))
      · exact (hbc heq).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbc', hab'⟩))))

/-- There are only finitely many selected continuous chords starting at any given time. -/
theorem curienPartners_finite (f : C(unitInterval, ℝ)) (s : unitInterval) :
    {t | (s, t) ∈ curienLeGallRelation f}.Finite := by
  let L := {t : unitInterval | t < s ∧ (s, t) ∈ curienLeGallRelation f}
  let R := {t : unitInterval | s < t ∧ (s, t) ∈ curienLeGallRelation f}
  have hL : L.Finite := by
    by_contra hfin
    have hInf : L.Infinite := hfin
    obtain ⟨t, hts, hcard⟩ := hInf.exists_subset_card_eq 3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have ha := hts (show a ∈ ({a, b, c} : Finset unitInterval) by simp)
    have hb := hts (show b ∈ ({a, b, c} : Finset unitInterval) by simp)
    have hc := hts (show c ∈ ({a, b, c} : Finset unitInterval) by simp)
    rcases six_orders hab hac hbc with h | h | h | h | h | h
    · exact not_three_left h.1 h.2 hc.1 ha.2 hb.2 hc.2
    · exact not_three_left h.1 h.2 hb.1 ha.2 hc.2 hb.2
    · exact not_three_left h.1 h.2 hc.1 hb.2 ha.2 hc.2
    · exact not_three_left h.1 h.2 ha.1 hb.2 hc.2 ha.2
    · exact not_three_left h.1 h.2 hb.1 hc.2 ha.2 hb.2
    · exact not_three_left h.1 h.2 ha.1 hc.2 hb.2 ha.2
  have hR : R.Finite := by
    by_contra hfin
    have hInf : R.Infinite := hfin
    obtain ⟨t, hts, hcard⟩ := hInf.exists_subset_card_eq 3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have ha := hts (show a ∈ ({a, b, c} : Finset unitInterval) by simp)
    have hb := hts (show b ∈ ({a, b, c} : Finset unitInterval) by simp)
    have hc := hts (show c ∈ ({a, b, c} : Finset unitInterval) by simp)
    rcases six_orders hab hac hbc with h | h | h | h | h | h
    · exact not_three_right ha.1 h.1 h.2 ha.2 hb.2 hc.2
    · exact not_three_right ha.1 h.1 h.2 ha.2 hc.2 hb.2
    · exact not_three_right hb.1 h.1 h.2 hb.2 ha.2 hc.2
    · exact not_three_right hb.1 h.1 h.2 hb.2 hc.2 ha.2
    · exact not_three_right hc.1 h.1 h.2 hc.2 ha.2 hb.2
    · exact not_three_right hc.1 h.1 h.2 hc.2 hb.2 ha.2
  refine ((hL.union hR).union (finite_singleton s)).subset ?_
  intro t ht
  rcases lt_trichotomy t s with hts | rfl | hst
  · exact Or.inl (Or.inl ⟨hts, ht⟩)
  · exact Or.inr rfl
  · exact Or.inl (Or.inr ⟨hst, ht⟩)

private theorem firstReturn_left_unique_of_lt {Z : D 1 ℝ} (hZ : IsCodingPath Z)
    {s t u : unitInterval} (htu : t < u)
    (ht : IsFirstReturn Z t s) (hu : IsFirstReturn Z u s) : False := by
  have ht' := (isFirstReturn_iff Z hZ.jump_nonneg).mp ht
  have hu' := (isFirstReturn_iff Z hZ.jump_nonneg).mp hu
  have he : Function.leftLim Z t = Function.leftLim Z u := ht'.2.1.symm.trans hu'.2.1
  have hgt : Function.leftLim Z t < Z u := ht'.2.2 u ⟨htu, hu'.1⟩
  rw [he] at hgt
  have hjump : 0 < Z u - Function.leftLim Z u := sub_pos.mpr hgt
  have hu0 : 0 < u := bot_le.trans_lt htu
  have hu1 : u < 1 := hu'.1.trans_le le_top
  have hreal : (u : ℝ) - ((u : ℝ) - (t : ℝ)) = (t : ℝ) := by ring
  have hdrop := hZ.h3 u hu0 hu1 hjump ((u : ℝ) - (t : ℝ)) (sub_pos.mpr htu)
    (sub_le_self _ t.2.1)
  have hne : {r : unitInterval | (r : ℝ) ∈ Icc ((u : ℝ) - ((u : ℝ) - (t : ℝ))) u}.Nonempty := by
    refine ⟨t, ?_⟩
    rw [hreal]
    exact ⟨le_rfl, by exact_mod_cast htu.le⟩
  obtain ⟨r, hr, hZr⟩ := exists_cadlagWindow_value_lt Z hne hdrop
  rw [hreal] at hr
  have htr : t ≤ r := by exact_mod_cast hr.1
  have hru : r ≤ u := by exact_mod_cast hr.2
  rw [← he] at hZr
  by_cases hrt : r = t
  · subst r
    exact (not_lt_of_ge (hZ.jump_nonneg t)) hZr
  · have htr' : t < r := lt_of_le_of_ne htr (Ne.symm hrt)
    exact (not_lt_of_gt (ht'.2.2 r ⟨htr', hru.trans_lt hu'.1⟩)) hZr

/-- Two first returns ending at the same time have the same starting time. -/
theorem firstReturn_left_unique {Z : D 1 ℝ} (hZ : IsCodingPath Z) {s t u : unitInterval}
    (ht : IsFirstReturn Z t s) (hu : IsFirstReturn Z u s) : t = u := by
  rcases lt_trichotomy t u with htu | heq | hut
  · exact (firstReturn_left_unique_of_lt hZ htu ht hu).elim
  · exact heq
  · exact (firstReturn_left_unique_of_lt hZ hut hu ht).elim

/-- Two first returns starting at the same time have the same ending time. -/
theorem firstReturn_right_unique {Z : D 1 ℝ} {s t u : unitInterval}
    (ht : IsFirstReturn Z s t) (hu : IsFirstReturn Z s u) : t = u := by
  apply Subtype.ext
  exact ht.2.trans hu.2.symm

/-- There are at most two ordered first returns incident to a fixed time, one on each side. -/
theorem firstReturnPartners_finite {Z : D 1 ℝ} (hZ : IsCodingPath Z) (s : unitInterval) :
    {t | IsFirstReturn Z s t ∨ IsFirstReturn Z t s}.Finite := by
  have hout : {t : unitInterval | IsFirstReturn Z s t}.Subsingleton :=
    fun _ ha _ hb => firstReturn_right_unique ha hb
  have hin : {t : unitInterval | IsFirstReturn Z t s}.Subsingleton :=
    fun _ ha _ hb => firstReturn_left_unique hZ ha hb
  exact (hout.finite.union hin.finite).subset fun t ht => ht



private theorem image_chord (a b : unitInterval) :
    (Subtype.val : ClosedDisk → ℂ) '' chord a b =
      segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    have hz' := (convex_closedBall (0 : ℂ) 1).segment_subset
      (boundaryPoint a).property (boundaryPoint b).property hz
    exact ⟨⟨z, hz'⟩, hz, rfl⟩

private theorem dimH_chord_le_one (a b : unitInterval) : dimH (chord a b) ≤ 1 := by
  rw [← isometry_subtype_coe.dimH_image, image_chord]
  by_cases h : (boundaryPoint a : ℂ) = (boundaryPoint b : ℂ)
  · simp [h]
  · rw [Real.dimH_segment h]

private theorem dimH_square_lt_two : dimH squareLamination < 2 := by
  have h01 := dimH_chord_le_one (quarter 0) (quarter 1)
  have h12 := dimH_chord_le_one (quarter 1) (quarter 2)
  have h23 := dimH_chord_le_one (quarter 2) (quarter 3)
  have h34 := dimH_chord_le_one (quarter 3) (quarter 4)
  have h20 := dimH_chord_le_one (quarter 2) (quarter 0)
  rw [squareLamination, dimH_union, dimH_union, dimH_union, dimH_union]
  exact (max_le (max_le (max_le (max_le h01 h12) h23) h34) h20).trans_lt (by norm_num)

private theorem dimH_circle_lt_two : dimH (range boundaryPoint) < 2 := by
  rw [← image_univ, BGW.Laminations.StableLaminationDimension.dimH_boundaryPoint_image,
    ← isometry_subtype_coe.dimH_image]
  exact (dimH_mono (subset_univ _)).trans_lt (by rw [Real.dimH_univ]; norm_num)

/-- The square with its diagonal has empty interior, with or without the circle. -/
theorem interior_square_circle (withCircle : Bool) :
    interior (if withCircle then squareLamination ∪ range boundaryPoint else squareLamination) = ∅ := by
  apply interior_eq_empty_of_dimH_lt_two
  cases withCircle
  · simpa using dimH_square_lt_two
  · simp only [↓reduceIte]
    rw [dimH_union]
    exact max_lt dimH_square_lt_two dimH_circle_lt_two

private theorem isClosed_square : IsClosed squareLamination := by
  exact (((((isCompact_chord _ _).union (isCompact_chord _ _)).union
    (isCompact_chord _ _)).union (isCompact_chord _ _)).union
    (isCompact_chord _ _)).isClosed

/-- The unit circle is compact. -/
theorem isCompact_circle : IsCompact (range boundaryPoint) := by
  apply isCompact_range
  unfold boundaryPoint
  fun_prop

private theorem q01 : quarter 0 < quarter 1 := by
  apply Subtype.mk_lt_mk.mpr
  norm_num [quarter]
private theorem q12 : quarter 1 < quarter 2 := by
  apply Subtype.mk_lt_mk.mpr
  norm_num [quarter]
private theorem q23 : quarter 2 < quarter 3 := by
  apply Subtype.mk_lt_mk.mpr
  norm_num [quarter]
private theorem q1i : 0 < quarter 1 ∧ quarter 1 < 1 := by
  exact ⟨bot_le.trans_lt q01, (q12.trans q23).trans_le le_top⟩
private theorem q2i : 0 < quarter 2 ∧ quarter 2 < 1 := by
  exact ⟨bot_le.trans_lt (q01.trans q12), q23.trans_le le_top⟩
private theorem q3i : 0 < quarter 3 ∧ quarter 3 < 1 := by
  refine ⟨bot_le.trans_lt (q01.trans (q12.trans q23)), ?_⟩
  apply Subtype.mk_lt_mk.mpr
  norm_num [quarter]

private theorem boundary_ne_of_interior_ne {a b : unitInterval} (ha : 0 < a ∧ a < 1)
    (hne : a ≠ b) : boundaryPoint a ≠ boundaryPoint b :=
  fun h => hne (StableLaminationDimension.boundaryPoint_interior_inj ha h)

private theorem chord01_sub : chord (quarter 0) (quarter 1) ⊆ squareLamination :=
  fun _ hz => Or.inl (Or.inl (Or.inl (Or.inl hz)))
private theorem chord12_sub : chord (quarter 1) (quarter 2) ⊆ squareLamination :=
  fun _ hz => Or.inl (Or.inl (Or.inl (Or.inr hz)))
private theorem chord23_sub : chord (quarter 2) (quarter 3) ⊆ squareLamination :=
  fun _ hz => Or.inl (Or.inl (Or.inr hz))
private theorem chord20_sub : chord (quarter 2) (quarter 0) ⊆ squareLamination :=
  fun _ hz => Or.inr hz

private theorem not_left_outer_curien {f : C(unitInterval, ℝ)} {s t u w : unitInterval}
    (hst : t < s) (hsu : s < u) (hwt : w < t)
    (ht : (s, t) ∈ curienLeGallRelation f) (hu : (s, u) ∈ curienLeGallRelation f)
    (hw : (s, w) ∈ curienLeGallRelation f) : False := by
  have hws : w ≤ s := (hwt.trans hst).le
  have hsel := hw.2
  change (∀ r, min s w < r → r < max s w → f s < f r) ∨
    (∀ r, (s, r) ∈ continuousChordRelation f → min s w ≤ r ∧ r ≤ max s w) at hsel
  rcases hsel with hstrict | hext
  · have hlt := hstrict t (by simpa only [min_eq_right hws] using hwt)
      (by simpa only [max_eq_left hws] using hst)
    have heq := continuous_values_eq ht.1
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · have hu' := hext u hu.1
    have hle : u ≤ s := by simpa only [min_eq_right hws, max_eq_left hws] using hu'.2
    exact hsu.not_ge hle

private theorem not_right_outer_curien {f : C(unitInterval, ℝ)} {s t u w : unitInterval}
    (hst : t < s) (hsu : s < u) (huw : u < w)
    (ht : (s, t) ∈ curienLeGallRelation f) (hu : (s, u) ∈ curienLeGallRelation f)
    (hw : (s, w) ∈ curienLeGallRelation f) : False := by
  have hsw : s ≤ w := (hsu.trans huw).le
  have hsel := hw.2
  change (∀ r, min s w < r → r < max s w → f s < f r) ∨
    (∀ r, (s, r) ∈ continuousChordRelation f → min s w ≤ r ∧ r ≤ max s w) at hsel
  rcases hsel with hstrict | hext
  · have hlt := hstrict u (by simpa only [min_eq_left hsw] using hsu)
      (by simpa only [max_eq_right hsw] using huw)
    have heq := continuous_values_eq hu.1
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · have ht' := hext t ht.1
    have hle : s ≤ t := by simpa only [min_eq_left hsw, max_eq_right hsw] using ht'.1
    exact hst.not_ge hle


private theorem q0eq : quarter 0 = 0 := by
  apply Subtype.ext
  norm_num [quarter]

/-- Recover a selected relation pair with a prescribed interior first endpoint from an equal chord. -/
theorem exists_curien_partner {f : C(unitInterval, ℝ)} {a b : unitInterval}
    (ha : 0 < a ∧ a < 1) (hne : boundaryPoint a ≠ boundaryPoint b)
    {q : unitInterval × unitInterval} (hq : q ∈ curienLeGallRelation f)
    (he : chord a b = chord q.1 q.2) :
    ∃ d, (a, d) ∈ curienLeGallRelation f ∧ boundaryPoint d = boundaryPoint b := by
  have haq : boundaryPoint a ∈ chord q.1 q.2 := he ▸ left_mem_segment ℝ _ _
  have hbq : boundaryPoint b ∈ chord q.1 q.2 := he ▸ right_mem_segment ℝ _ _
  rcases boundary_endpoints_of_mem_chord haq with ha1 | ha2
  · have ha1' : a = q.1 := StableLaminationDimension.boundaryPoint_interior_inj ha ha1
    rcases boundary_endpoints_of_mem_chord hbq with hb1 | hb2
    · exact (hne (ha1.trans hb1.symm)).elim
    · exact ⟨q.2, by simpa only [ha1'] using hq, hb2.symm⟩
  · have ha2' : a = q.2 := StableLaminationDimension.boundaryPoint_interior_inj ha ha2
    rcases boundary_endpoints_of_mem_chord hbq with hb1 | hb2
    · refine ⟨q.1, ?_, hb1.symm⟩
      rw [ha2']
      exact (curienLeGallRelation_symm f).mp hq
    · exact (hne (ha2.trans hb2.symm)).elim

/-- No compact coded lamination of empty interior contains the square with its diagonal. -/
theorem not_isCoded_of_square {L : Set ClosedDisk} (hsq : squareLamination ⊆ L)
    (hclosed : IsClosed L) (hempty : interior L = ∅) : ¬ IsCoded L := by
  rintro (⟨f, _, _, _, hL⟩ | ⟨Z, hZ, hL⟩)
  · have hdiag : ∀ t : unitInterval, (t, t) ∈ curienLeGallRelation f := by
      intro t
      refine ⟨continuousChordRelation_refl f t, Or.inl ?_⟩
      intro r h₁ h₂
      simp only [min_self, max_self] at h₁ h₂
      exact (lt_irrefl t (h₁.trans h₂)).elim
    have hnc := nonCrossingFamily_curienLeGallRelation f
    have h12 : 0 < (quarter 2 : unitInterval) ∧ quarter 2 < 1 := q2i
    have h21 : boundaryPoint (quarter 2) ≠ boundaryPoint (quarter 1) :=
      boundary_ne_of_interior_ne h12 q12.ne'
    have h23' : boundaryPoint (quarter 2) ≠ boundaryPoint (quarter 3) :=
      boundary_ne_of_interior_ne h12 q23.ne
    have h20' : boundaryPoint (quarter 2) ≠ boundaryPoint (quarter 0) :=
      boundary_ne_of_interior_ne h12 (q01.trans q12).ne'
    obtain ⟨qa, hqa, hea⟩ := exists_relation_chord hdiag hnc hL hclosed hempty h20'
      (chord20_sub.trans hsq)
    have hb21 : boundaryPoint (quarter 2) ≠ boundaryPoint (quarter 1) :=
      boundary_ne_of_interior_ne h12 q12.ne'
    obtain ⟨qb, hqb, heb⟩ := exists_relation_chord hdiag hnc hL hclosed hempty hb21
      ((by rw [BrownianAux.chord_comm]; exact chord12_sub.trans hsq) :
        chord (quarter 2) (quarter 1) ⊆ L)
    obtain ⟨qc, hqc, hec⟩ := exists_relation_chord hdiag hnc hL hclosed hempty h23'
      (chord23_sub.trans hsq)
    obtain ⟨w, hw, hbw⟩ := exists_curien_partner h12 h20' hqa hea
    obtain ⟨t, ht, hbt⟩ := exists_curien_partner h12 hb21 hqb heb
    obtain ⟨u, hu, hbu⟩ := exists_curien_partner h12 h23' hqc hec
    have hteq : t = quarter 1 :=
      (StableLaminationDimension.boundaryPoint_interior_inj q1i hbt.symm).symm
    have hueq : u = quarter 3 :=
      (StableLaminationDimension.boundaryPoint_interior_inj q3i hbu.symm).symm
    subst t
    subst u
    by_cases hw0 : w = quarter 0
    · subst w
      exact not_left_outer_curien q12 q23 q01 ht hu hw
    · by_cases hw1 : w = 1
      · subst w
        exact not_right_outer_curien q12 q23 q3i.2 ht hu hw
      · have hwbot : w ≠ 0 := by
          intro h
          apply hw0
          rw [h, q0eq]
        have hwi : 0 < w ∧ w < 1 := ⟨bot_lt_iff_ne_bot.mpr hwbot, lt_top_iff_ne_top.mpr hw1⟩
        exact hw0 (StableLaminationDimension.boundaryPoint_interior_inj hwi hbw)
  · have hdiag := cadlagChordRelation_refl Z
    have hnc := nonCrossingFamily_cadlagChordRelation Z hZ.jump_nonneg
    have h02 : boundaryPoint (quarter 0) ≠ boundaryPoint (quarter 2) :=
      (boundary_ne_of_interior_ne q2i (q01.trans q12).ne').symm
    have h12' : boundaryPoint (quarter 1) ≠ boundaryPoint (quarter 2) :=
      boundary_ne_of_interior_ne q1i q12.ne
    obtain ⟨qa, hqa, hea⟩ := exists_relation_chord hdiag hnc hL hclosed hempty h02
      ((by rw [BrownianAux.chord_comm]; exact chord20_sub.trans hsq) :
        chord (quarter 0) (quarter 2) ⊆ L)
    obtain ⟨qb, hqb, heb⟩ := exists_relation_chord hdiag hnc hL hclosed hempty h12'
      (chord12_sub.trans hsq)
    have ha : IsFirstReturn Z (quarter 0) (quarter 2) :=
      firstReturn_of_compatibleChord_eq Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg hZ.h3
        (q01.trans q12) h02 hqa hea
    have hb : IsFirstReturn Z (quarter 1) (quarter 2) :=
      firstReturn_of_compatibleChord_eq Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg hZ.h3
        q12 h12' hqb heb
    exact q01.ne (firstReturn_left_unique hZ ha hb)

/-- Remark 3.3, with or without adding the circle. -/
theorem square_not_coded : ¬ IsCoded squareLamination ∧
    ¬ IsCoded (squareLamination ∪ range boundaryPoint) := by
  constructor
  · exact not_isCoded_of_square Subset.rfl isClosed_square (interior_square_circle false)
  · apply not_isCoded_of_square subset_union_left
      (isClosed_square.union isCompact_circle.isClosed)
    exact interior_square_circle true


private theorem eq_zero_or_one_of_boundary_eq_zero {d : unitInterval}
    (h : boundaryPoint d = boundaryPoint 0) : d = 0 ∨ d = 1 := by
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  by_cases hd1 : d = 1
  · exact Or.inr hd1
  have hdi : 0 < d ∧ d < 1 := ⟨bot_lt_iff_ne_bot.mpr hd0, lt_top_iff_ne_top.mpr hd1⟩
  exact (hd0 (StableLaminationDimension.boundaryPoint_interior_inj hdi h)).elim

/-- A face with a positive-dimensional boundary prevents its triangulated lamination from being
coded by a continuous or càdlàg path. -/
theorem face_not_coded {Z : D 1 ℝ} (hZ : IsCodingPath Z) (ℓ : unitInterval → unitInterval)
    {u : unitInterval} (hu : 0 < pathJump Z u)
    (hdim : 0 < dimH (boundaryPoint '' faceBoundary Z u))
    (hempty : interior (triangulatedCompacts Z ℓ : Set ClosedDisk) = ∅) :
    ¬ IsCoded (triangulatedCompacts Z ℓ : Set ClosedDisk) := by
  let v := jumpLabelPoint Z u (ℓ u)
  let F := (faceBoundary Z u \ {1}) \ {v}
  have hu0 : 0 < u := by
    by_contra! h
    have h0 : u = 0 := le_antisymm h bot_le
    rw [h0, pathJump, leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot,
      sub_self] at hu
    exact (lt_irrefl 0 hu)
  have himage : (boundaryPoint '' faceBoundary Z u).Infinite := by
    intro hfin
    rw [hfin.dimH_zero] at hdim
    exact (lt_irrefl 0 hdim)
  have hface : (faceBoundary Z u).Infinite := by
    intro hfin
    exact himage (hfin.image boundaryPoint)
  have hF : F.Infinite := (hface.sdiff (finite_singleton 1)).sdiff (finite_singleton v)
  have hrface {r : unitInterval} (hr : r ∈ F) : r ∈ faceBoundary Z u := hr.1.1
  have hr1 {r : unitInterval} (hr : r ∈ F) : r ≠ 1 := by simpa using hr.1.2
  have hrv {r : unitInterval} (hr : r ∈ F) : r ≠ v := by simpa using hr.2
  have hri {r : unitInterval} (hr : r ∈ F) : 0 < r ∧ r < 1 :=
    ⟨hu0.trans_le (hrface hr).1, lt_top_iff_ne_top.mpr (hr1 hr)⟩
  have hrne {r : unitInterval} (hr : r ∈ F) : boundaryPoint v ≠ boundaryPoint r := by
    intro he
    have hvi : 0 < r ∧ r < 1 := hri hr
    exact hrv hr (StableLaminationDimension.boundaryPoint_interior_inj hvi he.symm)
  have hchords (r : unitInterval) (hr : r ∈ F) : chord v r ⊆
      (triangulatedCompacts Z ℓ : Set ClosedDisk) := by
    rw [(proposition3_1 hZ ℓ).2]
    intro z hz
    exact mem_iUnion₂.mpr ⟨(v, r), Or.inr ⟨u, hu, r, hrface hr, Or.inl rfl⟩, hz⟩
  intro hcoded
  apply hF
  rcases hcoded with (⟨f, _, _, _, hL⟩ | ⟨Y, hY, hL⟩)
  · have hdiag : ∀ t : unitInterval, (t, t) ∈ curienLeGallRelation f := by
      intro t
      refine ⟨continuousChordRelation_refl f t, Or.inl ?_⟩
      intro r h₁ h₂
      simp only [min_self, max_self] at h₁ h₂
      exact (lt_irrefl t (h₁.trans h₂)).elim
    have hnc := nonCrossingFamily_curienLeGallRelation f
    have hclosed : IsClosed (triangulatedCompacts Z ℓ : Set ClosedDisk) :=
      (triangulatedCompacts Z ℓ).isCompact.isClosed
    have hQ (r : unitInterval) (hr : r ∈ F) :
        ∃ q ∈ curienLeGallRelation f, chord v r = chord q.1 q.2 :=
      exists_relation_chord hdiag hnc hL hclosed hempty (hrne hr) (hchords r hr)
    by_cases hv0 : v = 0
    · apply (curienPartners_finite f 0).union (curienPartners_finite f 1) |>.subset
      intro r hr
      obtain ⟨q, hq, he⟩ := hQ r hr
      have he' : chord r v = chord q.1 q.2 := by
        rw [BrownianAux.chord_comm]
        exact he
      obtain ⟨d, hd, hbd⟩ := exists_curien_partner (hri hr) (hrne hr).symm hq he'
      have hd' := (curienLeGallRelation_symm f).mp hd
      rw [hv0] at hbd
      rcases eq_zero_or_one_of_boundary_eq_zero hbd with rfl | rfl
      · exact Or.inl hd'
      · exact Or.inr hd'
    · by_cases hv1 : v = 1
      · apply (curienPartners_finite f 0).union (curienPartners_finite f 1) |>.subset
        intro r hr
        obtain ⟨q, hq, he⟩ := hQ r hr
        have he' : chord r v = chord q.1 q.2 := by
          rw [BrownianAux.chord_comm]
          exact he
        obtain ⟨d, hd, hbd⟩ := exists_curien_partner (hri hr) (hrne hr).symm hq he'
        have hd' := (curienLeGallRelation_symm f).mp hd
        rw [hv1, ← boundaryPoint_zero_eq_one] at hbd
        rcases eq_zero_or_one_of_boundary_eq_zero hbd with rfl | rfl
        · exact Or.inl hd'
        · exact Or.inr hd'
      · apply (curienPartners_finite f v).subset
        intro r hr
        obtain ⟨q, hq, he⟩ := hQ r hr
        have hvi : 0 < v ∧ v < 1 := ⟨bot_lt_iff_ne_bot.mpr hv0, lt_top_iff_ne_top.mpr hv1⟩
        obtain ⟨d, hd, hbd⟩ := exists_curien_partner hvi (hrne hr) hq he
        have hdeq : d = r :=
          (StableLaminationDimension.boundaryPoint_interior_inj (hri hr) hbd.symm).symm
        rwa [← hdeq]
  · have hdiag := cadlagChordRelation_refl Y
    have hnc := nonCrossingFamily_cadlagChordRelation Y hY.jump_nonneg
    have hclosed : IsClosed (triangulatedCompacts Z ℓ : Set ClosedDisk) :=
      (triangulatedCompacts Z ℓ).isCompact.isClosed
    apply (firstReturnPartners_finite hY v).subset
    intro r hr
    obtain ⟨q, hq, he⟩ := exists_relation_chord hdiag hnc hL hclosed hempty (hrne hr)
      (hchords r hr)
    rcases lt_or_gt_of_ne (hrv hr) with hvr | hrv'
    · right
      apply firstReturn_of_compatibleChord_eq Y hY.zero hY.one hY.pos hY.jump_nonneg hY.h3
        hvr (hrne hr).symm hq (by rw [BrownianAux.chord_comm]; exact he)
    · left
      apply firstReturn_of_compatibleChord_eq Y hY.zero hY.one hY.pos hY.jump_nonneg hY.h3
        hrv' (hrne hr) hq he

end TriangulatingStableLaminations.Proofs.CodingAux
