/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.ModifiedLaw
import TriangulatingStableLaminations.Proofs.BgwLaw
import TriangulatingStableLaminations.Proofs.MainTheorem
import TriangulatingStableLaminations.Proofs.UniformEmbedding
import TriangulatingStableLaminations.Proofs.ModifiedTree
import TriangulatingStableLaminations.Proofs.ShapeLaw
import TriangulatingStableLaminations.Proofs.CriticalTilt
import TriangulatingStableLaminations.Proofs.Attraction
import BGW.ContinuumTrees.ContourLawConvergence
import BGW.StableTrees.FiniteVarianceContour
import BGW.LocallyFinite.NongenericHeight
import BGW.Laminations.RootModifiedResidualWalk

/-!
# Proofs: Remark 5.5
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.MetricMeasure BGW.LocallyFinite
open BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

noncomputable section

private theorem summable_pmf_mean {μ : PMF ℕ} (hc : IsCritical μ) :
    Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) := by
  have hs : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) ≠ ∞ := by rw [hc]; exact ENNReal.one_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    (ENNReal.summable_toReal hs)

private theorem tsum_pmf_mean {μ : PMF ℕ} (hc : IsCritical μ) :
    (∑' k : ℕ, (k : ℝ) * (μ k).toReal) = 1 := by
  have h := (ENNReal.tsum_toReal_eq (f := fun k : ℕ => (k : ℝ≥0∞) * μ k)
    (fun k => ENNReal.mul_ne_top (by simp) (μ.apply_ne_top k))).symm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  rw [hc] at h
  simpa using h

private theorem pmf_real_mean {μ : PMF ℕ} (hc : IsCritical μ) :
    HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1 := by
  have hs := summable_pmf_mean hc
  have ht := tsum_pmf_mean hc
  exact ht ▸ hs.hasSum

private theorem memLp_offspring_of_summable {μ : PMF ℕ}
    (hvar : Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) :
    MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
  have hi := integrable_sum_dirac (x := fun k : ℕ => k) (c := fun k => μ k)
    (f := fun k : ℕ => (k : ℝ) ^ 2) (fun k => PMF.apply_ne_top μ k)
    (hvar.congr fun k => by
      rw [Real.norm_of_nonneg (by positivity)]
      ring)
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

private theorem one_le_weightRadius (w : ℕ → ℝ≥0) {ν : PMF ℕ}
    (hν : ∀ k, ν k = w (k + 1)) : 1 ≤ weightRadius w := by
  have hwreal (k : ℕ) : (w (k + 1) : ℝ) = (ν k).toReal := by
    exact (congrArg ENNReal.toReal (hν k)).symm
  have hsν : Summable (fun k : ℕ => (ν k).toReal) := pmf_real_mass ν |>.summable
  have hsw' : Summable (fun k : ℕ => (w (k + 1) : ℝ)) :=
    hsν.congr fun k => (hwreal k).symm
  have hsw : Summable (fun k : ℕ => (w k : ℝ)) := (summable_nat_add_iff 1).mp hsw'
  let p := FormalMultilinearSeries.ofScalars ℝ (fun k => (w k : ℝ))
  have hs : Summable (fun n => ‖p n‖ * ((1 : ℝ≥0) : ℝ) ^ n) := by
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg,
      NNReal.coe_nonneg, NNReal.coe_one, one_pow, mul_one] using hsw
  have hr := p.le_radius_of_summable hs
  rw [weightSeries_radius] at hr
  simpa only [ENNReal.coe_one] using hr

private theorem ofReal_lt_weightRadius_of_lt_one (w : ℕ → ℝ≥0) {ν : PMF ℕ}
    (hν : ∀ k, ν k = w (k + 1)) {x : ℝ} (_hx : 0 ≤ x) (hx1 : x < 1) :
    ENNReal.ofReal x < weightRadius w := by
  have hle := one_le_weightRadius w hν
  have hx' : ENNReal.ofReal x < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx1
  exact hx'.trans_le hle

private theorem exists_psi_gt_one (w : ℕ → ℝ≥0) {ν : PMF ℕ}
    (hν : ∀ k, ν k = w (k + 1)) {α : ℝ} {B : ℕ → ℝ} (h : StableDomain ν α B)
    (hα : α < 2) :
    ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w ∧ 1 < Psi w x := by
  have hwreal (k : ℕ) : (w (k + 1) : ℝ) = (ν k).toReal := by
    exact (congrArg ENNReal.toReal (hν k)).symm
  have hnNum : ¬ Summable (fun k : ℕ => (k : ℝ) * ((k : ℝ) + 1) * (ν k).toReal) := by
    intro hs
    have hsSq : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal) := by
      apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
      apply mul_le_mul_of_nonneg_right
        (show (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) + 1) by
          nlinarith [show (0 : ℝ) ≤ k by positivity]) ENNReal.toReal_nonneg
    have hmem := memLp_offspring_of_summable hsSq
    have ht := BGW.StableTrees.Scalar.alpha_eq_two_of_finiteVariance h hmem
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 4 < ∑ k ∈ Finset.range n,
      (k : ℝ) * ((k : ℝ) + 1) * (ν k).toReal := by
    by_contra hbound
    push Not at hbound
    exact hnNum (summable_of_sum_range_le (fun k => by positivity) hbound)
  let F : ℝ → ℝ := fun x => ∑ k ∈ Finset.range n,
    (k : ℝ) * ((k : ℝ) + 1) * (ν k).toReal * x ^ k
  have hFc : Continuous F := by
    unfold F
    fun_prop
  have hF1 : 4 < F 1 := by simpa only [F, one_pow, mul_one] using hn
  have hev : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), 4 < F x :=
    (hFc.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually (Ioi_mem_nhds hF1)
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  obtain ⟨x, hxF, hx0, hx1⟩ := (hev.and hmem).exists
  have hxρ := ofReal_lt_weightRadius_of_lt_one w hν hx0.le hx1
  have hd : Summable (tiltedWeight w x) := by
    simpa only [pow_zero, one_mul] using summable_tiltedWeight_moment w hx0.le hxρ 0
  have hnum : Summable (fun k : ℕ => (k : ℝ) * tiltedWeight w x k) := by
    simpa only [pow_one] using summable_tiltedWeight_moment w hx0.le hxρ 1
  have hden1 : HasSum (fun k : ℕ => ((k : ℝ) + 1) * (ν k).toReal) 2 := by
    convert (pmf_real_mean h.critical).add (pmf_real_mass ν) using 1
    · funext k
      ring
    · norm_num
  have hdx1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * (ν k).toReal) := hden1.summable
  have hdx : Summable (fun k : ℕ => ((k : ℝ) + 1) * (ν k).toReal * x ^ k) := by
    change Summable (fun k : ℕ => ((k : ℝ) + 1) * (w (k + 1) : ℝ) * x ^ k) at hd
    simpa only [hwreal] using hd
  have hDle : (∑' k : ℕ, tiltedWeight w x k) ≤ 2 := by
    change (∑' k : ℕ, ((k : ℝ) + 1) * (w (k + 1) : ℝ) * x ^ k) ≤ 2
    simp_rw [hwreal]
    rw [← hden1.tsum_eq]
    apply Summable.tsum_le_tsum (fun k => ?_) hdx hdx1
    have hxp : x ^ k ≤ 1 := pow_le_one₀ hx0.le hx1.le
    nlinarith [show 0 ≤ ((k : ℝ) + 1) * (ν k).toReal by positivity]
  have hDpos : 0 < ∑' k : ℕ, tiltedWeight w x k := by
    apply hd.tsum_pos (fun k => by unfold tiltedWeight; positivity) 0
    unfold tiltedWeight
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    simp only [one_mul, hwreal]
    exact ENNReal.toReal_pos (h.critical.apply_zero_ne_zero h.nondegenerate) (ν.apply_ne_top 0)
  have hpartial : 4 < ∑' k : ℕ, (k : ℝ) * tiltedWeight w x k := by
    have hle := sum_le_hasSum (Finset.range n)
      (fun k _ => by unfold tiltedWeight; positivity) hnum.hasSum
    apply hxF.trans_le
    simpa only [F, tiltedWeight, hwreal, mul_assoc] using hle
  refine ⟨x, hx0.le, hxρ, ?_⟩
  unfold Psi
  rw [show (∑' k : ℕ, (k : ℝ) * ((k : ℝ) + 1) * (w (k + 1) : ℝ) * x ^ k) =
      ∑' k : ℕ, (k : ℝ) * tiltedWeight w x k from
    tsum_congr fun k => by unfold tiltedWeight; ring]
  change 1 < (∑' k : ℕ, (k : ℝ) * tiltedWeight w x k) /
    ∑' k : ℕ, tiltedWeight w x k
  apply (lt_div_iff₀ hDpos).mpr
  linarith

private theorem isCritical_of_hasSum_mean {μ : PMF ℕ}
    (h : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1) : IsCritical μ := by
  unfold IsCritical
  rw [← ENNReal.toReal_eq_one_iff]
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top k) (μ.apply_ne_top k))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, h.tsum_eq]

private theorem nodeOffspring_ne_one (w : ℕ → ℝ≥0) {ν : PMF ℕ}
    (hν : ∀ k, ν k = w (k + 1)) {α : ℝ} {B : ℕ → ℝ} (h : StableDomain ν α B)
    {b : ℝ} (hb : 0 < b) (hbρ : ENNReal.ofReal b < weightRadius w)
    {μ : PMF ℕ} (hμ : IsNodeOffspring w b μ) : μ 1 ≠ 1 := by
  have hwreal (k : ℕ) : (w (k + 1) : ℝ) = (ν k).toReal := by
    exact (congrArg ENNReal.toReal (hν k)).symm
  have h1 : w 1 ≠ 0 := by
    intro hw
    apply h.critical.apply_zero_ne_zero h.nondegenerate
    rw [hν 0, hw]
    simp
  have hD := tiltedDen_pos w h1 hb.le hbρ
  obtain ⟨j, hj, hjν⟩ := h.critical.exists_two_le_ne_zero h.nondegenerate
  have hnum : 0 < ((j : ℝ) + 1) * (w (j + 1) : ℝ) * b ^ j := by
    rw [hwreal]
    have hp : 0 < (ν j).toReal := ENNReal.toReal_pos hjν (ν.apply_ne_top j)
    positivity
  have hjpos : 0 < (μ j).toReal := by
    rw [hμ j]
    exact div_pos (by simpa only [tiltedWeight] using hnum) hD
  intro hμ1
  have hs := (PMF.apply_eq_one_iff μ 1).mp hμ1
  have hjs : j ∉ μ.support := by
    rw [hs]
    simp only [Set.mem_singleton_iff]
    omega
  have hz : μ j = 0 := (PMF.apply_eq_zero_iff μ j).mpr hjs
  rw [hz] at hjpos
  simp at hjpos

private theorem finiteVariance_nodeOffspring (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0)
    {b : ℝ} (hb : 0 < b) (hbρ : ENNReal.ofReal b < weightRadius w)
    {μ : PMF ℕ} (hμ : IsNodeOffspring w b μ) :
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) := by
  have hD := tiltedDen_pos w h1 hb.le hbρ
  have hs := summable_tiltedWeight_moment w hb.le hbρ 2
  apply (hs.div_const (∑' k : ℕ, tiltedWeight w b k)).congr
  intro k
  rw [hμ k]
  unfold tiltedWeight
  ring

private theorem rootMean_summable (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b)
    {μ₀ μ : PMF ℕ} (hμ₀ : IsRootOffspring w b μ₀) (hμ : IsNodeOffspring w b μ)
    (hD : 0 < ∑' k : ℕ, tiltedWeight w b k) :
    Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal := by
  let R := ∑' l : ℕ, (w (l + 1) : ℝ) * b ^ (l + 1)
  let D := ∑' k : ℕ, tiltedWeight w b k
  by_cases hR : R = 0
  · have hz (k : ℕ) : (k : ℝ) * (μ₀ k).toReal = 0 := by
      rcases k with _ | k
      · simp
      · rw [hμ₀.2 (k + 1) (by omega)]
        simp only [R] at hR
        rw [hR]
        simp
    rw [show (fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) = 0 from funext hz]
    exact summable_zero
  · have hD0 : D ≠ 0 := hD.ne'
    have heq (k : ℕ) : (k : ℝ) * (μ₀ k).toReal =
        if k = 0 then 0 else (b * D / R) * (μ (k - 1)).toReal := by
      rcases k with _ | k
      · simp
      · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.succ_ne_zero,
          ite_false, Nat.add_sub_cancel]
        rw [hμ₀.2 (k + 1) (by omega), hμ k]
        change ((k : ℝ) + 1) * ((w (k + 1) : ℝ) * b ^ (k + 1) / R) =
          (b * D / R) * (((k : ℝ) + 1) * (w (k + 1) : ℝ) * b ^ k / D)
        rw [pow_succ]
        field_simp [hR, hD0]
    rw [show (fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) = fun k =>
      if k = 0 then 0 else (b * D / R) * (μ (k - 1)).toReal from funext heq]
    apply (summable_nat_add_iff 1).mp
    have hs := (pmf_real_mass μ).summable.mul_left (b * D / R)
    convert hs using 1
    funext k
    simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, ite_false]

private theorem exists_brownian_node_tilt (w : ℕ → ℝ≥0) {ν : PMF ℕ}
    (hν : ∀ k, ν k = w (k + 1)) {α : ℝ} {B : ℕ → ℝ} (h : StableDomain ν α B)
    (hα : α < 2) :
    ∃ (b : ℝ) (μ : PMF ℕ), 0 < b ∧ ENNReal.ofReal b < weightRadius w ∧
      IsNodeOffspring w b μ ∧ IsCritical μ ∧ μ 1 ≠ 1 ∧
      MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure := by
  have h1 : w 1 ≠ 0 := by
    intro hw
    apply h.critical.apply_zero_ne_zero h.nondegenerate
    rw [hν 0, hw]
    simp
  obtain ⟨b, ⟨hb, hbρ, μ, hμ, hmean⟩, _⟩ :=
    remark5_2_mean w h1 zero_lt_one (exists_psi_gt_one w hν h hα)
  have hc := isCritical_of_hasSum_mean hmean
  have hne := nodeOffspring_ne_one w hν h hb hbρ hμ
  have hvar := finiteVariance_nodeOffspring w h1 hb hbρ hμ
  exact ⟨b, μ, hb, hbρ, hμ, hc, hne, memLp_offspring_of_summable hvar⟩

/-- Remark 5.5. -/
theorem remark5_5 (w : ℕ → ℝ≥0) {ν : PMF ℕ} (hν : ∀ k, ν k = w (k + 1))
    {α : ℝ} (hα : α < 2) (hatt : IsAttracted ν α) :
    ConvergesInLaw (fun n => (simplyGeneratedLaw w n).map noncrossingTreeCompacts)
        (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0) (uniformTriangulationLaw 2) ∧
      ConvergesInLaw
        (fun n => ((condBgwLaw ν n).bind (uniformEmbedding n)).map noncrossingTreeCompacts)
        (along fun n => bgwLaw ν (sizeSet n) ≠ 0) (uniformTriangulationLaw α) := by
  obtain ⟨B, hB⟩ := hatt
  obtain ⟨b, μ, hb, hbρ, hμ, hc, hne, hmem⟩ := exists_brownian_node_tilt w hν hB hα
  have h1 : w 1 ≠ 0 := by
    intro hw
    apply hB.critical.apply_zero_ne_zero hB.nondegenerate
    rw [hν 0, hw]
    simp
  have hcrit : CriticalEquation w b := (remark5_2_critical w hb hμ).mp hc
  have hattμ : IsAttracted μ 2 := ⟨_, Scalar.stableDomain_of_finiteVariance hc hne hmem⟩
  exact ⟨(theorem1_1 (by norm_num)).2 w b hb hcrit μ hμ hattμ, theorem4_7 hα ⟨B, hB⟩⟩

private theorem ordinary_contour_limit {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (BGW.Looptrees.exactPlaneTreeLaw μ (q k)).map
      (fun t => (B (q k) / q k) • t.contourFunction)) atTop
      (𝓝 ((excLaw α).map Prod.snd)) := by
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (BGW.StableTrees.ExactContour.tendsto_exactHeightLibContourLaw h hqtop hq) continuous_snd
  have hseq (k : ℕ) :
      (BGW.StableTrees.ExactContour.exactHeightLibContourLaw μ B (q k) (hq k)).map Prod.snd =
        (BGW.Looptrees.exactPlaneTreeLaw μ (q k)).map
          (fun t => (B (q k) / q k) • t.contourFunction) := by
    classical
    apply ProbabilityMeasure.toMeasure_injective
    rw [BGW.StableTrees.ExactContour.exactHeightLibContourLaw,
      BGW.Looptrees.exactPlaneTreeLaw]
    change Measure.map Prod.snd (Measure.map _ _) = Measure.map _ (Measure.map _ _)
    rw [Measure.map_map measurable_snd
      (BGW.StableTrees.ExactContour.measurable_heightLibContourPath B (q k)),
      Measure.map_map measurable_from_top BGW.Looptrees.measurable_finiteTreeOrLeaf]
    apply Measure.map_congr
    filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size (hq k)] with τ hτ
    obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    change (if h : LocallyFinite.FiniteVertices t.toLocallyFinite then
      (B (q k) / q k) • (PlaneTree.equivFiniteVertices.symm
        ⟨t.toLocallyFinite, h⟩).contourFunction else 0) = _
    rw [dite_eq_left t.finiteVertices_toLocallyFinite, Function.comp_apply,
      BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
    congr 2
    apply PlaneTree.equivFiniteVertices.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have htarget : (((excLaw α).map fun p => (p.2, p.2)) :
      ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ))).map Prod.snd =
      (excLaw α).map Prod.snd := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd (by fun_prop)]
    rfl
  rw [htarget] at hlim
  simpa only [hseq] using hlim

private theorem admissible_pos {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) : 0 < n := by
  by_contra h
  have hz : n = 0 := by omega
  exact hn (by simp [hz, LocallyFinite.sizeEvent_zero])

private theorem ordinary_ghp_limit {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (BGW.Looptrees.exactPlaneTreeLaw μ (q k)).map (fun t =>
      RootedMeasuredGHSpace.scale (B (q k) / q k)
        (div_pos (h.pos _ (admissible_pos (hq k))) (by exact_mod_cast admissible_pos (hq k)))
        (toRootedMeasuredGHSpace (ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace t))))
      atTop (𝓝 ((excLaw α).map fun p => ContinuumTrees.Coding.rootedMeasuredGHSpace p.2)) := by
  let b : ℕ → ℝ := fun k => (q k : ℝ) / B (q k)
  have hqpos (k : ℕ) : 0 < q k := admissible_pos (hq k)
  have hb (k : ℕ) : 0 < b k := div_pos (by exact_mod_cast hqpos k)
    (h.pos _ (hqpos k))
  have hpos : Tendsto (fun n : ℕ => B n / n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨BGW.StableTrees.Survival.tendsto_B_div_n h, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos (h.pos n hn) (by exact_mod_cast (by omega : 0 < n))
  have hnB : Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
    apply hpos.inv_tendsto_nhdsGT_zero.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hB := (h.pos n hn).ne'
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only [Pi.inv_apply]
    field_simp
  have hbinfty : Tendsto b atTop atTop := hnB.comp hqtop
  have hratio : ∀ r > 0, Tendsto (fun k =>
      (BGW.Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {t | r < b k / (t.size : ℝ)}) atTop (𝓝 0) := by
    intro r hr
    have hinv : Tendsto (fun k => 1 / B (q k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((BGW.StableTrees.Scalar.tendsto_atTop h).comp hqtop)
    apply tendsto_const_nhds.congr'
    filter_upwards [hinv.eventually_le_const hr] with k hk
    rw [eq_comm, measureReal_eq_zero_iff]
    suffices he : ∀ᵐ t ∂(BGW.Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree),
        ¬ r < b k / (t.size : ℝ) by
      simpa only [ae_iff, not_not] using he
    filter_upwards [ae_size_exactPlaneTreeLaw (hq k)] with t ht
    rw [ht]
    have hid : b k / (q k : ℝ) = 1 / B (q k) := by
      dsimp only [b]
      field_simp [(h.pos _ (hqpos k)).ne', (show (q k : ℝ) ≠ 0 by exact_mod_cast (hqpos k).ne')]
    rw [hid]
    exact not_lt_of_ge hk
  have hlim := BGW.ContinuumTrees.FiniteTree.tendsto_rooted_laws_of_contour
    (fun k => BGW.Looptrees.exactPlaneTreeLaw μ (q k)) (fun _ t => t) b hb hbinfty
    (fun _ => measurable_from_top) (fun _ => measurable_from_top) hratio
    (by simpa only [b, inv_div] using ordinary_contour_limit h hqtop hq)
  have htarget : (((excLaw α).map Prod.snd : ProbabilityMeasure C(unitInterval, ℝ))).map
      ContinuumTrees.Coding.rootedMeasuredGHSpace =
      (excLaw α).map fun p => ContinuumTrees.Coding.rootedMeasuredGHSpace p.2 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map
        ContinuumTrees.Coding.measurable_rootedMeasuredGHSpace measurable_snd]
    rfl
  rw [htarget] at hlim
  apply hlim.congr
  intro k
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards with t
  congr 2
  dsimp only [b]
  rw [inv_div]

private theorem rescaledTree_eq_scale {a : ℝ} (ha : 0 < a) (t : PlaneTree) :
    TriangulatingStableLaminations.rescaledTree a t =
      RootedMeasuredGHSpace.scale a ha
        (toRootedMeasuredGHSpace (ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace t)) := by
  simp [TriangulatingStableLaminations.rescaledTree, ha]

private theorem converges_condBgw_ghp {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) :
    TriangulatingStableLaminations.ConvergesInLaw
      (fun n => (TriangulatingStableLaminations.condBgwLaw μ n).map
        (TriangulatingStableLaminations.rescaledTree (B n / n)))
      (TriangulatingStableLaminations.along fun n =>
        TriangulatingStableLaminations.bgwLaw μ (TriangulatingStableLaminations.sizeSet n) ≠ 0)
      ((excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))).map
        fun p => ContinuumTrees.Coding.rootedMeasuredGHSpace p.2) := by
  intro f
  apply tendsto_along_of_subseq
  intro q hq hvalid
  have hqa (k : ℕ) : Admissible μ (q k) :=
    (admissible_iff_bgwLaw_sizeSet_ne_zero (q k)).mpr (hvalid k)
  have hqpos (k : ℕ) : 0 < q k := admissible_pos (hqa k)
  have hlim := ordinary_ghp_limit h hq.tendsto_atTop hqa
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  apply hi.congr
  intro k
  have he : ((BGW.Looptrees.exactPlaneTreeLaw μ (q k)).map (fun t =>
      RootedMeasuredGHSpace.scale (B (q k) / q k)
        (div_pos (h.pos _ (hqpos k)) (by exact_mod_cast hqpos k))
        (toRootedMeasuredGHSpace (ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace t))) :
      Measure RootedMeasuredGHSpace) =
      (TriangulatingStableLaminations.condBgwLaw μ (q k)).map
        (TriangulatingStableLaminations.rescaledTree (B (q k) / q k)) := by
    rw [ProbabilityMeasure.toMeasure_map, ← condBgwLaw_eq_exactPlaneTreeLaw (hqa k)]
    apply Measure.map_congr
    filter_upwards with t
    exact (rescaledTree_eq_scale
      (div_pos (h.pos _ (hqpos k)) (by exact_mod_cast hqpos k)) t).symm
  exact congrArg (fun M : Measure RootedMeasuredGHSpace => ∫ x, f x ∂M) he


private theorem convergesInLaw_map {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    {P : ℕ → Measure E} {l : Filter ℕ} {Q : Measure E} (g : E → F) (hg : Continuous g)
    (h : ConvergesInLaw P l Q) : ConvergesInLaw (fun n => (P n).map g) l (Q.map g) := by
  intro f
  have hf := h (f.compContinuous ⟨g, hg⟩)
  change Tendsto (fun n => ∫ x, f (g x) ∂(P n)) l (𝓝 (∫ x, f (g x) ∂Q)) at hf
  simpa only [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable] using hf

private theorem brownianContour_scale (c : ℝ) {n : ℕ} (hn : 0 < n) :
    √2 * ((((c / √2) * √n) / n)) = c / √n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √n * √n = n := Real.mul_self_sqrt hnR.le
  have hs0 : √n ≠ 0 := (Real.sqrt_pos.2 hnR).ne'
  have h20 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp
  rw [Real.sq_sqrt hnR.le]

private theorem brownian_scaled_excursion_treeLaw :
    ((excLaw 2).map fun p => √2 • p.2).map
      ContinuumTrees.Coding.rootedMeasuredGHSpace = ContinuumTrees.VervaatBridge.treeLaw := by
  have hscale : Measurable (fun e : C(unitInterval, ℝ) => √2 • e) := by fun_prop
  have hcode : Measurable (fun e : C(unitInterval, ℝ) =>
      ContinuumTrees.Coding.rootedMeasuredGHSpace (√2 • e)) :=
    ContinuumTrees.Coding.measurable_rootedMeasuredGHSpace.comp hscale
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map ContinuumTrees.Coding.measurable_rootedMeasuredGHSpace (by fun_prop)]
  have hsnd : ((excLaw 2 : ProbabilityMeasure (D 1 ℝ × C(unitInterval, ℝ))) :
      Measure (D 1 ℝ × C(unitInterval, ℝ))).map Prod.snd =
      (ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)).map
        (fun e => √2 • e) := congrArg ProbabilityMeasure.toMeasure
      BrownianIdentification.excLaw_two_map_snd
  calc
    _ = (((excLaw 2 : ProbabilityMeasure (D 1 ℝ × C(unitInterval, ℝ))) :
        Measure (D 1 ℝ × C(unitInterval, ℝ))).map Prod.snd).map
          (fun e => ContinuumTrees.Coding.rootedMeasuredGHSpace (√2 • e)) := by
      rw [Measure.map_map hcode measurable_snd]
      rfl
    _ = _ := by
      rw [hsnd, ContinuumTrees.VervaatBridge.treeLaw_eq_map,
        ProbabilityMeasure.toMeasure_map, Measure.map_map hcode hscale]
      congr 1
      funext e
      simp only [Function.comp_apply, smul_smul]
      congr 2
      exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem rootModified_contour_limit {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    ConvergesInLaw (fun n => (condModifiedLaw μ₀ μ n).map
      (fun t => (B n / n) • t.contourFunction))
      (along fun n => modifiedLaw μ₀ μ (sizeSet n) ≠ 0) ((excLaw α).map Prod.snd) := by
  let g : D 1 ℝ × C(unitInterval, ℝ) × C(unitInterval, ℝ) → C(unitInterval, ℝ) :=
    fun p => p.2.2
  have hg : Continuous g := by fun_prop
  have hc := convergesInLaw_map g hg (remark5_9 h h0 hmean)
  have hsource (n : ℕ) : ((condModifiedLaw μ₀ μ n).map fun t =>
      (lukPath t (B n), (B n / n) • heightFunction t, (B n / n) • t.contourFunction)).map g =
      (condModifiedLaw μ₀ μ n).map (fun t => (B n / n) • t.contourFunction) := by
    rw [Measure.map_map hg.measurable measurable_from_top]
    rfl
  have htarget : (((excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))).map
      fun p => (p.1, p.2, p.2)).map g) = (excLaw α).map Prod.snd := by
    rw [Measure.map_map hg.measurable (by fun_prop)]
    rfl
  simp_rw [hsource] at hc
  rw [htarget] at hc
  exact hc

private theorem simplyGenerated_ghp_integral_limit_seq (w : ℕ → ℝ≥0) {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) {μ₀ μ : PMF ℕ} (hμ₀ : IsRootOffspring w b μ₀)
    (hμ : IsNodeOffspring w b μ) (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal)
    (h : StableDomain μ 2 (fun n : ℕ => (c / √2) * √n)) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hqpos : ∀ k, 0 < q k)
    (hvalid : ∀ k, 2 ≤ q k ∧ partitionSum w (q k) ≠ 0) (f : RootedMeasuredGHSpace →ᵇ ℝ) :
    Tendsto (fun k => ∫ x, f x ∂(simplyGeneratedLaw w (q k)).map
      (fun θ => rescaledTree (c / √(q k)) (treeShape θ))) atTop
      (𝓝 (∫ x, f x ∂(ContinuumTrees.VervaatBridge.treeLaw : Measure RootedMeasuredGHSpace))) := by
  have hshape (k : ℕ) := theorem5_1 w hb hμ₀ hμ (hvalid k).1 (hvalid k).2
  have hmod (k : ℕ) : modifiedLaw μ₀ μ (sizeSet (q k)) ≠ 0 := by
    intro hz
    let _ := simplyGeneratedLaw_probability w (hvalid k).2
    have hu := congrArg (fun M : Measure PlaneTree => M univ) (hshape k)
    rw [measure_univ, condModifiedLaw, cond_apply MeasurableSet.of_discrete,
      Set.inter_univ, hz, mul_zero] at hu
    exact one_ne_zero hu
  have hroot (k : ℕ) : rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent (q k)) ≠ 0 := by
    rw [← modifiedLaw_size]
    exact hmod k
  have hqmod : Tendsto q atTop (along fun n => modifiedLaw μ₀ μ (sizeSet n) ≠ 0) :=
    tendsto_inf.mpr ⟨hqtop, tendsto_principal.mpr (Eventually.of_forall hmod)⟩
  let P : ℕ → ProbabilityMeasure PlaneTree := fun k => rootModifiedPlaneTreeLaw μ₀.toMeasure μ (q k)
  have hcontP : Tendsto (fun k => (P k).map
      (fun t => (((c / √2) * √(q k)) / q k) • t.contourFunction)) atTop
      (𝓝 ((excLaw 2).map Prod.snd)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hg := ((rootModified_contour_limit h hμ₀.1 hmean) g).comp hqmod
    apply hg.congr'
    filter_upwards with k
    rw [ProbabilityMeasure.toMeasure_map, ← condModifiedLaw_eq μ₀ μ (q k) (hroot k)]
    rfl
  have hsmul : Continuous (fun g : C(unitInterval, ℝ) => √2 • g) := by fun_prop
  have hscaled := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hcontP hsmul
  have hscaledTarget : (((excLaw 2).map Prod.snd : ProbabilityMeasure C(unitInterval, ℝ))).map
      (fun g => √2 • g) = (excLaw 2).map (fun p => √2 • p.2) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hsmul.measurable measurable_snd]
    rfl
  rw [hscaledTarget] at hscaled
  have hscaledSeq (k : ℕ) : ((P k).map
      (fun t => (((c / √2) * √(q k)) / q k) • t.contourFunction)).map (fun g => √2 • g) =
      (P k).map (fun t => (c / √(q k)) • t.contourFunction) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hsmul.measurable measurable_from_top]
    apply Measure.map_congr
    filter_upwards with t
    rw [Function.comp_apply, smul_smul, brownianContour_scale c (hqpos k)]
  simp_rw [hscaledSeq] at hscaled
  let b : ℕ → ℝ := fun k => (c / √(q k))⁻¹
  have hbpos (k : ℕ) : 0 < b k := inv_pos.mpr (div_pos hc (Real.sqrt_pos.2 (by exact_mod_cast hqpos k)))
  have hsqrt : Tendsto (fun k => √(q k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hqtop)
  have htop : Tendsto (fun k => √(q k : ℝ) / c) atTop atTop := by
    apply (hsqrt.const_mul_atTop (show 0 < 1 / c by positivity)).congr'
    filter_upwards with k
    field_simp [hc.ne']
  have hbformula (k : ℕ) : b k = √(q k : ℝ) / c := by simp only [b, inv_div]
  have hbinfty : Tendsto b atTop atTop :=
    htop.congr' (Eventually.of_forall fun k => (hbformula k).symm)
  have htopc : Tendsto (fun k => c * √(q k : ℝ)) atTop atTop := hsqrt.const_mul_atTop hc
  have hr0 : Tendsto (fun k => 1 / (c * √(q k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htopc
  have hbratio (k : ℕ) : b k / (q k : ℝ) = 1 / (c * √(q k : ℝ)) := by
    rw [hbformula]
    have hs0 : √(q k : ℝ) * √(q k : ℝ) = (q k : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hsne : √(q k : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hqpos k)).ne'
    field_simp [hc.ne', hsne, (show (q k : ℝ) ≠ 0 by exact_mod_cast (hqpos k).ne')]
    exact Real.sq_sqrt (by positivity)
  have hratio : ∀ r > 0, Tendsto (fun k => (P k : Measure PlaneTree).real
      {t | r < b k / (t.size : ℝ)}) atTop (𝓝 0) := by
    intro r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [(hr0.congr' (Eventually.of_forall fun k => (hbratio k).symm)).eventually_le_const hr]
      with k hk
    rw [eq_comm, measureReal_eq_zero_iff]
    suffices he : ∀ᵐ t ∂(P k : Measure PlaneTree), ¬ r < b k / (t.size : ℝ) by
      simpa only [ae_iff, not_not] using he
    filter_upwards [ae_size_rootModifiedPlaneTreeLaw μ (q k) (hroot k)] with t ht
    rw [ht]
    exact not_lt_of_ge hk
  have hlim := BGW.ContinuumTrees.FiniteTree.tendsto_rooted_laws_of_contour P
    (fun _ t => t) b hbpos hbinfty (fun _ => measurable_from_top) (fun _ => measurable_from_top)
    hratio (by simpa only [b, inv_inv] using hscaled)
  rw [brownian_scaled_excursion_treeLaw] at hlim
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  apply hi.congr
  intro k
  have he : ((P k).map (fun t => RootedMeasuredGHSpace.scale (b k)⁻¹ (inv_pos.mpr (hbpos k))
      (toRootedMeasuredGHSpace (ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace t))) :
      Measure RootedMeasuredGHSpace) = (simplyGeneratedLaw w (q k)).map
        (fun θ => rescaledTree (c / √(q k)) (treeShape θ)) := by
    rw [ProbabilityMeasure.toMeasure_map, ← condModifiedLaw_eq μ₀ μ (q k) (hroot k),
      ← hshape k, Measure.map_map measurable_from_top measurable_from_top]
    apply Measure.map_congr
    filter_upwards with θ
    rw [Function.comp_apply]
    simpa only [b, inv_inv] using (rescaledTree_eq_scale
      (div_pos hc (Real.sqrt_pos.2 (by exact_mod_cast hqpos k))) (treeShape θ)).symm
  exact congrArg (fun M : Measure RootedMeasuredGHSpace => ∫ x, f x ∂M) he

/-- Remark 5.5, the rooted measured Gromov–Hausdorff–Prokhorov tree limits. -/
theorem remark5_5_trees (w : ℕ → ℝ≥0) {ν : PMF ℕ} (hν : ∀ k, ν k = w (k + 1))
    {α : ℝ} (hα : α < 2) {B : ℕ → ℝ} (h : StableDomain ν α B) :
    (∃ c : ℝ, 0 < c ∧
      ConvergesInLaw
        (fun n => (simplyGeneratedLaw w n).map fun θ => rescaledTree (c / √n) (treeShape θ))
        (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0)
        (ContinuumTrees.VervaatBridge.treeLaw : Measure RootedMeasuredGHSpace)) ∧
      ConvergesInLaw (fun n => (condBgwLaw ν n).map (rescaledTree (B n / n)))
        (along fun n => bgwLaw ν (sizeSet n) ≠ 0)
        ((excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))).map
          fun p => ContinuumTrees.Coding.rootedMeasuredGHSpace p.2) := by
  obtain ⟨b, μ, hb, hbρ, hμ, hcμ, hne, hmem⟩ := exists_brownian_node_tilt w hν h hα
  have h1 : w 1 ≠ 0 := by
    intro hw
    apply h.critical.apply_zero_ne_zero h.nondegenerate
    rw [hν 0, hw]
    simp
  obtain ⟨μ₀, μ', hμ₀, hμ'⟩ := theorem5_1_exists w ⟨1, by omega, h1⟩ hb hbρ
  have hμeq : μ' = μ := by
    apply PMF.ext
    intro k
    apply (ENNReal.toReal_eq_toReal_iff' (μ'.apply_ne_top k) (μ.apply_ne_top k)).mp
    rw [hμ' k, hμ k]
  subst μ'
  let c := √(∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw μ)
  have hc : 0 < c := Real.sqrt_pos.2 (Scalar.step_secondMoment_pos hcμ hne hmem)
  have hdom : StableDomain μ 2 (fun n : ℕ => (c / √2) * √n) :=
    Scalar.stableDomain_of_finiteVariance hcμ hne hmem
  have hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal :=
    rootMean_summable w hb hμ₀ hμ (tiltedDen_pos w h1 hb.le hbρ)
  refine ⟨⟨c, hc, ?_⟩, converges_condBgw_ghp h⟩
  intro f
  apply tendsto_along_of_subseq
  intro q hq hvalid
  exact simplyGenerated_ghp_integral_limit_seq w hb hc hμ₀ hμ hmean hdom hq.tendsto_atTop
    (fun k => by have := (hvalid k).1; omega) hvalid f

end

end TriangulatingStableLaminations.Proofs
