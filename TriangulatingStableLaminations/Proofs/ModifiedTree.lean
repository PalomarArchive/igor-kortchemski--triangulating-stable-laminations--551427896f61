/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.ModifiedLaw
import BGW.Laminations.RootModifiedResidualWalk
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.Main
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.MetricMeasure.WeakPerturbation
import BGW.Probability.WeakConvergence
import BGW.Tree.AttachedForestHeight
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Measure.Prokhorov
import TriangulatingStableLaminations.Proofs.ModifiedTreeAuxWalk
import TriangulatingStableLaminations.Proofs.ModifiedTreeAuxContour

/-!
# Proofs: Theorem 5.4 and Remark 5.9

The law of the largest root subtree, conditional on its size, is the ordinary size-conditioned
BGW law. Residue-class mass estimates give tightness of the number of vertices outside that subtree.
The walk and contour comparisons then transfer the ordinary joint limit to the modified tree.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open BGW BGW.Laminations BGW.LocallyFinite BGW.Skorokhod BGW.StableTrees
open scoped ENNReal Topology BoundedContinuousFunction

namespace TriangulatingStableLaminations.Proofs

open ModifiedTree

private instance along_isCountablyGenerated (p : ℕ → Prop) : (along p).IsCountablyGenerated := by
  unfold along
  infer_instance

private theorem rootMean_ne_zero {μ₀ : PMF ℕ} (h0 : μ₀ 0 = 0) :
    offspringMean μ₀.toMeasure ≠ 0 := by
  intro hm
  rw [offspringMean_toMeasure, ENNReal.tsum_eq_zero] at hm
  have hz (k : ℕ) : μ₀ k = 0 := by
    rcases k with _ | k
    · exact h0
    · exact (mul_eq_zero.mp (hm (k + 1))).resolve_left (by positivity)
  have := μ₀.tsum_coe
  simp [hz] at this

private theorem rootMean_ne_top {μ₀ : PMF ℕ}
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    offspringMean μ₀.toMeasure ≠ ⊤ := by
  rw [offspringMean_toMeasure, ← show ENNReal.ofReal (∑' k : ℕ, (k : ℝ) * (μ₀ k).toReal) =
      ∑' k : ℕ, (k : ℝ≥0∞) * μ₀ k by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hmean]
    congr 1
    funext k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (μ₀.apply_ne_top k)]]
  exact ENNReal.ofReal_ne_top

/-- Theorem 5.4: convergence of the modified BGW Łukasiewicz path along its admissible sizes. -/
theorem theorem5_4 {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    ConvergesInLaw (fun n => (condModifiedLaw μ₀ μ n).map fun t => lukPath t (B n))
      (along fun n => modifiedLaw μ₀ μ (sizeSet n) ≠ 0)
      (levyExcLaw α : Measure (D 1 ℝ)) := by
  intro f
  simp only [along, modifiedLaw_size]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_rootModifiedPlaneTree_stepPath_admissible μ h (rootMean_ne_zero h0)
      (rootMean_ne_top hmean)) f).congr' ?_
  apply eventually_inf_principal.mpr
  filter_upwards with n hn
  rw [ProbabilityMeasure.toMeasure_map, condModifiedLaw_eq μ₀ μ n hn]
  rfl

private theorem bddAbove_range_continuousMap (f : C(unitInterval, ℝ)) :
    BddAbove (Set.range f) := ⟨‖f‖, by
      rintro _ ⟨s, rfl⟩
      exact (le_abs_self (f s)).trans (ContinuousMap.norm_coe_le_norm f s)⟩

private theorem continuous_heightMaximum :
    Continuous (fun f : C(unitInterval, ℝ) => ⨆ s, f s) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have hbound (f g : C(unitInterval, ℝ)) : (⨆ s, f s) ≤ (⨆ s, g s) + dist f g := by
    apply ciSup_le
    intro s
    have hs := (ContinuousMap.dist_le (dist_nonneg (x := f) (y := g))).mp le_rfl s
    rw [Real.dist_eq, abs_le] at hs
    linarith [le_ciSup (bddAbove_range_continuousMap g) s]
  constructor
  · linarith [hbound g f, dist_comm g f]
  · linarith [hbound f g]

private theorem scaled_heightMaximum (t : PlaneTree) (a : ℝ) (ha : 0 ≤ a) :
    (⨆ s, (a • heightFunction t) s) = a * (t.treeHeight : ℝ) := by
  let : Nonempty (Fin t.size) := ⟨⟨0, t.size_pos⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max t.height
  have hmax : t.height i = t.treeHeight :=
    le_antisymm (Finset.le_sup (Finset.mem_univ i)) (Finset.sup_le fun j _ => hi j)
  have hh (j : ℕ) : t.heightSeq j ≤ t.treeHeight := by
    by_cases hj : j < t.size
    · rw [t.heightSeq_of_lt hj]
      exact Finset.le_sup (f := t.height) (Finset.mem_univ (⟨j, hj⟩ : Fin t.size))
    · rw [t.heightSeq_of_le (Nat.le_of_not_gt hj)]
      exact Nat.zero_le _
  apply le_antisymm
  · apply ciSup_le
    intro s
    rw [ContinuousMap.smul_apply, smul_eq_mul, heightFunction_eq_heightLin]
    apply mul_le_mul_of_nonneg_left _ ha
    let x := (t.size : ℝ) * (s : ℝ)
    let j := ⌊x⌋₊
    have h₁ : 0 ≤ x - (j : ℝ) := sub_nonneg.mpr
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) s.property.1))
    have h₂ : 0 ≤ 1 - (x - (j : ℝ)) := by linarith [Nat.lt_floor_add_one x]
    change (1 - (x - j)) * (t.heightSeq j : ℝ) +
      (x - j) * (t.heightSeq (j + 1) : ℝ) ≤ t.treeHeight
    calc
      _ ≤ (1 - (x - j)) * (t.treeHeight : ℝ) + (x - j) * (t.treeHeight : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hh j)) h₂)
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hh (j + 1))) h₁)
      _ = _ := by ring
  · have hn : (0 : ℝ) < t.size := Nat.cast_pos.mpr t.size_pos
    let s : unitInterval := ⟨(i.val : ℝ) / t.size, div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_le_one hn).mpr (Nat.cast_le.mpr i.isLt.le)⟩
    have hs : (t.size : ℝ) * (s : ℝ) = i.val := by
      dsimp [s]
      field_simp
    have he := le_ciSup (bddAbove_range_continuousMap (a • heightFunction t)) s
    rwa [ContinuousMap.smul_apply, smul_eq_mul, heightFunction_eq_heightLin, hs,
      t.heightLin_natCast, t.heightSeq_of_lt i.isLt, hmax] at he

private theorem ae_heightMaximum_pos {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) :
    ∀ᵐ p ∂(excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))), 0 < ⨆ s, p.2 s := by
  filter_upwards [excLaw_height_endpoints_pos h.alpha_mem] with p hp
  let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  exact (hp.2.2 s (by norm_num [s]) (by norm_num [s])).trans_le
    (le_ciSup (bddAbove_range_continuousMap p.2) s)

open BGW.StableTrees.LeafConditioning BGW.StableTrees.DiscreteForest in
private theorem ordinary_coding_limit {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (BGW.Looptrees.exactPlaneTreeLaw μ (q k)).map (fun t =>
      (lukPath t (B (q k)), (B (q k) / q k) • heightFunction t,
        (B (q k) / q k) • t.contourFunction))) atTop (𝓝 (excTripleLaw α)) := by
  let P := fun k => exactTreeLaw μ (q k)
  have hU : μ.toMeasure (Set.univ : Set ℕ) = 1 := measure_univ
  have ha (k : ℕ) : GeneralAFunctional.ZetaAAdmissible μ Set.univ (q k) :=
    (GeneralAFunctional.zetaAAdmissible_iff_admissible h.critical h.nondegenerate hU (q k)).mpr (hq k)
  have hlim := GeneralAFunctional.tendsto_zetaATreeLaw_codingTriple
    h.critical h.nondegenerate (fun _ => Or.inr (by simp : (Set.univ : Set ℕ)ᶜ.Finite))
    h.isRealStableAttracted hqtop ha
  simp only [GeneralAFunctional.full_marks_law_eq h.critical h.nondegenerate hU] at hlim
  let F (k : ℕ) (T : Tree) :=
    let t := BGW.Looptrees.finiteTreeOrLeaf T
    (lukPath t (B (q k)), (B (q k) / q k) • heightFunction t, (B (q k) / q k) • t.contourFunction)
  let swap : D 1 ℝ × C(unitInterval, ℝ) × C(unitInterval, ℝ) → _ := fun x => (x.1, x.2.2, x.2.1)
  have hswap : Continuous swap := by fun_prop
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hswap
  have htarget : (excTripleLaw α).map swap = excTripleLaw α := by
    apply Subtype.ext
    change ((excLaw α).map fun p => (p.1, p.2, p.2)).toMeasure.map swap = _
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hswap.measurable (by fun_prop)]
    rfl
  rw [htarget] at ht
  have ht' : Tendsto (fun k => (P k).map (swap ∘ codingTriple B)) atTop
      (𝓝 (excTripleLaw α)) := by
    apply ht.congr
    intro k
    apply Subtype.ext
    exact Measure.map_map hswap.measurable (measurable_codingTriple B)
  have hF (k : ℕ) : Measurable (F k) :=
    (measurable_from_top (f := fun t : PlaneTree => (lukPath t (B (q k)),
      (B (q k) / q k) • heightFunction t, (B (q k) / q k) • t.contourFunction))).comp
        BGW.Looptrees.measurable_finiteTreeOrLeaf
  have hf : Tendsto (fun k => (P k).map (F k)) atTop (𝓝 (excTripleLaw α)) := by
    apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hF
      (fun _ => hswap.measurable.comp (measurable_codingTriple B)) _ ht'
    intro ε hε
    have hc := (Survival.tendsto_B_div_n h).abs.const_mul 2
    have hsmall : ∀ᶠ k in atTop, 2 * |B (q k) / q k| ≤ ε := by
      have hh : Tendsto (fun k => 2 * |B (q k) / q k|) atTop (𝓝 0) := by
        simpa only [abs_zero, mul_zero, Function.comp_def] using hc.comp hqtop
      exact hh.eventually_le_const hε
    apply tendsto_const_nhds.congr'
    filter_upwards [hsmall] with k hk
    rw [eq_comm, measureReal_eq_zero_iff]
    suffices he : ∀ᵐ T ∂(P k : Measure Tree), ¬ ε < dist (F k T) ((swap ∘ codingTriple B) T) by
      simpa only [not_not] using ae_iff.mp he
    filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size (hq k)] with T hT
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1
    rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] at hT
    have hw : rescaledLuka (treeSize t.toLocallyFinite) (B (treeSize t.toLocallyFinite))
        t.toLocallyFinite = lukPath t (B (q k)) := by
      rw [rescaledLuka_eq_stepPath _ t.finiteVertices_toLocallyFinite,
        treeIncrements_toLocallyFinite, treeSize_toLocallyFinite, hT.2, lukPath]
    have hh : rescaledHeight (treeSize t.toLocallyFinite)
          (B (treeSize t.toLocallyFinite) / treeSize t.toLocallyFinite) t.toLocallyFinite =
          (B (q k) / q k) • heightFunction t := by
      rw [treeSize_toLocallyFinite, hT.2, rescaledHeight_eq_treeHeightPath]
      apply ContinuousMap.ext
      intro s
      change unitInterval at s
      erw [TailPair.treeHeightPath_toLocallyFinite]
      change B (q k) / q k * t.heightLin ((q k : ℝ) * s) =
        B (q k) / q k * heightFunction t s
      rw [heightFunction_eq_heightLin, hT.2]
    have hcontour : rescaledContour (treeSize t.toLocallyFinite)
          (B (treeSize t.toLocallyFinite) / treeSize t.toLocallyFinite) t.toLocallyFinite =
          ExactContour.treeContourPath B (q k) 1 t.toLocallyFinite := by
      rw [treeSize_toLocallyFinite, hT.2, rescaledContour_eq_treeContourPath]
    change ¬ ε < dist (F k t.toLocallyFinite) (swap (codingTriple B t.toLocallyFinite))
    simp only [F, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite, swap, codingTriple, hw, hh,
      hcontour, dist_prod_same_left]
    erw [dist_prod_same_left]
    apply not_lt_of_ge
    apply le_trans _ hk
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro s
    erw [dist_comm, Real.dist_eq, ContinuousMap.smul_apply, smul_eq_mul]
    exact ExactContour.abs_treeContourPath_sub_contourFunction_le B t hT.2 s
  apply hf.congr
  intro k
  apply Subtype.ext
  let G (t : PlaneTree) :=
    (lukPath t (B (q k)), (B (q k) / q k) • heightFunction t, (B (q k) / q k) • t.contourFunction)
  change Measure.map (F k) (P k : Measure Tree) =
    Measure.map G (Measure.map BGW.Looptrees.finiteTreeOrLeaf (P k : Measure Tree))
  exact (Measure.map_map (g := G) measurable_from_top
    BGW.Looptrees.measurable_finiteTreeOrLeaf).symm

private theorem span_dvd_iff (d q L : ℕ) :
    (d : ℤ) ∣ -(L : ℤ) + q ↔ q % d = L % d := by
  rw [show -(L : ℤ) + q = (q : ℤ) - L by ring, ← Int.modEq_iff_dvd]
  change (L : ℤ) % (d : ℤ) = (q : ℤ) % (d : ℤ) ↔ _
  simp only [← Int.natCast_mod, Nat.cast_inj]
  exact eq_comm

private theorem forest_residue_of_ne_zero {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) {L q : ℕ} (hF : forestWeight μ L q ≠ 0) :
    q % Scalar.latticeSpan μ = L % Scalar.latticeSpan μ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hq : q = 0 := by
      by_contra hn
      exact hF (by simp [Scalar.forestWeight_zero_left, hn])
    subst q
    rfl
  · have hq : 0 < q := by
      by_contra! hq
      exact hF (forestWeight_eq_zero_of_lt μ (by omega))
    apply (span_dvd_iff ..).mp
    by_contra hd
    have hz := Scalar.walkProb_eq_zero_of_not_dvd h hd
    have hf := Scalar.forestWeight_toReal_eq μ hL hq
    rw [hz, mul_zero] at hf
    exact hF ((ENNReal.toReal_eq_zero_iff _).mp hf |>.resolve_right
      (Scalar.forestWeight_ne_top μ L q))

private theorem normalized_forest_limit {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (L r : ℕ) :
    Tendsto (fun q : ℕ => (q : ℝ) * B q * (forestWeight μ L q).toReal)
      (along fun q => q % Scalar.latticeSpan μ = r)
      (𝓝 (if L % Scalar.latticeSpan μ = r then
        L * ((Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α 0) else 0)) := by
  let d := Scalar.latticeSpan μ
  let l := along fun q => q % d = r
  have hr : ∀ᶠ q in l, q % d = r :=
    (eventually_principal.mpr fun _ hq => hq).filter_mono inf_le_right
  have hq : ∀ᶠ q : ℕ in l, 0 < q := (eventually_gt_atTop 0).filter_mono inf_le_left
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Nat.cast_zero, zero_mul, ite_self]
    apply tendsto_const_nhds.congr'
    exact hq.mono fun q hq => by simp [Scalar.forestWeight_zero_left, hq.ne']
  by_cases hLr : L % d = r
  · rw [ite_eq_left hLr]
    have harg : Tendsto (fun q : ℕ => -(L : ℝ) / B q) atTop (𝓝 0) :=
      (Scalar.tendsto_atTop h).const_div_atTop _
    have hc := (((Scalar.continuous_stableDensity h.alpha_mem).tendsto 0).comp
      harg).const_mul (d : ℝ)
    have he : Tendsto (fun q : ℕ => B q * walkProb μ q (-(L : ℤ)) -
        (d : ℝ) * Scalar.stableDensity α (-(L : ℝ) / B q)) l (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := Scalar.localLimit h (half_pos hε)
      filter_upwards [(eventually_ge_atTop N).filter_mono (show l ≤ atTop from inf_le_left), hr]
        with q hq hqr
      have hb := hN q hq (-(L : ℤ)) ((span_dvd_iff ..).mpr (hqr.trans hLr.symm))
      simpa only [Real.dist_eq, sub_zero, Int.cast_neg, Int.cast_natCast] using
        hb.trans_lt (half_lt_self hε)
    have hw : Tendsto (fun q => B q * walkProb μ q (-(L : ℤ))) l
        (𝓝 ((d : ℝ) * Scalar.stableDensity α 0)) := by
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add (hc.mono_left inf_le_left)
    apply (hw.const_mul (L : ℝ)).congr'
    filter_upwards [hq] with q hq
    rw [mul_comm (q : ℝ) (B q), mul_assoc,
      Scalar.natCast_mul_forestWeight_toReal μ hL]
    ring
  · rw [ite_eq_right hLr]
    apply tendsto_const_nhds.congr'
    filter_upwards [hr] with q hq
    have hz : forestWeight μ L q = 0 := by
      by_contra hn
      exact hLr ((forest_residue_of_ne_zero h hn).symm.trans hq)
    simp [hz]

private theorem normalized_root_size_limit {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) (r : ℕ) :
    Tendsto (fun q : ℕ => (q : ℝ) * B q *
      (rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent (q + 1))).toReal)
      (along fun q => q % Scalar.latticeSpan μ = r)
      (𝓝 (∑' L : ℕ, (μ₀ L).toReal * if L % Scalar.latticeSpan μ = r then
        L * ((Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α 0) else 0)) := by
  let l := along fun q => q % Scalar.latticeSpan μ = r
  obtain ⟨C, hC, hbound⟩ := Scalar.forestWeight_toReal_le h
  have hb : Summable (fun L : ℕ => C * ((L : ℝ) * (μ₀ L).toReal)) := hmean.mul_left _
  have hpoint (L : ℕ) := (normalized_forest_limit h L r).const_mul (μ₀ L).toReal
  have hlim := tendsto_tsum_of_dominated_convergence hb hpoint (by
    filter_upwards [(eventually_gt_atTop (0 : ℕ)).filter_mono (show l ≤ atTop from inf_le_left)]
      with q hq L
    have hpos := mul_pos (Nat.cast_pos.mpr hq) (h.pos q hq)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (μ₀ L).toReal * (((q : ℝ) * B q) * (C * L / ((q : ℝ) * B q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hbound L q hq) hpos.le) ENNReal.toReal_nonneg
      _ = _ := by rw [mul_div_cancel₀ _ hpos.ne']; ring)
  apply hlim.congr
  intro q
  rw [rootModifiedLaw_sizeEvent_succ]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [ENNReal.tsum_toReal_eq (fun L => ENNReal.mul_ne_top (μ₀.apply_ne_top L)
    (Scalar.forestWeight_ne_top μ L q)), ← tsum_mul_left]
  apply tsum_congr
  intro L
  rw [ENNReal.toReal_mul]
  ring

private theorem sub_size_ratio (a : ℕ) :
    Tendsto (fun n : ℕ => ((n - a : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_natCast_atTop_atTop.const_div_atTop (a : ℝ))
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (max a 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub (by omega), sub_div, div_self hn0]

private theorem normalized_complement_limit {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (L m r : ℕ) :
    Tendsto (fun q : ℕ => (q : ℝ) * B q * (rootModifiedLaw μ₀.toMeasure μ.toMeasure
      (rootDegreeLargestSubtreeComplementEvent (q + 1) L m)).toReal)
      (along fun q => q % Scalar.latticeSpan μ = r)
      (𝓝 (((μ₀ L).toReal * if L % Scalar.latticeSpan μ = r then
        L * ((Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α 0) else 0) *
        (forestWeight μ (L - 1) m).toReal)) := by
  let d := Scalar.latticeSpan μ
  let l := along fun q => q % d = r
  let E (q : ℕ) := rootDegreeLargestSubtreeComplementEvent (q + 1) L m
  have he : ∀ᶠ q : ℕ in l, 2 * m < q :=
    (eventually_gt_atTop _).filter_mono inf_le_left
  have hr : ∀ᶠ q in l, q % d = r :=
    (eventually_principal.mpr fun _ hq => hq).filter_mono inf_le_right
  have hmass (q : ℕ) (hq : 2 * m < q) :
      rootModifiedLaw μ₀.toMeasure μ.toMeasure (rootDegreeLargestSubtreeComplementEvent (q + 1) L m) =
      μ₀ L * ((L : ℝ≥0∞) * forestWeight μ 1 (q - m) * forestWeight μ (L - 1) m) := by
    rw [rootModifiedLaw_rootDegreeLargestSubtreeComplementEvent,
      forestLaw_forestLargestSubtreeComplementEvent μ.toMeasure hq]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  by_cases hL : L = 0
  · subst L
    simp only [Nat.cast_zero, zero_mul, ite_self, mul_zero]
    apply tendsto_const_nhds.congr'
    exact he.mono fun q hq => by dsimp only; rw [hmass q hq]; simp
  by_cases hf : forestWeight μ (L - 1) m = 0
  · simp only [hf, ENNReal.toReal_zero, mul_zero]
    apply tendsto_const_nhds.congr'
    exact he.mono fun q hq => by dsimp only; rw [hmass q hq]; simp [hf]
  by_cases hLr : L % d = r
  · rw [ite_eq_left hLr]
    have hshift : Tendsto (fun q : ℕ => q - m) l (along fun q => q % d = 1 % d) := by
      apply tendsto_inf.mpr
      refine ⟨(tendsto_sub_atTop_nat m).mono_left inf_le_left, ?_⟩
      apply tendsto_principal.mpr
      filter_upwards [he, hr] with q hq hqr
      have h₁ := (span_dvd_iff d q L).mpr (hqr.trans hLr.symm)
      have h₂ := (span_dvd_iff d m (L - 1)).mpr (forest_residue_of_ne_zero h hf)
      apply (span_dvd_iff d (q - m) 1).mp
      have hs := dvd_sub h₁ h₂
      rw [Nat.cast_sub (by omega : m ≤ q), Nat.cast_sub (by omega : 1 ≤ L)] at *
      convert hs using 1
      push_cast
      ring
    have hb : Tendsto (fun q : ℕ => B q / B (q - m)) atTop (𝓝 1) := by
      simpa only [Real.one_rpow] using
        Scalar.tendsto_div_of_tendsto_div h one_pos (sub_size_ratio m)
    have hq : Tendsto (fun q : ℕ => (q : ℝ) / ((q - m : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hh := (sub_size_ratio m).inv₀ one_ne_zero
      simpa only [inv_div, inv_one] using hh
    have hn := (normalized_forest_limit h 1 (1 % d)).comp hshift
    simp only [d, Nat.cast_one, ite_true, one_mul] at hn
    have ht := ((hq.mul hb).mono_left (show l ≤ atTop from inf_le_left)).mul hn
    simp only [mul_one, one_mul] at ht
    have hscaled := (ht.const_mul ((μ₀ L).toReal * L)).mul_const
      (forestWeight μ (L - 1) m).toReal
    rw [← mul_assoc ((μ₀ L).toReal) (L : ℝ)]
    apply hscaled.congr'
    filter_upwards [he] with q hq
    have hqm : 0 < q - m := by omega
    rw [hmass q hq]
    simp only [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    field_simp [Nat.cast_ne_zero.mpr hqm.ne', (h.pos _ hqm).ne']
  · rw [ite_eq_right hLr, mul_zero, zero_mul]
    apply tendsto_const_nhds.congr'
    filter_upwards [hr, he] with q hq hqm
    have hsub : E q ⊆ sizeEvent (q + 1) ∩ {T | degree T = L} := by
      rintro T ⟨hT, t, rfl, ht, _⟩
      exact ⟨hT, (PlaneTree.degree_toLocallyFinite t).trans ht⟩
    have hz : forestWeight μ L q = 0 := by
      by_contra hn
      exact hLr ((forest_residue_of_ne_zero h hn).symm.trans hq)
    have hzero := measure_mono (μ := rootModifiedLaw μ₀.toMeasure μ.toMeasure) hsub
    rw [rootModifiedLaw_size_inter_degree] at hzero
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hz, mul_zero,
      nonpos_iff_eq_zero] at hzero
    simp [E] at hzero
    simp [hzero]

open scoped Classical in
private theorem residual_tight_on_residue {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ q : ℕ in along (fun q => q % Scalar.latticeSpan μ = r),
      rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent (q + 1)) ≠ 0 →
      (rootModifiedPlaneTreeLaw μ₀.toMeasure μ (q + 1) : Measure PlaneTree).real
        {t | K ≤ q - largestRootSubtreeSize t} < ε := by
  let d := Scalar.latticeSpan μ
  let ν := rootModifiedLaw μ₀.toMeasure μ.toMeasure
  let l := along fun q => q % d = r
  let c : ℝ := d * Scalar.stableDensity α 0
  have hc : 0 < c := mul_pos
    (Nat.cast_pos.mpr (Scalar.latticeSpan_pos h.critical h.nondegenerate))
    (Scalar.stableDensity_zero_pos h.alpha_mem)
  let w (L : ℕ) := (μ₀ L).toReal * if L % d = r then L * c else 0
  have hw (L : ℕ) : 0 ≤ w L := by
    dsimp [w]
    split <;> positivity
  have hs : Summable w := (hmean.mul_right c).of_nonneg_of_le hw fun L => by
    dsimp [w]
    split
    · ring_nf
      exact le_rfl
    · rw [mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hc.le
  let W := ∑' L, w L
  have hW : 0 ≤ W := tsum_nonneg hw
  have hres : ∀ᶠ q in l, q % d = r :=
    (eventually_principal.mpr fun _ hq => hq).filter_mono inf_le_right
  by_cases hW0 : W = 0
  · refine ⟨0, hres.mono fun q hqr hq => (hq ?_).elim⟩
    change ν (sizeEvent (q + 1)) = 0
    rw [show ν = rootModifiedLaw μ₀.toMeasure μ.toMeasure from rfl, rootModifiedLaw_sizeEvent_succ]
    apply ENNReal.tsum_eq_zero.mpr
    intro L
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    by_contra hn
    have hL : L ≠ 0 := by
      rintro rfl
      simp [h0] at hn
    have hLr := (forest_residue_of_ne_zero h (right_ne_zero_of_mul hn)).symm.trans hqr
    have hpos : 0 < w L := by
      dsimp only [w]
      rw [ite_eq_left hLr]
      exact mul_pos (ENNReal.toReal_pos (left_ne_zero_of_mul hn) (μ₀.apply_ne_top L))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)) hc)
    exact hpos.not_ge ((hs.le_tsum L fun k _ => hw k).trans_eq hW0)
  have hWp : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
  let f (p : ℕ × ℕ) := w p.1 * (forestWeight μ (p.1 - 1) p.2).toReal
  have hf (p : ℕ × ℕ) : 0 ≤ f p := mul_nonneg (hw _) ENNReal.toReal_nonneg
  have hrow (L : ℕ) : Summable (fun m => f (L, m)) :=
    (Scalar.summable_forestWeight_toReal μ (L - 1)).mul_left (w L)
  have hrow_sum (L : ℕ) : (∑' m, f (L, m)) = w L := by
    simp only [f, tsum_mul_left]
    rw [← ENNReal.tsum_toReal_eq (fun m => Scalar.forestWeight_ne_top μ (L - 1) m),
      Scalar.tsum_forestWeight_eq_one h.critical h.nondegenerate, ENNReal.toReal_one, mul_one]
  have hfs : Summable f := (summable_prod_of_nonneg hf).mpr ⟨hrow, by simp only [hrow_sum]; exact hs⟩
  have hsum : (∑' p, f p) = W := by rw [hfs.tsum_prod' hrow]; simp only [hrow_sum, W]
  have hfin : ∃ S : Finset (ℕ × ℕ), (1 - ε) * W < ∑ p ∈ S, f p := by
    have hev := hfs.hasSum.eventually (lt_mem_nhds (show (1 - ε) * W < ∑' p, f p by
      rw [hsum]
      nlinarith))
    exact hev.exists
  obtain ⟨S, hS⟩ := hfin
  let K := S.sup Prod.snd + 1
  let E (q : ℕ) (p : ℕ × ℕ) := rootDegreeLargestSubtreeComplementEvent (q + 1) p.1 p.2
  let G (q : ℕ) := ⋃ p ∈ S, E q p
  have hGsub (q : ℕ) : G q ⊆ sizeEvent (q + 1) := by
    intro T hT
    obtain ⟨p, _, hp⟩ := Set.mem_iUnion₂.mp hT
    exact hp.1
  have hdisj (q : ℕ) : PairwiseDisjoint (↑S : Set (ℕ × ℕ)) (E q) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    rintro T ⟨_, t, rfl, ht, ht'⟩ ⟨_, u, hu, hu', hu''⟩
    obtain rfl := PlaneTree.toLocallyFinite_injective hu
    exact hij (Prod.ext (ht.symm.trans hu') (ht'.symm.trans hu''))
  have hG (q : ℕ) : ν (G q) = ∑ p ∈ S, ν (E q p) :=
    measure_biUnion_finset (hdisj q) (fun p _ => measurableSet_rootDegreeLargestSubtreeComplementEvent
      (q + 1) p.1 p.2)
  have hGlim : Tendsto (fun q : ℕ => (q : ℝ) * B q * (ν (G q)).toReal) l (𝓝 (∑ p ∈ S, f p)) := by
    have ht := tendsto_finsetSum S (fun p _ => normalized_complement_limit (μ₀ := μ₀) h p.1 p.2 r)
    apply ht.congr
    intro q
    rw [hG, ENNReal.toReal_sum (fun p _ => measure_ne_top ν (E q p)), Finset.mul_sum]
  have hlimit := hGlim.sub ((normalized_root_size_limit (μ₀ := μ₀) h hmean r).const_mul (1 - ε))
  refine ⟨K, ?_⟩
  filter_upwards [hlimit.eventually (lt_mem_nhds (sub_pos.mpr hS)),
    (eventually_gt_atTop (0 : ℕ)).filter_mono (show l ≤ atTop from inf_le_left)] with q hq hq0 hmass
  let Q : Measure Tree := rootModifiedCondSize μ₀.toMeasure μ.toMeasure (q + 1)
  let : IsProbabilityMeasure Q := isProbabilityMeasure_rootModifiedCondSize _ _ hmass
  have hQ : 1 - ε < (Q (G q)).toReal := by
    have hscale := mul_pos (Nat.cast_pos.mpr hq0) (h.pos q hq0)
    have hz := ENNReal.toReal_pos hmass (measure_ne_top ν (sizeEvent (q + 1)))
    change 0 < (q : ℝ) * B q * (ν (G q)).toReal -
      (1 - ε) * ((q : ℝ) * B q * (ν (sizeEvent (q + 1))).toReal) at hq
    have hn : (1 - ε) * (ν (sizeEvent (q + 1))).toReal < (ν (G q)).toReal := by
      apply lt_of_mul_lt_mul_left _ hscale.le
      linarith
    change 1 - ε < (ν[|sizeEvent (q + 1)] (G q)).toReal
    rw [ProbabilityTheory.cond_apply (measurableSet_sizeEvent _), inter_eq_right.mpr (hGsub q),
      ← ENNReal.div_eq_inv_mul, ENNReal.toReal_div, lt_div_iff₀ hz]
    exact hn
  rw [coe_rootModifiedPlaneTreeLaw μ _ hmass, measureReal_def, Measure.map_apply
    BGW.Looptrees.measurable_finiteTreeOrLeaf MeasurableSet.of_discrete]
  apply lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono
    (show BGW.Looptrees.finiteTreeOrLeaf ⁻¹' {t | K ≤ q - largestRootSubtreeSize t} ⊆ (G q)ᶜ from ?_)))
  · have hm : MeasurableSet (G q) := S.measurableSet_biUnion fun p _ =>
      measurableSet_rootDegreeLargestSubtreeComplementEvent (q + 1) p.1 p.2
    rw [measure_compl hm (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  · intro T hT hG
    obtain ⟨p, hp, _, t, rfl, _, ht⟩ := Set.mem_iUnion₂.mp hG
    change K ≤ q - largestRootSubtreeSize (BGW.Looptrees.finiteTreeOrLeaf t.toLocallyFinite) at hT
    rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] at hT
    have hpK : p.2 ≤ S.sup Prod.snd := Finset.le_sup hp
    simp only [Nat.add_sub_cancel] at ht
    omega

private theorem residual_tight {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in along (fun n =>
      rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0),
      (rootModifiedPlaneTreeLaw μ₀.toMeasure μ n : Measure PlaneTree).real
        {t | K ≤ n - 1 - largestRootSubtreeSize t} < ε := by
  classical
  let d := Scalar.latticeSpan μ
  choose K hK using fun r => residual_tight_on_residue h h0 hmean r hε
  refine ⟨(Finset.range d).sup K, ?_⟩
  have he := (eventually_all_finite (Finset.range d).finite_toSet).mpr
    (fun r _ => eventually_inf_principal.mp (hK r))
  have hs : Tendsto (fun n : ℕ => n - 1) atTop atTop := tendsto_sub_atTop_nat 1
  apply eventually_inf_principal.mpr
  filter_upwards [hs.eventually he, eventually_gt_atTop 0] with n hn hn0 hpos
  have hnS : n - 1 + 1 = n := by omega
  have hr : (n - 1) % d ∈ Finset.range d :=
    Finset.mem_range.mpr (Nat.mod_lt _ (Scalar.latticeSpan_pos h.critical h.nondegenerate))
  have hk := hn ((n - 1) % d) hr rfl (by simpa only [hnS] using hpos)
  rw [hnS] at hk
  apply lt_of_le_of_lt (measureReal_mono ?_) hk
  intro t ht
  exact (Finset.le_sup (f := K) hr).trans ht

private theorem rootDegree_pos_of_size {t : PlaneTree} (ht : 1 < t.size) :
    0 < t.rootDegree := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp [PlaneTree.size_node] at ht
    | cons t ts => simp

private theorem ordinary_weight_ne_zero_of_child {μ₀ μ : PMF ℕ} {t s : PlaneTree}
    (hs : s ∈ t.children) (ht : modifiedLaw μ₀ μ {t} ≠ 0) :
    bienaymeLaw μ.toMeasure {s.toLocallyFinite} ≠ 0 := by
  rw [modifiedLaw_singleton, rootModifiedLaw_toLocallyFinite] at ht
  rw [bienaymeLaw_toLocallyFinite]
  intro hz
  exact ht (by
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨s, hs, hz⟩), mul_zero])

private theorem dominant_admissible {μ₀ μ : PMF ℕ} {n m : ℕ}
    (hn : rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0) (hn' : 1 < n)
    (hm : (rootModifiedPlaneTreeLaw μ₀.toMeasure μ n : Measure PlaneTree)
      {t | largestRootSubtreeSize t = m} ≠ 0) :
    Admissible μ m := by
  classical
  let S : Set PlaneTree := {t | largestRootSubtreeSize t = m}
  let P : Measure PlaneTree := rootModifiedPlaneTreeLaw μ₀.toMeasure μ n
  have ht : ∃ t ∈ S, P {t} ≠ 0 := by
    by_contra! hz
    apply hm
    change P S = 0
    rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
    apply ENNReal.tsum_eq_zero.mpr
    intro t
    by_cases ht : t ∈ S
    · simp [Set.indicator_of_mem ht, hz t ht]
    · exact Set.indicator_of_notMem ht _
  obtain ⟨t, htS, htP⟩ := ht
  have hsize : t.size = n := by
    by_contra hn
    apply htP
    exact measure_mono_null (show {t} ⊆ {u | ¬ u.size = n} by rintro u rfl; exact hn)
      (ae_iff.mp (ae_size_rootModifiedPlaneTreeLaw μ n ‹_›))
  have htN : 0 < t.rootDegree := rootDegree_pos_of_size (hsize ▸ hn')
  have hchild := root_children_eq_dominant_concat htN
  have hmem : dominantRootSubtree t ∈ t.children := by rw [hchild]; simp
  have hpos : modifiedLaw μ₀ μ {t} ≠ 0 := by
    intro hz
    apply htP
    change (rootModifiedPlaneTreeLaw μ₀.toMeasure μ n : Measure PlaneTree) {t} = 0
    rw [← condModifiedLaw_eq μ₀ μ n hn]
    change ((modifiedLaw μ₀ μ)[|sizeSet n]) {t} = 0
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      inter_eq_right.mpr (Set.singleton_subset_iff.mpr (show t ∈ sizeSet n from hsize)), hz, mul_zero]
  have hdom : (dominantRootSubtree t).size = m := (size_dominantRootSubtree htN).trans htS
  intro hz
  exact ordinary_weight_ne_zero_of_child hmem hpos (measure_mono_null
    (Set.singleton_subset_iff.mpr ((toLocallyFinite_mem_sizeEvent_iff _ _).mpr hdom)) hz)

open scoped Classical in
private theorem norm_integral_le_of_size_fibers {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (M : X → ℕ) (hM : Measurable M)
    (g : X → ℝ) (hg : Integrable g P) (C : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (K : ℕ)
    (hC : ∀ x, ‖g x‖ ≤ C)
    (hK : ∀ m, K ≤ m → P {x | M x = m} ≠ 0 →
      ‖∫ x, g x ∂P[|{x | M x = m}]‖ ≤ ε) :
    ‖∫ x, g x ∂P‖ ≤ ε + C * (P {x | M x < K}).toReal := by
  let S : ℕ → Set X := fun m => {x | M x = m}
  let G : Set X := {x | K ≤ M x}
  have hS (m : ℕ) : MeasurableSet (S m) := hM (measurableSet_singleton m)
  have hG : MeasurableSet G := hM (MeasurableSet.of_discrete : MeasurableSet (Ici K))
  have hUnion : (⋃ m : Ici K, S m) = G := by
    ext x
    simp only [S, G, mem_iUnion, mem_ofPred_eq, Subtype.exists, mem_Ici]
    exact ⟨fun ⟨m, hm, hx⟩ => hx ▸ hm, fun hx => ⟨M x, hx, rfl⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint (fun m : Ici K => S m)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext (hi.symm.trans hj))
  have hnorm := hasSum_integral_iUnion (μ := P) (f := g)
    (fun m : Ici K => hS m) hdisj hg.integrableOn
  have hmass : HasSum (fun m : Ici K => (P (S m)).toReal) (P G).toReal := by
    have hsum := hasSum_integral_iUnion (μ := P) (f := fun _ : X => (1 : ℝ))
      (fun m : Ici K => hS m) hdisj (integrable_const 1).integrableOn
    simpa [hUnion, integral_const, measureReal_def] using hsum
  have hterm (m : Ici K) : ‖∫ x in S m, g x ∂P‖ ≤ ε * (P (S m)).toReal := by
    by_cases hm : P (S m) = 0
    · rw [Measure.restrict_eq_zero.mpr hm]
      simp [hm]
    · have hcond := hK m m.2 hm
      have hreal := (ENNReal.toReal_pos hm (measure_ne_top P _))
      change ‖∫ x, g x ∂P[|S m]‖ ≤ ε at hcond
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_inv, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hreal,
        mul_comm, ← div_eq_mul_inv, div_le_iff₀ hreal] at hcond
      exact hcond
  have hgood : ‖∫ x in G, g x ∂P‖ ≤ ε := by
    rw [← hUnion, ← hnorm.tsum_eq]
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
        (hmass.summable.mul_left ε)
    · refine (Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
          (hmass.summable.mul_left ε)) (hmass.summable.mul_left ε)).trans ?_
      rw [tsum_mul_left, hmass.tsum_eq]
      exact mul_le_of_le_one_right hε (by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := G)))
  have hbad : ‖∫ x in Gᶜ, g x ∂P‖ ≤ C * (P {x | M x < K}).toReal := by
    have he : Gᶜ = {x | M x < K} := by ext x; simp [G]
    rw [← he]
    exact norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top P _)
      (ae_of_all _ hC)
  rw [← integral_add_compl hG hg]
  exact (norm_add_le _ _).trans (add_le_add hgood hbad)


private theorem dominant_map_limit {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal)
    (F : ℕ → PlaneTree → E) {Q : ProbabilityMeasure E}
    (hF : Tendsto (fun m => (BGW.Looptrees.exactPlaneTreeLaw μ m).map (F m))
      (along (Admissible μ)) (𝓝 Q)) :
    Tendsto (fun n => (rootModifiedPlaneTreeLaw μ₀.toMeasure μ n).map (fun t =>
      F (dominantRootSubtree t).size (dominantRootSubtree t)))
      (along fun n => rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0) (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let I := ∫ x, f x ∂(Q : Measure E)
  have hI : ‖I‖ ≤ ‖f‖ := by
    simpa [I] using (norm_integral_le_of_norm_le_const
      (μ := (Q : Measure E)) (ae_of_all _ f.norm_coe_le_norm))
  let A (t : PlaneTree) := F (dominantRootSubtree t).size (dominantRootSubtree t)
  let g (t : PlaneTree) := f (A t) - I
  have hg (t : PlaneTree) : ‖g t‖ ≤ 2 * ‖f‖ :=
    (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (A t)])
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hF f
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (eventually_inf_principal.mp
    (Metric.tendsto_nhds.mp htest (ε / 2) (half_pos hε)))
  let δ := ε / (2 * (1 + 2 * ‖f‖))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := residual_tight h h0 hmean hδ
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_inf_principal.mp hK, eventually_ge_atTop (K + J + 2)]
    with n hnK hn hpos
  let P : Measure PlaneTree := rootModifiedPlaneTreeLaw μ₀.toMeasure μ n
  let : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hbad : (P {t | largestRootSubtreeSize t < J}).toReal < δ := by
    refine lt_of_le_of_lt (measureReal_mono ?_) (hnK hpos)
    intro t ht
    change largestRootSubtreeSize t < J at ht
    change K ≤ n - 1 - largestRootSubtreeSize t
    omega
  have hint (R : Measure PlaneTree) [IsProbabilityMeasure R] :
      Integrable (fun t => f (A t)) R :=
    Integrable.of_bound (f.continuous.measurable.comp measurable_from_top).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun t => f.norm_coe_le_norm (A t))
  have hgood (m : ℕ) (hmJ : J ≤ m) (hmP : P {t | largestRootSubtreeSize t = m} ≠ 0) :
      ‖∫ t, g t ∂P[|{t | largestRootSubtreeSize t = m}]‖ ≤ ε / 2 := by
    let S : Set PlaneTree := {t | largestRootSubtreeSize t = m}
    let R := P[|S]
    let : IsProbabilityMeasure R := cond_isProbabilityMeasure hmP
    have hm := dominant_admissible hpos (by omega) hmP
    have hcond := cond_dominantRootSubtree_rootModifiedPlaneTreeLaw μ hm hmP
    have hsize : ∀ᵐ t ∂R, t.size = n := by
      exact (ae_size_rootModifiedPlaneTreeLaw μ n hpos).filter_mono
        ProbabilityTheory.cond_absolutelyContinuous.ae_le
    have he : ∫ t, f (A t) ∂R =
        ∫ x, f x ∂((BGW.Looptrees.exactPlaneTreeLaw μ m).map (F m) : Measure E) := by
      calc
        _ = ∫ t, f (F m (dominantRootSubtree t)) ∂R := by
          apply integral_congr_ae
          filter_upwards [ae_cond_mem (μ := P) (s := S) MeasurableSet.of_discrete, hsize] with t ht ht'
          have htN : 0 < t.rootDegree := rootDegree_pos_of_size (ht' ▸ (by omega : 1 < n))
          simp only [A, size_dominantRootSubtree htN, show largestRootSubtreeSize t = m from ht]
        _ = ∫ t, f (F m t) ∂R.map dominantRootSubtree := by
          symm
          exact integral_map measurable_from_top.aemeasurable
            (f.continuous.measurable.comp measurable_from_top).aestronglyMeasurable
        _ = _ := by
          rw [show R.map dominantRootSubtree = _ from hcond]
          symm
          exact integral_map measurable_from_top.aemeasurable
            f.continuous.measurable.aestronglyMeasurable
    change ‖∫ t, f (A t) - I ∂R‖ ≤ _
    rw [integral_sub (hint R) (integrable_const I), integral_const, probReal_univ, one_smul, he]
    exact (by simpa only [Real.dist_eq, Real.norm_eq_abs, I] using (hJ m hmJ hm).le)
  have hb := norm_integral_le_of_size_fibers P largestRootSubtreeSize measurable_from_top
    g ((hint P).sub (integrable_const I)) (2 * ‖f‖) (half_pos hε).le J hg hgood
  change ‖∫ t, f (A t) - I ∂P‖ ≤ _ at hb
  rw [integral_sub (hint P) (integrable_const I), integral_const, probReal_univ, one_smul] at hb
  change dist (∫ x, f x ∂P.map A) I < ε
  rw [integral_map measurable_from_top.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    dist_eq_norm]
  have hδ' := (lt_div_iff₀ (show 0 < 2 * (1 + 2 * ‖f‖) by positivity)).mp hbad
  nlinarith [ENNReal.toReal_nonneg (a := P {t | largestRootSubtreeSize t < J})]

private theorem treeHeight_le_of_children (t : PlaneTree) (a : ℕ)
    (h : ∀ s ∈ t.children, s.treeHeight + 1 ≤ a) : t.treeHeight ≤ a := by
  cases t with
  | node ts =>
    rw [PlaneTree.treeHeight_eq_vertices_sup]
    apply Finset.sup_le
    intro u hu
    have hu' := List.mem_toFinset.mp hu
    rw [PlaneTree.vertices_node, List.mem_cons, List.mem_flatten] at hu'
    rcases hu' with rfl | ⟨_, hw, hu⟩
    · exact Nat.zero_le _
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact Nat.add_le_add_right ((PlaneTree.mem_vertices_iff _ _).mp hv |>
        PlaneTree.vertex_length_le_treeHeight) 1 |>.trans
          (h _ (by simpa only [PlaneTree.children_node] using List.getElem_mem hi))

private theorem dominant_height_bounds {t : PlaneTree} (ht : 0 < t.rootDegree) :
    (dominantRootSubtree t).treeHeight ≤ t.treeHeight ∧
      t.treeHeight ≤ (dominantRootSubtree t).treeHeight + (t.size - (dominantRootSubtree t).size) := by
  let s := dominantRootSubtree t
  let pre := dominantRootPrefix t
  let post := dominantRootSuffix t
  change s.treeHeight ≤ t.treeHeight ∧ t.treeHeight ≤ s.treeHeight + (t.size - s.size)
  have hc : t.children = pre ++ s :: post := root_children_eq_dominant_concat ht
  have hs : s ∈ t.children := by rw [hc]; simp
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
  have hfr : t.fringe? [i] = some s := by
    cases t with
    | node ts => simpa [PlaneTree.fringe?_node_cons] using hi
  refine ⟨(Nat.le_add_left _ _).trans (PlaneTree.treeHeight_fringe_add_le hfr), ?_⟩
  have hsize : t.size = (pre.map PlaneTree.size).sum + s.size + (post.map PlaneTree.size).sum + 1 := by
    have he := congrArg PlaneTree.size (PlaneTree.node_children t).symm
    rw [PlaneTree.size_node, hc] at he
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at he
    omega
  have hsum (xs : List ℕ) {n : ℕ} (hn : n ∈ xs) : n ≤ xs.sum := by
    induction xs with
    | nil => simp at hn
    | cons a xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hn with rfl | h
      · exact Nat.le_add_right _ _
      · exact (ih h).trans (Nat.le_add_left _ _)
  apply treeHeight_le_of_children
  intro u hu
  rw [hc, List.mem_append, List.mem_cons] at hu
  rcases hu with hu | rfl | hu
  · have := hsum (pre.map PlaneTree.size) (List.mem_map_of_mem hu)
    have := height_le_size_pred u
    omega
  · omega
  · have := hsum (post.map PlaneTree.size) (List.mem_map_of_mem hu)
    have := height_le_size_pred u
    omega

open BGW.StableTrees.LeafConditioning in
private theorem ordinary_height_limit {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) :
    Tendsto (fun m => (BGW.Looptrees.exactPlaneTreeLaw μ m).map
      (fun t => B m / m * (t.treeHeight : ℝ)))
      (along (Admissible μ)) (𝓝 ((excLaw α).map fun p => ⨆ s, p.2 s)) := by
  classical
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hqa : ∀ᶠ k in atTop, Admissible μ (q k) := hq.eventually
    ((eventually_principal.mpr fun _ h => h).filter_mono inf_le_right)
  obtain ⟨k₀, hk₀⟩ := hqa.exists
  let q' k := if Admissible μ (q k) then q k else q k₀
  have hqeq : q =ᶠ[atTop] q' := hqa.mono fun k hk => (ite_eq_left hk).symm
  have hq'top := (hq.mono_right (show along (Admissible μ) ≤ atTop from inf_le_left)).congr' hqeq
  have hq'a (k : ℕ) : Admissible μ (q' k) := by
    dsimp [q']
    split <;> assumption
  let M : D 1 ℝ × C(unitInterval, ℝ) × C(unitInterval, ℝ) → ℝ := fun p => ⨆ s, p.2.1 s
  have hM : Continuous M := continuous_heightMaximum.comp continuous_snd.fst
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ordinary_coding_limit h hq'top hq'a) hM
  have htarget : (excTripleLaw α).map M = (excLaw α).map (fun p => ⨆ s, p.2 s) := by
    apply Subtype.ext
    exact Measure.map_map hM.measurable (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))
  rw [htarget] at hlim
  apply hlim.congr'
  filter_upwards [hqeq] with k hk
  apply Subtype.ext
  rw [Function.comp_apply, hk]
  have hm : 0 < q' k := by
    by_contra hm
    exact hq'a k (by simp [show q' k = 0 by omega, sizeEvent_zero])
  refine (Measure.map_map hM.measurable measurable_from_top).trans ?_
  congr 1
  funext t
  exact scaled_heightMaximum t _ (div_nonneg (h.pos _ hm).le (Nat.cast_nonneg _))

private theorem error_probability_of_bounded_residual {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal)
    {q : ℕ → ℕ} (hq : Tendsto q atTop (along fun n =>
      rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0))
    (e : ℕ → PlaneTree → ℝ)
    (he : ∀ K ε, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : PlaneTree,
      t.size = n → n - 1 - largestRootSubtreeSize t < K → e n t ≤ ε) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k => (rootModifiedPlaneTreeLaw μ₀.toMeasure μ (q k) : Measure PlaneTree).real
      {t | ε < e (q k) t}) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨K, hK⟩ := residual_tight h h0 hmean hδ
  have htop : Tendsto q atTop atTop := hq.mono_right inf_le_left
  have hp : ∀ᶠ k in atTop, rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent (q k)) ≠ 0 :=
    hq.eventually ((eventually_principal.mpr fun _ h => h).filter_mono inf_le_right)
  filter_upwards [hq.eventually hK, htop.eventually (he K ε hε), hp] with k hk he' hp
  let P : Measure PlaneTree := rootModifiedPlaneTreeLaw μ₀.toMeasure μ (q k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (measureReal_nonneg (μ := P))]
  refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)) hk
  filter_upwards [ae_size_rootModifiedPlaneTreeLaw μ (q k) hp] with t ht ht'
  exact Nat.le_of_not_gt (fun hsmall => (not_lt_of_ge (he' t ht hsmall)) ht')

private theorem scaled_height_limit_seq {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal)
    {q : ℕ → ℕ} (hq : Tendsto q atTop (along fun n =>
      rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0)) :
    Tendsto (fun k => (rootModifiedPlaneTreeLaw μ₀.toMeasure μ (q k)).map
      (fun t => B (q k) / q k * (t.treeHeight : ℝ))) atTop
      (𝓝 ((excLaw α).map fun p => ⨆ s, p.2 s)) := by
  let P := rootModifiedPlaneTreeLaw μ₀.toMeasure μ
  let s := dominantRootSubtree
  let X (t : PlaneTree) := B (s t).size / (s t).size * ((s t).treeHeight : ℝ)
  let Y (n : ℕ) (t : PlaneTree) := B n / B (s t).size * ((s t).size : ℝ) / n
  let Z (n : ℕ) (t : PlaneTree) := B n / n * (t.treeHeight : ℝ)
  let M := (excLaw α).map fun p => ⨆ s, p.2 s
  have hX : Tendsto (fun k => (P (q k)).map X) atTop (𝓝 M) :=
    (dominant_map_limit h h0 hmean (fun m t => B m / m * (t.treeHeight : ℝ))
      (ordinary_height_limit h)).comp hq
  have hY (ε : ℝ) (hε : 0 < ε) : Tendsto (fun k => (P (q k) : Measure PlaneTree).real
      {t | ε < dist (Y (q k) t) 1}) atTop (𝓝 0) := by
    apply error_probability_of_bounded_residual h h0 hmean hq (fun n t => dist (Y n t) 1) _ ε hε
    intro K η hη
    have hr (a : ℕ) : Tendsto (fun n : ℕ =>
        B n / B (n - a) * (((n - a : ℕ) : ℝ) / n)) atTop (𝓝 1) := by
      have hh := (Scalar.tendsto_div_of_tendsto_div h one_pos (sub_size_ratio a)).mul
        (sub_size_ratio a)
      simpa only [Real.one_rpow, one_mul] using hh
    have hev := (eventually_all_finite (Finset.range (K + 1)).finite_toSet).mpr
      (fun a _ => Metric.tendsto_nhds.mp (hr a) η hη)
    filter_upwards [hev, eventually_ge_atTop 2] with n hn hn' t ht htK
    have hrt : 0 < t.rootDegree := rootDegree_pos_of_size (ht ▸ (by omega : 1 < n))
    have hst : (s t).size = largestRootSubtreeSize t := size_dominantRootSubtree hrt
    have hb := largest_le_pred_size t
    let a := n - (s t).size
    have ha : a ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by dsimp [a]; omega)
    have hsa : n - a = (s t).size := by dsimp [a]; omega
    exact (by simpa only [hsa, Y, mul_div_assoc] using (hn a ha).le)
  have hXY := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error
    (fun k => P (q k)) (X := fun _ => X) (Y := fun k => Y (q k))
    (fun _ => measurable_from_top) (fun _ => measurable_from_top) hX hY
  let mulPair : ℝ × ℝ → ℝ := fun p => p.1 * p.2
  have hmul : Continuous mulPair := continuous_fst.mul continuous_snd
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hXY hmul
  have hid : (M.map fun x => (x, (1 : ℝ))).map mulPair = M := by
    apply Subtype.ext
    have hmap := Measure.map_map (μ := (M : Measure ℝ)) hmul.measurable
      (measurable_id.prodMk (measurable_const (a := (1 : ℝ))))
    simpa [mulPair, Function.comp_def, Measure.map_id] using hmap
  rw [hid] at hlim
  have hprod : Tendsto (fun k => (P (q k)).map (fun t => X t * Y (q k) t)) atTop (𝓝 M) := by
    apply hlim.congr
    intro k
    apply Subtype.ext
    exact Measure.map_map hmul.measurable measurable_from_top
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability (fun k => P (q k))
    (F := fun k => Z (q k)) (G := fun k t => X t * Y (q k) t)
    (fun _ => measurable_from_top) (fun _ => measurable_from_top) _ hprod
  intro ε hε
  apply error_probability_of_bounded_residual h h0 hmean hq
    (fun n t => dist (Z n t) (X t * Y n t)) _ ε hε
  intro K η hη
  have hb := (Survival.tendsto_B_div_n h).mul_const (K : ℝ)
  have hs : ∀ᶠ n in atTop, B n / (n : ℝ) * (K : ℝ) ≤ η := by
    rw [zero_mul] at hb
    exact hb.eventually_le_const hη
  filter_upwards [hs, eventually_ge_atTop 2] with n hn hn' t ht htK
  have hrt : 0 < t.rootDegree := rootDegree_pos_of_size (ht ▸ (by omega : 1 < n))
  have hst : (s t).size = largestRootSubtreeSize t := size_dominantRootSubtree hrt
  have hsb := largest_le_pred_size t
  have ha : t.size - (s t).size ≤ K := by omega
  have hh := dominant_height_bounds hrt
  have hx : X t * Y n t = B n / n * ((s t).treeHeight : ℝ) := by
    dsimp [X, Y]
    field_simp [Nat.cast_ne_zero.mpr (s t).size_pos.ne', (h.pos _ (s t).size_pos).ne']

  have hnB : 0 ≤ B n / (n : ℝ) := div_nonneg (h.pos n (by omega)).le (Nat.cast_nonneg n)
  have hdiff : (t.treeHeight : ℝ) - (s t).treeHeight ≤ K := by
    have hh' : t.treeHeight ≤ (s t).treeHeight + K := hh.2.trans (Nat.add_le_add_left ha _)
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast hh')
  change dist (B n / n * (t.treeHeight : ℝ)) (X t * Y n t) ≤ η
  rw [hx, Real.dist_eq, ← mul_sub, abs_of_nonneg
    (mul_nonneg hnB (sub_nonneg.mpr (Nat.cast_le.mpr hh.1)))]
  exact (mul_le_mul_of_nonneg_left hdiff hnB).trans hn

/-- Remark 5.9: convergence of the rescaled height to the positive excursion maximum. -/
theorem remark5_9_height {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B)
    (h0 : μ₀ 0 = 0) (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    ConvergesInLaw (fun n => (condModifiedLaw μ₀ μ n).map fun t =>
        B n / n * (t.treeHeight : ℝ))
      (along fun n => modifiedLaw μ₀ μ (sizeSet n) ≠ 0)
      ((excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))).map fun p => ⨆ s, p.2 s) ∧
      ∀ᵐ p ∂(excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))), 0 < ⨆ s, p.2 s := by
  refine ⟨?_, ae_heightMaximum_pos h⟩
  have hlim : Tendsto (fun n => (rootModifiedPlaneTreeLaw μ₀.toMeasure μ n).map
      (fun t => B n / n * (t.treeHeight : ℝ)))
      (along fun n => rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0)
      (𝓝 ((excLaw α).map fun p => ⨆ s, p.2 s)) :=
    Filter.tendsto_iff_seq_tendsto.mpr fun _ hq => scaled_height_limit_seq h h0 hmean hq
  intro f
  simp only [modifiedLaw_size]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f).congr' ?_
  apply eventually_inf_principal.mpr
  filter_upwards with n hn
  rw [ProbabilityMeasure.toMeasure_map, condModifiedLaw_eq μ₀ μ n hn]

/-- Along weakly convergent probability measures, the mass outside a large ball is eventually small. -/
theorem weak_distance_tail {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} {Q : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto Q l (𝓝 ν)) (z : X) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ᶠ i in l, (Q i : Measure X) {x | (R : ℝ) ≤ dist x z} < ε := by
  let S (R : ℕ) : Set X := {x | (R : ℝ) ≤ dist x z}
  have hclosed (R : ℕ) : IsClosed (S R) :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hmono : Antitone S := by
    intro i j hij x hx
    exact (Nat.cast_le.mpr hij : (i : ℝ) ≤ j).trans hx
  have hempty : ⋂ R, S R = ∅ := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hx.elim⟩
    obtain ⟨R, hR⟩ := exists_nat_gt (dist x z)
    exact (not_le_of_gt hR (Set.mem_iInter.mp hx R)).elim
  have hlim := tendsto_measure_iInter_atTop (μ := (ν : Measure X))
    (fun R => (hclosed R).measurableSet.nullMeasurableSet) hmono
      ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨R, hR⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨R, ?_⟩
  exact eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (hclosed R)).trans_lt hR)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun i =>
      prob_le_one (μ := (Q i : Measure X)) (s := S R)))

private theorem weak_compact_contours {Q : ℕ → ProbabilityMeasure C(unitInterval, ℝ)}
    {ν : ProbabilityMeasure C(unitInterval, ℝ)} (h : Tendsto Q atTop (𝓝 ν))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set C(unitInterval, ℝ), IsCompact K ∧
      ∀ k, (Q k : Measure C(unitInterval, ℝ)).real Kᶜ ≤ δ := by
  have hc : IsCompact (closure (Set.range Q)) :=
    h.isCompact_insert_range.closure.of_isClosed_subset isClosed_closure
      (closure_mono (Set.subset_insert _ _))
  have ht := isTightMeasureSet_of_isCompact_closure hc
  obtain ⟨K, hK, hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨K, hK, fun k => ?_⟩
  have hh := hμ (Q k : Measure C(unitInterval, ℝ)) ⟨Q k, Set.mem_range_self k, rfl⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hδ.le)

private theorem compact_contour_controls {K : Set C(unitInterval, ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R δ : ℝ, 0 ≤ R ∧ 0 < δ ∧
      ∀ f ∈ K, ‖f‖ ≤ R ∧ ∀ x y : unitInterval, |(x : ℝ) - y| < δ → |f x - f y| < ε := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  have hc : Continuous (fun p : C(unitInterval, ℝ) × unitInterval => p.1 p.2) := by fun_prop
  have hU := (hK.prod isCompact_univ).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, hUδ⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  refine ⟨max R 0, δ, le_max_right _ _, hδ, fun f hf => ⟨?_, ?_⟩⟩
  · have hh := Metric.mem_closedBall.mp (hR hf)
    rw [dist_zero_right] at hh
    exact hh.trans (le_max_left _ _)
  · intro x y hxy
    exact (by
      simpa only [Real.dist_eq] using hUδ (x := (f, x)) ⟨hf, mem_univ _⟩ (y := (f, y))
        ⟨hf, mem_univ _⟩ (by rwa [dist_prod_same_left, Subtype.dist_eq, Real.dist_eq]))

private theorem root_walk_distance {t : PlaneTree} (ht : 0 < t.rootDegree) {b : ℝ} (hb : 0 < b) :
    let s := dominantRootSubtree t
    let r := t.size - s.size
    dist (lukPath t b) (lukPath s b) ≤ ((r : ℝ) + 1) / t.size + (r : ℝ) / b := by
  let s := dominantRootSubtree t
  let pre := ((t.rootDegree : ℤ) - 1) :: PlaneForest.increments (dominantRootPrefix t)
  let suf := PlaneForest.increments (dominantRootSuffix t)
  let y := s.increments
  have hw : t.increments = pre ++ y ++ suf := by
    simpa only [pre, y, s, suf, List.cons_append, List.append_assoc] using
      increments_eq_dominantRoot_concat ht
  have hx : IsTreeExcursion (pre ++ y ++ suf) := hw ▸ PlaneTree.isTreeExcursion_increments t
  have hlen : (pre ++ y ++ suf).length = t.size := by rw [← hw, t.length_increments]
  have hrlen : pre.length + suf.length = t.size - s.size := by
    simp only [List.length_append, y, PlaneTree.length_increments] at hlen
    omega
  obtain ⟨σ, _, hσ, hh⟩ := ModifiedTree.exists_block_timeChange pre y suf hx
    (PlaneTree.isTreeExcursion_increments s) (Nat.succ_le_succ (Nat.zero_le _)) b hb
  change dist (stepPath t.increments b) (stepPath y b) ≤ _
  rw [dist_eq_j1Dist]
  apply (j1Dist_le_timeChange_cost zero_le_one _ _ σ).trans
  apply max_le
  · apply ciSup_le
    intro x
    rw [hlen, hrlen, Nat.cast_add, Nat.cast_one] at hσ
    exact (hσ x).trans (le_add_of_nonneg_right (by positivity))
  · apply ciSup_le
    intro x
    rw [← hw, hrlen] at hh
    exact (hh x).trans (le_add_of_nonneg_left (by positivity))

private theorem lukPath_scale_distance (t : PlaneTree) {a b R : ℝ} (ha : a ≠ 0)
    (hR : dist (lukPath t a) (ofContinuous (ContinuousMap.const _ 0)) ≤ R) :
    dist (lukPath t a) (lukPath t b) ≤ |a / b - 1| * R := by
  apply (dist_le_iSup_dist _ _).trans
  apply ciSup_le
  intro x
  have hx := (ModifiedTree.abs_eval_le_dist_zero (lukPath t a) x).trans hR
  have he : lukPath t b x = (a / b) * lukPath t a x := by
    change _ / b = a / b * (_ / a)
    rw [div_mul_div_comm, mul_comm a, mul_div_mul_right _ _ ha]
  rw [Real.dist_eq, he, show lukPath t a x - (a / b) * lukPath t a x =
      -(a / b - 1) * lukPath t a x by ring, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

open BGW.StableTrees.LeafConditioning in
private theorem ordinary_walkContour_limit {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) :
    Tendsto (fun m => (BGW.Looptrees.exactPlaneTreeLaw μ m).map
      (fun t => (lukPath t (B m), (B m / m) • t.contourFunction)))
      (along (Admissible μ)) (𝓝 (excLaw α)) := by
  classical
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hqa : ∀ᶠ k in atTop, Admissible μ (q k) := hq.eventually
    ((eventually_principal.mpr fun _ h => h).filter_mono inf_le_right)
  obtain ⟨k₀, hk₀⟩ := hqa.exists
  let q' k := if Admissible μ (q k) then q k else q k₀
  have hqeq : q =ᶠ[atTop] q' := hqa.mono fun k hk => (ite_eq_left hk).symm
  have hq'top := (hq.mono_right (show along (Admissible μ) ≤ atTop from inf_le_left)).congr' hqeq
  have hq'a (k : ℕ) : Admissible μ (q' k) := by
    dsimp [q']
    split <;> assumption
  let proj : D 1 ℝ × C(unitInterval, ℝ) × C(unitInterval, ℝ) → D 1 ℝ × C(unitInterval, ℝ) :=
    fun p => (p.1, p.2.2)
  have hc : Continuous proj := continuous_fst.prodMk continuous_snd.snd
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ordinary_coding_limit h hq'top hq'a) hc
  have hl' : (excTripleLaw α).map proj = excLaw α := by
    apply Subtype.ext
    have hh := Measure.map_map (μ := (excLaw α : Measure _)) hc.measurable
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))
    simpa [excTripleLaw, ProbabilityMeasure.toMeasure_map, proj, Function.comp_def, Measure.map_id] using hh
  rw [hl'] at hl
  apply hl.congr'
  filter_upwards [hqeq] with k hk
  apply Subtype.ext
  rw [Function.comp_apply, hk]
  exact Measure.map_map hc.measurable measurable_from_top

private theorem fixed_offsets {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ Finset.range (K + 1),
      |B (n - a) / B n - 1| < ε ∧
        |B n / B (n - a) * (((n - a : ℕ) : ℝ) / n) - 1| < ε := by
  apply (eventually_all_finite (Finset.range (K + 1)).finite_toSet).mpr
  intro a _
  have hr := Scalar.tendsto_div_of_tendsto_div h one_pos (sub_size_ratio a)
  have hr' : Tendsto (fun n => B n / B (n - a)) atTop (𝓝 1) := by simpa using hr
  have h₁ := hr'.inv₀ one_ne_zero
  have h₂ := hr'.mul (sub_size_ratio a)
  simpa only [Real.dist_eq, inv_div, inv_one, mul_one] using
    (Metric.tendsto_nhds.mp h₁ ε hε).and (Metric.tendsto_nhds.mp h₂ ε hε)

private theorem modified_walkContour_limit_seq {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal)
    {q : ℕ → ℕ} (hq : Tendsto q atTop (along fun n =>
      rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0)) :
    Tendsto (fun k => (rootModifiedPlaneTreeLaw μ₀.toMeasure μ (q k)).map
      (fun t => (lukPath t (B (q k)), (B (q k) / q k) • t.contourFunction))) atTop
      (𝓝 (excLaw α)) := by
  let P (k : ℕ) := rootModifiedPlaneTreeLaw μ₀.toMeasure μ (q k)
  let s := dominantRootSubtree
  let U (t : PlaneTree) := (lukPath (s t) (B (s t).size),
    (B (s t).size / (s t).size) • (s t).contourFunction)
  let V (k : ℕ) (t : PlaneTree) :=
    (lukPath t (B (q k)), (B (q k) / q k) • t.contourFunction)
  have hU : Tendsto (fun k => (P k).map U) atTop (𝓝 (excLaw α)) :=
    (dominant_map_limit h h0 hmean (fun m t =>
      (lukPath t (B m), (B m / m) • t.contourFunction)) (ordinary_walkContour_limit h)).comp hq
  have hwalk : Tendsto (fun k => (P k).map (fun t => (U t).1)) atTop
      (𝓝 ((excLaw α).map Prod.fst)) :=
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hU continuous_fst).congr
      (fun k => Subtype.ext (Measure.map_map measurable_fst measurable_from_top))
  have hcontour : Tendsto (fun k => (P k).map (fun t => (U t).2)) atTop
      (𝓝 ((excLaw α).map Prod.snd)) :=
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hU continuous_snd).congr
      (fun k => Subtype.ext (Measure.map_map measurable_snd measurable_from_top))
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P
    (F := V) (G := fun _ => U) (fun _ => measurable_from_top) (fun _ => measurable_from_top) _ hU
  intro η hη
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let z : D 1 ℝ := ofContinuous (ContinuousMap.const _ 0)
  obtain ⟨R, hR⟩ := weak_distance_tail hwalk z (ENNReal.ofReal_pos.mpr (show 0 < δ / 4 by positivity))
  obtain ⟨T, hT, hprobT⟩ := weak_compact_contours hcontour (show 0 < δ / 4 by positivity)
  obtain ⟨Rc, γ, hRc, hγ, hcontrols⟩ := compact_contour_controls hT (show 0 < η / 4 by positivity)
  obtain ⟨K, hK⟩ := residual_tight h h0 hmean (show 0 < δ / 4 by positivity)
  let θ := η / (4 * (1 + (R : ℝ) + Rc))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have htop : Tendsto q atTop atTop := hq.mono_right inf_le_left
  have hpos : ∀ᶠ k in atTop, rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent (q k)) ≠ 0 :=
    hq.eventually ((eventually_principal.mpr fun _ h => h).filter_mono inf_le_right)
  have hscale := (Survival.tendsto_B_div_n h).mul_const ((K : ℝ) + 1)
  have hscale' : ∀ᶠ n in atTop, B n / (n : ℝ) * ((K : ℝ) + 1) < η / 4 := by
    rw [zero_mul] at hscale
    exact hscale.eventually (gt_mem_nhds (by positivity))
  have hwalk' : ∀ᶠ n : ℕ in atTop, ((K : ℝ) + 1) / n + (K : ℝ) / B n < η / 2 := by
    have hl := (tendsto_natCast_atTop_atTop.const_div_atTop ((K : ℝ) + 1)).add
      ((Scalar.tendsto_atTop h).const_div_atTop (K : ℝ))
    rw [zero_add] at hl
    exact hl.eventually (gt_mem_nhds (half_pos hη))
  obtain ⟨J, hJ⟩ := exists_nat_gt ((6 * (K : ℝ) + 1) / γ)
  filter_upwards [hR, hq.eventually hK, hpos,
    htop.eventually ((fixed_offsets h K hθ).and (hscale'.and hwalk')),
    htop.eventually (eventually_ge_atTop (K + J + 2))] with k hkR hkK hk hk' hklarge
  let n := q k
  let G : Set PlaneTree := {t | K ≤ n - 1 - largestRootSubtreeSize t}
  let Dbad : Set PlaneTree := {t | (R : ℝ) ≤ dist (U t).1 z}
  let Cbad : Set PlaneTree := {t | (U t).2 ∉ T}
  have hwbad : (P k : Measure PlaneTree).real Dbad < δ / 4 := by
    change ((P k : Measure PlaneTree).map (fun t => (U t).1)) {x | (R : ℝ) ≤ dist x z} < _ at hkR
    have hm : MeasurableSet {x : D 1 ℝ | (R : ℝ) ≤ dist x z} :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
    rw [Measure.map_apply measurable_from_top hm] at hkR
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hkR |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hcbad : (P k : Measure PlaneTree).real Cbad ≤ δ / 4 := by
    have hh := hprobT k
    rw [ProbabilityMeasure.toMeasure_map, measureReal_def, Measure.map_apply measurable_from_top
      hT.isClosed.measurableSet.compl] at hh
    exact hh
  have hbad : {t | η < dist (V k t) (U t)} ≤ᵐ[(P k : Measure PlaneTree)] G ∪ Dbad ∪ Cbad := by
    filter_upwards [ae_size_rootModifiedPlaneTreeLaw μ n hk] with t ht htbig
    by_contra hb
    have htK : n - 1 - largestRootSubtreeSize t < K :=
      Nat.lt_of_not_ge (fun h => hb (Or.inl (Or.inl h)))
    have hd : dist (U t).1 z ≤ R :=
      le_of_lt (lt_of_not_ge (fun h => hb (Or.inl (Or.inr h))))
    have hc : (U t).2 ∈ T := by by_contra hn; exact hb (Or.inr hn)
    have hrt : 0 < t.rootDegree := rootDegree_pos_of_size (ht ▸ (by omega : 1 < n))
    have hst : (s t).size = largestRootSubtreeSize t := size_dominantRootSubtree hrt
    have hsb := largest_le_pred_size t
    let a := n - (s t).size
    have ha : a ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by dsimp [a]; omega)
    have hsa : n - a = (s t).size := by dsimp [a]; omega
    have ha' : a ≤ K := by have := Finset.mem_range.mp ha; omega
    have hs2 : 1 < (s t).size := by dsimp [a] at ha'; omega
    obtain ⟨hrw, hrc⟩ := hk'.1 a ha
    rw [hsa] at hrw hrc
    have hnB : 0 < B n := h.pos n (by omega)
    have hwalk₁ := root_walk_distance hrt hnB
    change dist (lukPath t (B n)) (lukPath (s t) (B n)) ≤ _ at hwalk₁
    rw [ht] at hwalk₁
    have hwalk₂ := lukPath_scale_distance (s t) (b := B n) (h.pos _ (s t).size_pos).ne' hd
    have hwalkV : dist (V k t).1 (U t).1 ≤ η := by
      have hh := dist_triangle (lukPath t (B n)) (lukPath (s t) (B n)) (U t).1
      rw [dist_comm (lukPath (s t) (B n)) ((U t).1)] at hh
      have hbound : ((a : ℝ) + 1) / n + (a : ℝ) / B n ≤
          ((K : ℝ) + 1) / n + (K : ℝ) / B n :=
        add_le_add (div_le_div_of_nonneg_right (by gcongr)
          (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right (Nat.cast_le.mpr ha') hnB.le)
      have hd' := (lt_div_iff₀ (show 0 < 4 * (1 + (R : ℝ) + Rc) by positivity)).mp hrw
      change dist (lukPath t (B n)) (U t).1 ≤ η
      change dist (lukPath t (B n)) (lukPath (s t) (B n)) ≤
        ((a : ℝ) + 1) / n + (a : ℝ) / B n at hwalk₁
      change dist (U t).1 (lukPath (s t) (B n)) ≤ _ at hwalk₂
      have hcap : |B (s t).size / B n - 1| * (R : ℝ) < η / 4 := by
        change |B (s t).size / B n - 1| * (4 * (1 + (R : ℝ) + Rc)) < η at hd'
        have hh := mul_le_mul_of_nonneg_left (show 4 * (R : ℝ) ≤ 4 * (1 + R + Rc) by linarith)
          (abs_nonneg (B (s t).size / B n - 1))
        nlinarith
      have hshort : ((K : ℝ) + 1) / n + (K : ℝ) / B n < η / 2 := hk'.2.2
      linarith [hwalk₁.trans hbound]
    have hcontourV : dist (V k t).2 (U t).2 ≤ η := by
      apply (ContinuousMap.dist_le hη.le).mpr
      intro x
      obtain ⟨y, hy, hy'⟩ := dominant_contour_alignment hrt hs2 x
      have hden : 0 < (2 : ℝ) * ((s t).size - 1) := by
        have : (1 : ℝ) < (s t).size := by exact_mod_cast hs2
        linarith
      have haR : (t.size : ℝ) - (s t).size = a := by
        rw [ht, Nat.cast_sub (by omega : (s t).size ≤ n)]
      change |(y : ℝ) - x| ≤ (6 * ((t.size : ℝ) - (s t).size) + 1) / _ at hy
      rw [haR] at hy hy'
      have hJ' := (div_lt_iff₀ hγ).mp hJ
      have hnum : 6 * (a : ℝ) + 1 < γ * (2 * ((s t).size - 1)) := by
        have hK' : (a : ℝ) ≤ K := Nat.cast_le.mpr ha'
        have hJle : (J : ℝ) ≤ (s t).size - 1 := by
          rw [le_sub_iff_add_le]
          exact_mod_cast (show J + 1 ≤ (s t).size by omega)
        nlinarith
      have hmod := (hcontrols _ hc).2 y x (hy.trans_lt ((div_lt_iff₀ hden).mpr hnum))
      have hsup := (ContinuousMap.norm_coe_le_norm (U t).2 y).trans (hcontrols _ hc).1
      let ρ := B n / B (s t).size * (((s t).size : ℝ) / n)
      let b := B n / (n : ℝ)
      have hb₀ : 0 ≤ b := div_nonneg hnB.le (Nat.cast_nonneg _)
      have hρ : ρ * (U t).2 y = b * (s t).contourFunction y := by
        change ρ * ((B (s t).size / (s t).size) • (s t).contourFunction) y = _
        rw [ContinuousMap.smul_apply, smul_eq_mul]
        dsimp [ρ, b]
        field_simp [Nat.cast_ne_zero.mpr (s t).size_pos.ne', (h.pos _ (s t).size_pos).ne']
      have he : (V k t).2 x - (U t).2 x =
          b * (t.contourFunction x - (s t).contourFunction y) +
            (ρ - 1) * (U t).2 y + ((U t).2 y - (U t).2 x) := by
        change b * t.contourFunction x - (U t).2 x = _
        linear_combination -hρ
      rw [Real.dist_eq, he]
      have htri (u v w : ℝ) : |u + v + w| ≤ |u| + |v| + |w| :=
        (abs_add_le (u + v) w).trans (add_le_add (abs_add_le u v) le_rfl)
      refine (htri _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hb₀]
      rw [Real.norm_eq_abs] at hsup
      have hstep := (mul_le_mul_of_nonneg_left hy' hb₀).trans (mul_le_mul_of_nonneg_left
        (add_le_add (Nat.cast_le.mpr ha') (le_refl (1 : ℝ))) hb₀)
      have hscale := mul_le_mul_of_nonneg_left hsup (abs_nonneg (ρ - 1))
      have hρsmall := (lt_div_iff₀ (show 0 < 4 * (1 + (R : ℝ) + Rc) by positivity)).mp hrc
      have hcap : |ρ - 1| * Rc < η / 4 := by
        change |ρ - 1| * (4 * (1 + (R : ℝ) + Rc)) < η at hρsmall
        have hh := mul_le_mul_of_nonneg_left
          (show 4 * Rc ≤ 4 * (1 + (R : ℝ) + Rc) by linarith [Nat.cast_nonneg (α := ℝ) R])
          (abs_nonneg (ρ - 1))
        nlinarith
      have hbsmall : b * ((K : ℝ) + 1) < η / 4 := hk'.2.1
      linarith
    change η < dist (V k t) (U t) at htbig
    rw [Prod.dist_eq] at htbig
    exact (not_lt_of_ge (max_le hwalkV hcontourV)) htbig
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (measureReal_nonneg (μ := (P k : Measure PlaneTree)))]
  have hsum := measureReal_union_le (μ := (P k : Measure PlaneTree)) G Dbad
  change (P k : Measure PlaneTree).real G < δ / 4 at hkK
  exact lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hbad))
    ((measureReal_union_le _ _).trans_lt (by linarith))

private theorem modified_coding_limit_seq {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal)
    {q : ℕ → ℕ} (hq : Tendsto q atTop (along fun n =>
      rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0)) :
    Tendsto (fun k => (rootModifiedPlaneTreeLaw μ₀.toMeasure μ (q k)).map
      (fun t => (lukPath t (B (q k)), (B (q k) / q k) • heightFunction t,
        (B (q k) / q k) • t.contourFunction))) atTop
      (𝓝 ((excLaw α).map fun p => (p.1, p.2, p.2))) := by
  let P (k : ℕ) := rootModifiedPlaneTreeLaw μ₀.toMeasure μ (q k)
  let c (k : ℕ) := B (q k) / q k
  let W (k : ℕ) (t : PlaneTree) := lukPath t (B (q k))
  let C (k : ℕ) (t : PlaneTree) := c k • t.contourFunction
  let H (k : ℕ) (t : PlaneTree) := c k • heightFunction t
  let diag : D 1 ℝ × C(unitInterval, ℝ) → D 1 ℝ × C(unitInterval, ℝ) × C(unitInterval, ℝ) :=
    fun p => (p.1, p.2, p.2)
  have hm : Continuous diag := continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)
  have hpair := modified_walkContour_limit_seq h h0 hmean hq
  have hu : Tendsto (fun k => (P k).map (fun t => (W k t, C k t, C k t))) atTop
      (𝓝 ((excLaw α).map diag)) :=
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpair hm).congr
      (fun k => Subtype.ext (Measure.map_map hm.measurable measurable_from_top))
  have hcontour : Tendsto (fun k => (P k).map (C k)) atTop (𝓝 ((excLaw α).map Prod.snd)) :=
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpair continuous_snd).congr
      (fun k => Subtype.ext (Measure.map_map measurable_snd measurable_from_top))
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P
    (F := fun k t => (W k t, H k t, C k t)) (G := fun k t => (W k t, C k t, C k t))
    (fun _ => measurable_from_top) (fun _ => measurable_from_top) _ hu
  intro η hη
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨T, hT, hprobT⟩ := weak_compact_contours hcontour (show 0 < δ / 3 by positivity)
  obtain ⟨_, γ, _, hγ, hcontrols⟩ := compact_contour_controls hT hη
  obtain ⟨R, hR⟩ := weak_distance_tail (scaled_height_limit_seq h h0 hmean hq) (0 : ℝ)
    (ENNReal.ofReal_pos.mpr (show 0 < δ / 3 by positivity))
  have htop : Tendsto q atTop atTop := hq.mono_right inf_le_left
  have hpos : ∀ᶠ k in atTop, rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent (q k)) ≠ 0 :=
    hq.eventually ((eventually_principal.mpr fun _ h => h).filter_mono inf_le_right)
  have hl := ((Scalar.tendsto_atTop h).const_div_atTop (R : ℝ)).add
    (tendsto_natCast_atTop_atTop.const_div_atTop (4 : ℝ))
  rw [zero_add] at hl
  filter_upwards [hR, hpos, htop.eventually (eventually_ge_atTop 2),
    htop.eventually (hl.eventually (gt_mem_nhds hγ))] with k hkR hkn hk' hkγ
  let A : Set PlaneTree := {t | (R : ℝ) ≤ dist (c k * (t.treeHeight : ℝ)) 0}
  let G : Set PlaneTree := {t | C k t ∉ T}
  have hA : (P k : Measure PlaneTree).real A < δ / 3 := by
    change ((P k : Measure PlaneTree).map (fun t => c k * (t.treeHeight : ℝ)))
      {x | (R : ℝ) ≤ dist x 0} < _ at hkR
    have hm : MeasurableSet {x : ℝ | (R : ℝ) ≤ dist x 0} :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
    rw [Measure.map_apply measurable_from_top hm] at hkR
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hkR |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hG : (P k : Measure PlaneTree).real G ≤ δ / 3 := by
    have hh := hprobT k
    rw [ProbabilityMeasure.toMeasure_map, measureReal_def, Measure.map_apply measurable_from_top
      hT.isClosed.measurableSet.compl] at hh
    exact hh
  have hbad : {t | η < dist (W k t, H k t, C k t) (W k t, C k t, C k t)} ≤ᵐ[(P k : Measure PlaneTree)]
      A ∪ G := by
    filter_upwards [ae_size_rootModifiedPlaneTreeLaw μ (q k) hkn] with t ht htbad
    by_contra hb
    have hC : C k t ∈ T := by by_contra hC; exact hb (Or.inr hC)
    have hA' : dist (c k * (t.treeHeight : ℝ)) 0 < R :=
      lt_of_not_ge (fun h => hb (Or.inl h))
    have hA'' : c k * (t.treeHeight : ℝ) < R := by
      exact (le_abs_self _).trans_lt (by rwa [dist_zero_right, Real.norm_eq_abs] at hA')
    have hqB : 0 < B (q k) := h.pos _ (by omega)
    have hqR : (0 : ℝ) < q k := Nat.cast_pos.mpr (by omega)
    have hA₁ : (t.treeHeight : ℝ) / q k < R / B (q k) := by
      rw [lt_div_iff₀ hqB]
      simpa only [c, div_mul_eq_mul_div, mul_comm, mul_div_assoc] using hA''
    have hγ' : ((t.treeHeight : ℝ) + 4) / t.size < γ := by
      rw [ht, add_div]
      linarith
    change η < dist (W k t, H k t, C k t) (W k t, C k t, C k t) at htbad
    rw [dist_prod_same_left, dist_prod_same_right] at htbad
    exact (not_lt_of_ge (height_contour_distance_of_modulus (ht ▸ (by omega : 1 < q k))
      hη hγ' (hcontrols _ hC).2)) htbad
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (measureReal_nonneg (μ := (P k : Measure PlaneTree)))]
  exact lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hbad))
    ((measureReal_union_le _ _).trans_lt (by linarith))

/-- Remark 5.9: joint convergence of the modified BGW walk, height, and contour processes. -/
theorem remark5_9 {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    ConvergesInLaw (fun n => (condModifiedLaw μ₀ μ n).map fun t =>
        (lukPath t (B n), (B n / n) • heightFunction t, (B n / n) • t.contourFunction))
      (along fun n => modifiedLaw μ₀ μ (sizeSet n) ≠ 0)
      ((excLaw α : Measure (D 1 ℝ × C(unitInterval, ℝ))).map fun p => (p.1, p.2, p.2)) := by
  have hlim : Tendsto (fun n => (rootModifiedPlaneTreeLaw μ₀.toMeasure μ n).map
      (fun t => (lukPath t (B n), (B n / n) • heightFunction t, (B n / n) • t.contourFunction)))
      (along fun n => rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0)
      (𝓝 ((excLaw α).map fun p => (p.1, p.2, p.2))) :=
    Filter.tendsto_iff_seq_tendsto.mpr fun _ hq => modified_coding_limit_seq h h0 hmean hq
  intro f
  simp only [modifiedLaw_size]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f).congr' ?_
  apply eventually_inf_principal.mpr
  filter_upwards with n hn
  rw [ProbabilityMeasure.toMeasure_map, condModifiedLaw_eq μ₀ μ n hn]

end TriangulatingStableLaminations.Proofs
