/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.Proofs.PermutedPath
public import BGW.ContinuumTrees.BrownianD

import BGW.Probability.WeakConvergence
import BGW.Skorokhod.ExchangeableBlockBridgeAuxGrid
import BGW.Skorokhod.TightnessMatching
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Uniformly permuted increments converge to the Brownian bridge

Independent uniform clocks give the permutation by sorting. Weighted characteristic functions
give the finite-dimensional limits at deterministic clock times. A martingale of normalized
survival indicators gives exponential bounds for the oscillation on short intervals. The
clock count and these bounds control the approximation by paths sampled on a regular grid.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics ENNReal NNReal RealInnerProductSpace Topology

namespace TriangulatingStableLaminations.Proofs

/-! ## Weighted characteristic functions -/

private theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hprod : ‖∏ i ∈ s, g i‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun i hi => hg i (Finset.mem_insert_of_mem hi))
    calc
      _ = ‖f j * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) +
          (f j - g j) * ∏ i ∈ s, g i‖ := by congr 1; ring
      _ ≤ ‖f j‖ * ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ +
          ‖f j - g j‖ * ‖∏ i ∈ s, g i‖ := by
        rw [← norm_mul, ← norm_mul]
        exact norm_add_le _ _
      _ ≤ 1 * (∑ i ∈ s, ‖f i - g i‖) + ‖f j - g j‖ * 1 := by
        gcongr
        · exact hf j (Finset.mem_insert_self _ _)
        · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      _ = _ := by ring

private theorem charFun_secondOrder {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : MemLp id 2 μ) :
    (fun t : ℝ => charFun μ t -
      (1 + (∫ x, x ∂μ) * (t : ℂ) * Complex.I - (∫ x, x ^ 2 ∂μ) * (t : ℂ) ^ 2 / 2))
      =o[𝓝 0] fun t => t ^ 2 := by
  have ht (t : ℝ) :
      taylorWithinEval (charFun μ) 2 Set.univ 0 t =
        1 + (∫ x, x ∂μ) * (t : ℂ) * Complex.I - (∫ x, x ^ 2 ∂μ) * (t : ℂ) ^ 2 / 2 := by
    simpa only [Measure.map_id, Pi.pow_apply, id_eq] using
      taylorWithinEval_charFun_two_zero (P := μ) aemeasurable_id (by simpa only [Measure.map_id]) t
  simp_rw [← ht]
  convert taylor_isLittleO_univ (contDiff_charFun h₂) using 1
  simp

private theorem tendsto_weightedCharFun {m : ℕ → ℕ} (a : (n : ℕ) → Fin (m n) → ℝ)
    (hsq : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h₂ : MemLp id 2 μ)
    (hmean : ∫ x, x ∂μ = 0) {v : ℝ≥0} (hvar : ∫ x, x ^ 2 ∂μ = v) (t : ℝ) :
    Tendsto (fun n => ∏ i, charFun μ (a n i * t)) atTop
      (𝓝 (charFun (gaussianReal 0 v) t)) := by
  have hg₂ : MemLp id 2 (gaussianReal 0 v) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := v) 2
  have hgmean : ∫ x, x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have hgvar : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
    simpa only [variance_eq_integral aemeasurable_id, id_eq, hgmean, sub_zero] using
      variance_id_gaussianReal (μ := 0) (v := v)
  have hsmall : (fun x : ℝ => charFun μ x - charFun (gaussianReal 0 v) x)
      =o[𝓝 0] fun x => x ^ 2 := by
    have h := (charFun_secondOrder h₂).sub (charFun_secondOrder hg₂)
    simpa only [hmean, hvar, hgmean, hgvar, sub_sub_sub_cancel_right] using h
  have hexp : Tendsto (fun n => ∏ i, charFun (gaussianReal 0 v) (a n i * t)) atTop
      (𝓝 (charFun (gaussianReal 0 v) t)) := by
    simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [show (fun n => ∏ i, Complex.exp (-(↑v * ↑(a n i * t) ^ 2 / 2))) =
        (fun n => Complex.exp (-(↑v * (↑(∑ i, a n i ^ 2) : ℂ) * (t : ℂ) ^ 2 / 2))) by
      funext n
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring]
    have hc := (Complex.continuous_ofReal.tendsto 1).comp hsq
    simpa using (((hc.const_mul (v : ℂ)).mul_const ((t : ℂ) ^ 2)).div_const 2).neg.cexp
  apply hexp.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := ε / (4 * (t ^ 2 + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp (hsmall.bound hc)
  have hδ' : 0 < δ / (|t| + 1) := by positivity
  filter_upwards [hmax _ hδ', hsq.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)] with n hn hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  calc
    _ ≤ ∑ i, ‖charFun μ (a n i * t) - charFun (gaussianReal 0 v) (a n i * t)‖ :=
      norm_prod_sub_prod_le _ _ _ (fun _ _ => norm_charFun_le_one _) (fun _ _ => norm_charFun_le_one _)
    _ ≤ ∑ i, c * (a n i * t) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hd : dist (a n i * t) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_mul]
        have h := (le_div_iff₀ (by positivity : 0 < |t| + 1)).mp (hn i)
        have hh := abs_nonneg (a n i)
        by_cases hz : a n i = 0
        · simpa [hz] using hδ
        · have hp := abs_pos.mpr hz
          nlinarith
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (a n i * t))] using @hbound (a n i * t) hd
    _ = c * t ^ 2 * ∑ i, a n i ^ 2 := by
      rw [Finset.mul_sum]
      congr 1
      funext i
      ring
    _ < ε := by
      have hh : c * (t ^ 2 + 1) = ε / 4 := by dsimp [c]; field_simp
      have hm := mul_le_mul_of_nonneg_left hs.le (mul_nonneg hc.le (sq_nonneg t))
      nlinarith


/-! ## Uniform clock ranks -/

private noncomputable abbrev clockMeasure (m : ℕ) : Measure (Fin m → unitInterval) :=
  Measure.pi (fun _ => volume)

private instance (m : ℕ) : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤

private instance (m : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin m)) := ⟨fun _ => trivial⟩

private theorem measurable_sortClocks (m : ℕ) :
    Measurable (Tuple.sort : (Fin m → unitInterval) → Equiv.Perm (Fin m)) := by
  apply measurable_to_countable'
  intro σ
  have heq : {u : Fin m → unitInterval | Tuple.sort u = σ} =
      (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {u | u (σ i) ≤ u (σ j)}) ∩
        (⋂ i, ⋂ j, ⋂ (_ : i < j), {u | u (σ i) = u (σ j) → σ i < σ j}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => Tuple.eq_sort_iff.mp h.symm, fun h => (Tuple.eq_sort_iff.mpr h).symm⟩
  change MeasurableSet {u : Fin m → unitInterval | Tuple.sort u = σ}
  rw [heq]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_
  by_cases h : σ i < σ j
  · simp [h]
  · simp only [h, imp_false]
    exact (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl

private theorem ae_injective_clocks (m : ℕ) :
    ∀ᵐ u ∂clockMeasure m, Function.Injective u := by
  have hdiag : ((volume : Measure unitInterval).prod volume) (Set.diagonal unitInterval) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have hsec (x : unitInterval) : Prod.mk x ⁻¹' Set.diagonal unitInterval = {x} := by
      ext y
      simp [eq_comm]
    simp_rw [hsec, measure_singleton]
    simp
  have hp (i j : Fin m) (hij : i ≠ j) :
      ∀ᵐ u ∂clockMeasure m, u i ≠ u j := by
    rw [ae_iff]
    simp only [not_not]
    change clockMeasure m ((fun u => (u i, u j)) ⁻¹' Set.diagonal unitInterval) = 0
    rw [← Measure.map_apply (by fun_prop) measurableSet_diagonal]
    have hmap := Measure.infinitePi_map_eval_prod
      (P := fun _ : Fin m => (volume : Measure unitInterval)) hij
    rw [Measure.infinitePi_eq_pi] at hmap
    rw [hmap]
    exact hdiag
  filter_upwards [ae_all_iff.2 (fun i : Fin m => ae_all_iff.2
    (fun j : Fin m => ae_all_iff.2 (fun hij : i ≠ j => hp i j hij)))] with u hu i j hij
  by_contra h
  exact hu i j h hij

private theorem sortClocks_apply_mass (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (clockMeasure m).map Tuple.sort {σ} =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹ := by
  classical
  let μ := (clockMeasure m).map Tuple.sort
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (measurable_sortClocks m).aemeasurable).2 inferInstance
  have heq (τ : Equiv.Perm (Fin m)) : μ {τ} = μ {Equiv.refl _} := by
    have hperm : MeasurePreserving (fun u : Fin m → unitInterval => u ∘ τ)
        (clockMeasure m) (clockMeasure m) := by
      convert measurePreserving_piCongrLeft
        (fun _ : Fin m => (volume : Measure unitInterval)) τ.symm using 1
      funext u i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m => unitInterval)
          τ.symm u (τ i)).symm
    change (clockMeasure m).map Tuple.sort {τ} =
      (clockMeasure m).map Tuple.sort {Equiv.refl _}
    rw [Measure.map_apply (measurable_sortClocks m) (measurableSet_singleton _),
      Measure.map_apply (measurable_sortClocks m) (measurableSet_singleton _)]
    let A : Set (Fin m → unitInterval) := Tuple.sort ⁻¹' {Equiv.refl _}
    have hA : MeasurableSet A := (measurable_sortClocks m) (measurableSet_singleton _)
    change clockMeasure m (Tuple.sort ⁻¹' {τ}) = clockMeasure m A
    rw [← hperm.measure_preimage hA.nullMeasurableSet]
    apply measure_congr
    filter_upwards [ae_injective_clocks m] with u hu
    apply propext
    change Tuple.sort u = τ ↔ Tuple.sort (u ∘ τ) = Equiv.refl _
    rw [Tuple.sort_eq_refl_iff_monotone]
    constructor
    · rintro rfl
      exact Tuple.monotone_sort _
    · intro h
      symm
      exact Tuple.eq_sort_iff.mpr ⟨h, fun i j hij he =>
        (hij.ne (τ.injective (hu he))).elim⟩
  have hmass : (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞) * μ {Equiv.refl _} = 1 := by
    have h := congrArg (fun ν : Measure (Equiv.Perm (Fin m)) => ν Set.univ) μ.sum_smul_dirac
    simpa [Measure.sum_apply, tsum_fintype, heq, nsmul_eq_mul] using h
  change μ {σ} = _
  rw [heq]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hmass)

open BGW.Skorokhod BGW.Probability.OneLargeJump

/-- Sorting independent uniform clocks gives the permutation path law. -/
private theorem map_sortClocks_finStepPath {m : ℕ} (a : Fin m → ℝ) :
    (Measure.pi (fun _ : Fin m => (volume : Measure unitInterval))).map
      (fun u => finStepPath m 1 (a ∘ Tuple.sort u)) = permutedPathLaw a := by
  classical
  let F (σ : Equiv.Perm (Fin m)) := finStepPath m 1 (a ∘ σ)
  have hF : Measurable F := Measurable.of_discrete
  change (clockMeasure m).map (F ∘ Tuple.sort) = _
  rw [← Measure.map_map hF (measurable_sortClocks m)]
  rw [← ((clockMeasure m).map Tuple.sort).sum_smul_dirac]
  ext A hA
  rw [Measure.map_apply hF hA, Measure.sum_apply _ (hF hA)]
  simp only [Measure.smul_apply, smul_eq_mul, sortClocks_apply_mass, Measure.dirac_apply',
    hF hA, tsum_fintype, permutedPathLaw, Measure.finsetSum_apply, Finset.mul_sum, F, hA, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]

private noncomputable def clockCount {m : ℕ} (u : Fin m → unitInterval) (t : unitInterval) : ℕ :=
  (Finset.univ.filter (fun i => u i ≤ t)).card

private noncomputable def clockTime {m : ℕ} (u : Fin m → unitInterval) (t : unitInterval) :
    unitInterval :=
  ⟨clockCount u t / (m : ℝ), by positivity, by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · apply (div_le_one (Nat.cast_pos.mpr hm)).mpr
      have hc : clockCount u t ≤ m := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
      exact_mod_cast hc⟩

private theorem finStepPath_sort_apply {m : ℕ} (a : Fin m → ℝ)
    (u : Fin m → unitInterval) (t : unitInterval) :
    finStepPath m 1 (a ∘ Tuple.sort u) (clockTime u t) =
      ∑ i, if u i ≤ t then a i else 0 := by
  classical
  by_cases hm : m = 0
  · subst m
    simp [finStepPath_apply]
  have hfloor : ⌊(m : ℝ) * (clockTime u t : ℝ)⌋₊ = clockCount u t := by
    change ⌊(m : ℝ) * ((clockCount u t : ℝ) / m)⌋₊ = _
    rw [show (m : ℝ) * ((clockCount u t : ℝ) / m) = (clockCount u t : ℝ) by
      field_simp [Nat.cast_ne_zero.mpr hm], Nat.floor_natCast]
  rw [finStepPath_apply, hfloor, div_one]
  rw [show (Finset.univ.filter (fun i : Fin m => (i : ℕ) < clockCount u t)) =
      Finset.univ.filter (fun i => u (Tuple.sort u i) ≤ t) by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i)
      (a := t) (Tuple.monotone_sort u)
    have hc : (Finset.univ.filter (fun j => u (Tuple.sort u j) ≤ t)).card = clockCount u t := by
      calc
        _ = ∑ j : Fin m, if u (Tuple.sort u j) ≤ t then (1 : ℕ) else 0 := by
          simpa only [Nat.cast_id] using
            (Finset.sum_boole (R := ℕ) (fun j => u (Tuple.sort u j) ≤ t) Finset.univ).symm
        _ = ∑ j : Fin m, if u j ≤ t then (1 : ℕ) else 0 :=
          Equiv.sum_comp (Tuple.sort u) (fun j => if u j ≤ t then (1 : ℕ) else 0)
        _ = _ := by
          simpa only [Nat.cast_id, clockCount] using
            Finset.sum_boole (R := ℕ) (fun j => u j ≤ t) Finset.univ
    simpa only [Function.comp_apply, hc] using h]
  rw [Finset.sum_filter]
  exact Equiv.sum_comp (Tuple.sort u) (fun i => if u i ≤ t then a i else 0)

/-! ## Finite-dimensional limits and the clock count -/

private theorem weightedClockSum_charFun {m : ℕ} (a : Fin m → ℝ)
    {Y : unitInterval → ℝ} (hY : Measurable Y) (t : ℝ) :
    charFun ((clockMeasure m).map (fun u => ∑ i, a i * Y (u i))) t =
      ∏ i, charFun (volume.map Y) (a i * t) := by
  let X (i : Fin m) (x : unitInterval) := a i * Y x
  have hX (i : Fin m) : Measurable (X i) := hY.const_mul _
  have hindep := iIndepFun_pi (μ := fun _ : Fin m => (volume : Measure unitInterval))
    (X := X) (fun i => (hX i).aemeasurable)
  change charFun ((clockMeasure m).map (fun u => ∑ i, (X i ∘ fun u => u i) u)) t = _
  rw [congrFun (hindep.charFun_map_fun_sum_eq_prod (fun i =>
    ((hX i).comp (measurable_pi_apply i)).aemeasurable)) t, Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Measure.map_map (hX i) (measurable_pi_apply i),
    (measurePreserving_eval _ i).map_eq]
  exact charFun_map_mul_comp hY.aemeasurable _ _

private theorem tendsto_weightedClockSum {m : ℕ → ℕ} (a : (n : ℕ) → Fin (m n) → ℝ)
    (hsum : Tendsto (fun n => ∑ i, a n i) atTop (𝓝 0))
    (hsq : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    {Y : unitInterval → ℝ} (hY : Measurable Y) (h₂ : MemLp Y 2 volume) (t : ℝ) :
    Tendsto (fun n => charFun ((clockMeasure (m n)).map
      (fun u => ∑ i, a n i * Y (u i))) t) atTop
      (𝓝 (charFun (gaussianReal 0 (variance Y volume).toNNReal) t)) := by
  let b := ∫ x, Y x
  let Z (u : unitInterval) := Y u - b
  let v := (variance Y volume).toNNReal
  let μ := volume.map Z
  have hZ : Measurable Z := hY.sub_const _
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hμ₂ : MemLp id 2 μ :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hZ.aemeasurable).2
      (h₂.sub (memLp_const b))
  have hmean : ∫ x, x ∂μ = 0 := by
    rw [integral_map hZ.aemeasurable (f := fun x : ℝ => x) (by fun_prop)]
    change ∫ x, (Y x - b) = 0
    rw [integral_sub (h₂.integrable (by norm_num)) (integrable_const b)]
    simp [b]
  have hvar : ∫ x, x ^ 2 ∂μ = (v : ℝ) := by
    rw [integral_map hZ.aemeasurable (by fun_prop), Real.coe_toNNReal _ (variance_nonneg _ _),
      variance_eq_integral hY.aemeasurable]
  have hcenter := tendsto_weightedCharFun a hsq hmax hμ₂ hmean hvar t
  have hshift := (((Complex.continuous_ofReal.tendsto 0).comp hsum).mul_const (b : ℂ)
    |>.mul_const (t : ℂ) |>.mul_const Complex.I).cexp
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hshift
  simp_rw [weightedClockSum_charFun _ hY]
  convert hcenter.mul hshift using 1
  · funext n
    have hdec : Y = (· + b) ∘ Z := by
      funext u
      dsimp [Z]
      ring
    rw [hdec, ← Measure.map_map (show Measurable (fun x : ℝ => x + b) from
      measurable_id.add_const _) hZ]
    simp only [charFun_map_add_const, Finset.prod_mul_distrib, ← Complex.exp_sum]
    change (∏ i, charFun μ (a n i * t)) * _ =
      (∏ i, charFun μ (a n i * t)) * Complex.exp (↑(∑ i, a n i) * ↑b * ↑t * Complex.I)
    congr 2
    rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
    ring
  · simp only [mul_one, v]

private noncomputable def clockIndicator (t : unitInterval) : unitInterval → ℝ :=
  (Set.Iic t).indicator 1

private theorem measurable_clockIndicator (t : unitInterval) : Measurable (clockIndicator t) :=
  measurable_const.indicator measurableSet_Iic

private theorem memLp_clockIndicator (t : unitInterval) : MemLp (clockIndicator t) 2 volume :=
  (memLp_const (μ := (volume : Measure unitInterval)) (1 : ℝ)).indicator
    measurableSet_Iic.nullMeasurableSet

private theorem integral_clockIndicator (t : unitInterval) : ∫ u, clockIndicator t u = (t : ℝ) := by
  rw [clockIndicator, integral_indicator_one measurableSet_Iic, measureReal_def, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal t.2.1]

private theorem covariance_clockIndicator (s t : unitInterval) :
    cov[clockIndicator s, clockIndicator t; volume] =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) := by
  have h : clockIndicator s * clockIndicator t = clockIndicator (min s t) := by
    funext u
    by_cases hs : u ≤ s <;> by_cases ht : u ≤ t <;>
      simp [clockIndicator, hs, ht]
  rw [covariance_eq_sub (memLp_clockIndicator s) (memLp_clockIndicator t), h]
  simp only [integral_clockIndicator]
  rfl

open BGW.ContinuumTrees.BrownianD

private theorem map_bridge_linearCombination {ι : Type*} [Fintype ι]
    (t : ι → unitInterval) (c : ι → ℝ) :
    (bridgeD 1 : Measure (D 1 ℝ)).map (fun f => ∑ j, c j * f (t j)) =
      gaussianReal 0 (variance (fun u => ∑ j, c j * clockIndicator (t j) u) volume).toNNReal := by
  let P := (bridgeD 1 : Measure (D 1 ℝ))
  have hg := isGaussianProcess_eval_bridgeD 1
  have hG : HasGaussianLaw (fun f : D 1 ℝ => ∑ j, c j * f (t j)) P := by
    simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using
      ((hg.comp_right t).smul c).hasGaussianLaw_fun_sum (I := Finset.univ)
  have hLb (j : ι) : MemLp (fun f : D 1 ℝ => c j * f (t j)) 2 P :=
    (hg.hasGaussianLaw_eval (t j)).memLp_two.const_mul _
  have hLc (j : ι) : MemLp (fun u => c j * clockIndicator (t j) u) 2 volume :=
    (memLp_clockIndicator _).const_mul _
  have hint : ∫ f : D 1 ℝ, (∑ j, c j * f (t j)) ∂P = 0 := by
    rw [integral_finsetSum _ (fun j _ => (hLb j).integrable (by norm_num))]
    simp only [integral_const_mul, integral_eval_bridgeD, mul_zero, Finset.sum_const_zero, P]
  rw [hG.map_eq_gaussianReal, hint]
  congr 2
  rw [variance_fun_sum hLb, variance_fun_sum hLc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [covariance_const_mul_left, covariance_const_mul_right, covariance_clockIndicator,
    covariance_eval_bridgeD, P, NNReal.coe_one, one_pow, one_mul]

private theorem measurable_clockEval {m : ℕ} (a : Fin m → ℝ) (t : unitInterval) :
    Measurable (fun u : Fin m → unitInterval => ∑ i, a i * clockIndicator t (u i)) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_clockIndicator t).comp (measurable_pi_apply i)).const_mul _

/-- Finite-dimensional convergence for the weighted sums at independent uniform clocks. -/
private theorem tendsto_clockFiniteDimensional {m : ℕ → ℕ} (a : (n : ℕ) → Fin (m n) → ℝ)
    (hsum : Tendsto (fun n => ∑ i, a n i) atTop (𝓝 0))
    (hsq : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    {ι : Type*} [Fintype ι] (t : ι → unitInterval) :
    TendstoInDistribution
      (fun n (u : Fin (m n) → unitInterval) =>
        WithLp.toLp 2 (fun j => ∑ i, if u i ≤ t j then a n i else 0))
      atTop (fun f : D 1 ℝ => WithLp.toLp 2 (fun j => f (t j)))
      (fun n => Measure.pi (fun _ : Fin (m n) => (volume : Measure unitInterval)))
      (bridgeD 1 : Measure (D 1 ℝ)) := by
  let X (n : ℕ) (u : Fin (m n) → unitInterval) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun j => ∑ i, a n i * clockIndicator (t j) (u i))
  let B (f : D 1 ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j => f (t j))
  have hX (n : ℕ) : Measurable (X n) := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun j => measurable_clockEval (a n) (t j))
  have hB : Measurable B := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun j => measurable_eval (t j))
  have heq : (fun n (u : Fin (m n) → unitInterval) =>
      WithLp.toLp 2 (fun j => ∑ i, if u i ≤ t j then a n i else 0)) = X := by
    funext n u
    congr 1
    funext j
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : u i ≤ t j <;> simp [clockIndicator, h]
  rw [heq]
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hX n).aemeasurable)
    hB.aemeasurable fun c => ?_
  simp_rw [charFun_map_eq_charFun_map_inner_one ((hX _).aemeasurable) c]
  rw [charFun_map_eq_charFun_map_inner_one hB.aemeasurable c]
  have hi (n : ℕ) (u : Fin (m n) → unitInterval) :
      ⟪X n u, c⟫ = ∑ i, a n i * (∑ j, c j * clockIndicator (t j) (u i)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, X, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb (f : D 1 ℝ) : ⟪B f, c⟫ = ∑ j, c j * f (t j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [B, dotProduct]
  simp_rw [hi, hb]
  rw [map_bridge_linearCombination]
  refine tendsto_weightedClockSum a hsum hsq hmax
    (Finset.measurable_fun_sum _ fun j _ => (measurable_clockIndicator (t j)).const_mul _) ?_ 1
  exact memLp_finsetSum Finset.univ fun j _ => (memLp_clockIndicator (t j)).const_mul (c j)

private theorem coe_clockTime {m : ℕ} (u : Fin m → unitInterval) (t : unitInterval) :
    (clockTime u t : ℝ) = (m : ℝ)⁻¹ * ∑ i, clockIndicator t (u i) := by
  change (clockCount u t : ℝ) / m = _
  rw [div_eq_inv_mul, clockCount, ← Finset.sum_boole]
  congr 1

private theorem mean_clockTime {m : ℕ} (hm : m ≠ 0) (t : unitInterval) :
    ∫ u, (clockTime (m := m) u t : ℝ) ∂clockMeasure m = (t : ℝ) := by
  simp_rw [coe_clockTime]
  rw [integral_const_mul, integral_finsetSum]
  · have h (i : Fin m) : ∫ u : Fin m → unitInterval, clockIndicator t (u i) ∂clockMeasure m =
        (t : ℝ) := by
      rw [← integral_clockIndicator t]
      exact ((measurePreserving_eval (fun _ : Fin m => (volume : Measure unitInterval)) i).map_eq ▸
        integral_map (measurable_pi_apply i).aemeasurable
          (measurable_clockIndicator t).aestronglyMeasurable).symm
    simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    field_simp [Nat.cast_ne_zero.mpr hm]
  · exact fun i _ => ((memLp_clockIndicator t).comp_measurePreserving
      (measurePreserving_eval _ i)).integrable (by norm_num)

private theorem variance_clockTime {m : ℕ} (hm : m ≠ 0) (t : unitInterval) :
    variance (fun u => (clockTime (m := m) u t : ℝ)) (clockMeasure m) =
      ((t : ℝ) - (t : ℝ) ^ 2) / m := by
  simp_rw [coe_clockTime]
  rw [variance_const_mul]
  have h := variance_sum_pi (μ := fun _ : Fin m => (volume : Measure unitInterval))
    (X := fun _ => clockIndicator t) (fun _ => memLp_clockIndicator t)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have heq : (fun u : Fin m → unitInterval => ∑ i, clockIndicator t (u i)) =
      ∑ i : Fin m, fun u => clockIndicator t (u i) := by
    funext u
    rw [Finset.sum_apply]
  rw [heq, h, ← covariance_self (measurable_clockIndicator t).aemeasurable,
    covariance_clockIndicator, min_self, ← pow_two]
  field_simp [Nat.cast_ne_zero.mpr hm]

/-- The fraction of clocks that have rung by a fixed time converges in probability to that time. -/
private theorem tendsto_clockCount {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (t : unitInterval)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi (fun _ : Fin (m n) => (volume : Measure unitInterval))).real
      {u | ε ≤ |((Finset.univ.filter fun i => u i ≤ t).card : ℝ) / (m n : ℝ) - t|})
      atTop (𝓝 0) := by
  change Tendsto (fun n => (clockMeasure (m n)).real
    {u | ε ≤ |(clockTime u t : ℝ) - t|}) atTop (𝓝 0)
  have hlim := ((tendsto_const_div_atTop_nhds_zero_nat ((t : ℝ) - (t : ℝ) ^ 2)).comp hm).div_const
    (ε ^ 2)
  rw [zero_div] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  have hm' : ∀ᶠ n in atTop, m n ≠ 0 := hm.eventually (eventually_ne_atTop 0)
  filter_upwards [hm'] with n hn
  have hLp : MemLp (fun u => (clockTime (m := m n) u t : ℝ)) 2 (clockMeasure (m n)) := by
    simp_rw [coe_clockTime]
    exact (memLp_finsetSum Finset.univ fun i _ =>
      (memLp_clockIndicator t).comp_measurePreserving (measurePreserving_eval _ i)).const_mul _
  have h := meas_ge_le_variance_div_sq hLp hε
  rw [mean_clockTime hn, variance_clockTime hn] at h
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal
    (div_nonneg (div_nonneg (by nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)])
      (Nat.cast_nonneg _)) (sq_nonneg _))).le

open BGW.Skorokhod.ExchangeableBlockBridge

private theorem floor_gridPoint_dist {m : ℕ} (hm : 0 < m) (t : unitInterval) :
    dist (gridPoint m ⌊(m : ℝ) * (t : ℝ)⌋₊ : ℝ) (t : ℝ) ≤ 1 / m := by
  rw [coe_gridPoint (floor_le_grid m t), Real.dist_eq, abs_le]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht := Nat.floor_le (mul_nonneg hm'.le t.2.1)
  have ht' := Nat.lt_floor_add_one ((m : ℝ) * (t : ℝ))
  have hl : (t : ℝ) - 1 / m ≤ (⌊(m : ℝ) * (t : ℝ)⌋₊ : ℝ) / m := by
    apply (le_div_iff₀ hm').mpr
    rw [sub_mul, div_mul_cancel₀ _ hm'.ne']
    linarith only [ht', mul_comm (t : ℝ) (m : ℝ)]
  have hu := (div_le_iff₀ hm').mpr (by simpa only [mul_comm] using ht : (⌊(m : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) * m)
  constructor
  · linarith only [hl]
  · linarith only [hu, show 0 ≤ (1 : ℝ) / m by positivity]

private theorem clockCount_surjOn {m : ℕ} {u : Fin m → unitInterval}
    (hu : Function.Injective u) (hu0 : ∀ i, 0 < u i) {k : ℕ} (hk : k ≤ m) :
    ∃ t : unitInterval, clockCount u t = k := by
  classical
  by_cases hk0 : k = 0
  · subst k
    exact ⟨0, by simp [clockCount, not_le_of_gt (hu0 _)]⟩
  let j : Fin m := ⟨k - 1, by omega⟩
  let σ := Tuple.sort u
  have hs : StrictMono (u ∘ σ) := (Tuple.monotone_sort u).strictMono_of_injective
    (hu.comp σ.injective)
  refine ⟨u (σ j), ?_⟩
  have heq : (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k)).card =
      clockCount u (u (σ j)) := by
    calc
      _ = ∑ i : Fin m, if i < k then (1 : ℕ) else 0 := by
        simpa only [Nat.cast_id] using
          (Finset.sum_boole (R := ℕ) (fun i : Fin m => (i : ℕ) < k) Finset.univ).symm
      _ = ∑ i : Fin m, if u (σ i) ≤ u (σ j) then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have h : (u (σ i) ≤ u (σ j)) ↔ (i : ℕ) < k := hs.le_iff_le.trans (by
          change (i : ℕ) ≤ k - 1 ↔ (i : ℕ) < k
          omega)
        by_cases hi : (i : ℕ) < k
        · rw [ite_eq_left hi, ite_eq_left (h.mpr hi)]
        · rw [ite_eq_right hi, ite_eq_right (h.not.mpr hi)]
      _ = ∑ i : Fin m, if u i ≤ u (σ j) then (1 : ℕ) else 0 :=
        Equiv.sum_comp σ (fun i => if u i ≤ u (σ j) then (1 : ℕ) else 0)
      _ = _ := by
        simpa only [Nat.cast_id, clockCount] using
          Finset.sum_boole (R := ℕ) (fun i => u i ≤ u (σ j)) Finset.univ
  rw [← heq, Fin.card_filter_val_lt, min_eq_right hk]

private theorem clockTime_monotone {m : ℕ} (u : Fin m → unitInterval) :
    Monotone (clockTime u) := by
  intro s t hst
  change (clockCount u s : ℝ) / m ≤ (clockCount u t : ℝ) / m
  gcongr
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hst⟩

private theorem ae_pos_clocks (m : ℕ) :
    ∀ᵐ u ∂clockMeasure m, ∀ i, 0 < u i := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have h : {u : Fin m → unitInterval | ¬ 0 < u i} = (fun u => u i) ⁻¹' {0} := by
    ext u
    simp [not_lt, nonpos_iff_eq_zero]
  rw [h, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
    (measurePreserving_eval _ i).map_eq, measure_singleton]

private theorem uniform_clockTime {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (clockMeasure (m n)).real
      {u | ∃ t : unitInterval, ε ≤ dist (clockTime u t : ℝ) (t : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / ε)
  have hr0 : 0 < r := by
    have h : (0 : ℝ) < 2 / ε := by positivity
    exact Nat.cast_pos.mp (h.trans hr)
  have hg : (1 : ℝ) / r < ε / 2 := by
    have h := (div_lt_iff₀ hε).mp hr
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hr0)).mpr
    nlinarith only [h]
  let g (j : Fin (r + 1)) := gridPoint r j
  let B (n : ℕ) (j : Fin (r + 1)) :=
    {u : Fin (m n) → unitInterval | ε / 2 ≤ dist (clockTime u (g j) : ℝ) (g j : ℝ)}
  have hlim : Tendsto (fun n => ∑ j, (clockMeasure (m n)).real (B n j)) atTop (𝓝 0) := by
    have h (j : Fin (r + 1)) : Tendsto (fun n => (clockMeasure (m n)).real (B n j))
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [B, Real.dist_eq, clockTime, clockCount] using tendsto_clockCount hm (g j) (ε / 2) (half_pos hε)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => h j)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim
  refine (measureReal_mono (s₂ := ⋃ j, B n j) ?_).trans (measureReal_iUnion_fintype_le _)
  intro u hu
  by_contra hb
  obtain ⟨t, ht⟩ := hu
  have hgood (j) : dist (clockTime u (g j) : ℝ) (g j : ℝ) < ε / 2 := by
    exact lt_of_not_ge (fun hj => hb (Set.mem_iUnion.2 ⟨j, hj⟩))
  have hgval (j : Fin (r + 1)) : (g j : ℝ) = (j.val : ℝ) / r :=
    coe_gridPoint (by omega)
  have h0 : (g 0 : ℝ) = 0 := by simp [hgval]
  have h1 : (g (Fin.last r) : ℝ) = 1 := by simp [hgval, Nat.cast_ne_zero.mpr hr0.ne']
  by_cases ht1 : (t : ℝ) = 1
  · have heq : t = g (Fin.last r) := Subtype.ext (ht1.trans h1.symm)
    rw [heq] at ht
    linarith only [ht, hgood (Fin.last r), hε]
  obtain ⟨i, hi, hi'⟩ := exists_halfOpen_partition_block (fun j => (g j : ℝ))
    (h0 ▸ t.2.1) (h1 ▸ lt_of_le_of_ne t.2.2 ht1)
  have hl := clockTime_monotone u (show g i.castSucc ≤ t from hi)
  have hu' := clockTime_monotone u (show t ≤ g i.succ from hi'.le)
  change (clockTime u (g i.castSucc) : ℝ) ≤ (clockTime u t : ℝ) at hl
  change (clockTime u t : ℝ) ≤ (clockTime u (g i.succ) : ℝ) at hu'
  have hgap : (g i.succ : ℝ) - (g i.castSucc : ℝ) = 1 / r := by
    rw [hgval, hgval, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div]
    ring
  have hL := abs_lt.mp (by simpa only [Real.dist_eq] using hgood i.castSucc)
  have hU := abs_lt.mp (by simpa only [Real.dist_eq] using hgood i.succ)
  rw [Real.dist_eq] at ht
  exact (not_le_of_gt (abs_lt.mpr ⟨by linarith only [hl, hi', hL.1, hgap, hg],
    by linarith only [hu', hi, hU.2, hgap, hg]⟩)) ht

/-! ## Path approximation on a deterministic grid -/

private noncomputable def clockSum {m : ℕ} (a : Fin m → ℝ)
    (u : Fin m → unitInterval) (t : unitInterval) : ℝ :=
  ∑ i, if u i ≤ t then a i else 0

private noncomputable def gridIndexLast (r : ℕ) (t : unitInterval) : Fin (r + 1) :=
  ⟨⌊(r : ℝ) * (t : ℝ)⌋₊, Nat.lt_succ_of_le (floor_le_grid r t)⟩

private noncomputable def sampleToPath (r : ℕ) (v : EuclideanSpace ℝ (Fin (r + 1))) :
    D 1 ℝ where
  toFun t := v (gridIndexLast r t)
  isCadlag' := by
    let V (j : ℕ) := if hj : j < r + 1 then v ⟨j, hj⟩ else 0
    simpa only [V, dite_eq_left (Nat.lt_succ_of_le (floor_le_grid r _)), gridIndexLast] using
      cadlag_grid_values r V

private theorem continuous_sampleToPath (r : ℕ) : Continuous (sampleToPath r) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro v w
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun t => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  exact PiLp.norm_apply_le (v - w) (gridIndexLast r t)

private noncomputable def sampledClockPath {m : ℕ} (r : ℕ) (a : Fin m → ℝ)
    (u : Fin m → unitInterval) : D 1 ℝ :=
  sampleToPath r (WithLp.toLp 2 (fun j => clockSum a u (gridPoint r j)))

private theorem measurable_sampledClockPath {m r : ℕ} (a : Fin m → ℝ) :
    Measurable (sampledClockPath r a) := by
  apply (continuous_sampleToPath r).measurable.comp
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro j
  have hh (u : Fin m → unitInterval) :
      clockSum a u (gridPoint r j) = ∑ i, a i * clockIndicator (gridPoint r j) (u i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : u i ≤ gridPoint r j <;> simp [clockIndicator, h]
  simpa only [hh] using measurable_clockEval a (gridPoint r j)

private theorem dist_sampledClockPath_le {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hmr : r ≤ m) (a : Fin m → ℝ) (u : Fin m → unitInterval)
    (hu : Function.Injective u) (hu0 : ∀ i, 0 < u i)
    (hcount : ∀ s, dist (clockTime u s : ℝ) (s : ℝ) ≤ 1 / r)
    {ε : ℝ} (hosc : ∀ s t : unitInterval, dist (s : ℝ) (t : ℝ) ≤ 3 / r →
      dist (clockSum a u s) (clockSum a u t) ≤ ε) :
    dist (sampledClockPath r a u) (finStepPath m 1 (a ∘ Tuple.sort u)) ≤ ε := by
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun t => ?_)
  let j := ⌊(m : ℝ) * (t : ℝ)⌋₊
  obtain ⟨s, hs⟩ := clockCount_surjOn hu hu0 (floor_le_grid m t)
  have heq : clockTime u s = gridPoint m j := by
    apply Subtype.ext
    rw [coe_gridPoint (floor_le_grid m t)]
    exact congrArg (fun k : ℕ => (k : ℝ) / m) hs
  have hval : finStepPath m 1 (a ∘ Tuple.sort u) t = clockSum a u s := by
    rw [clockSum, ← finStepPath_sort_apply a u s]
    simp only [finStepPath_apply, heq]
    have hfloor : ⌊(m : ℝ) * (gridPoint m j : ℝ)⌋₊ = j := by
      rw [coe_gridPoint (floor_le_grid m t)]
      rw [show (m : ℝ) * ((j : ℝ) / m) = j by field_simp [Nat.cast_ne_zero.mpr hm.ne']]
      exact Nat.floor_natCast _
    rw [hfloor]
  rw [hval]
  change dist (clockSum a u (gridPoint r ⌊(r : ℝ) * (t : ℝ)⌋₊)) (clockSum a u s) ≤ ε
  apply hosc
  have hd := dist_triangle4 (gridPoint r ⌊(r : ℝ) * (t : ℝ)⌋₊ : ℝ) (t : ℝ)
    (gridPoint m j : ℝ) (s : ℝ)
  have hct := hcount s
  rw [heq] at hct
  rw [dist_comm (t : ℝ)] at hd
  have hh : (1 : ℝ) / m ≤ 1 / r := one_div_le_one_div_of_le (Nat.cast_pos.mpr hr) (by exact_mod_cast hmr)
  have hj : dist (gridPoint m j : ℝ) (t : ℝ) ≤ 1 / m := floor_gridPoint_dist hm t
  calc
    _ ≤ _ := hd
    _ ≤ 1 / (r : ℝ) + 1 / r + 1 / r :=
      add_le_add (add_le_add (floor_gridPoint_dist hr t) (hj.trans hh)) hct
    _ = _ := by ring

private theorem real_clockMeasure_le_one {m : ℕ} (A : Set (Fin m → unitInterval)) :
    (clockMeasure m).real A ≤ 1 := by
  simpa only [probReal_univ] using
    measureReal_mono (μ := clockMeasure m) (Set.subset_univ A)

private theorem limsup_gridApprox_le {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (a : (n : ℕ) → Fin (m n) → ℝ) {r : ℕ} (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    limsup (fun n => (clockMeasure (m n)).real
      {u | ε ≤ dist (sampledClockPath r (a n) u) (finStepPath (m n) 1 (a n ∘ Tuple.sort u))})
      atTop ≤
    limsup (fun n => (clockMeasure (m n)).real
      {u | ∃ s t : unitInterval, dist (s : ℝ) (t : ℝ) ≤ 3 / r ∧
        ε / 2 ≤ dist (clockSum (a n) u s) (clockSum (a n) u t)}) atTop := by
  let A (n : ℕ) := {u | ε ≤ dist (sampledClockPath r (a n) u)
    (finStepPath (m n) 1 (a n ∘ Tuple.sort u))}
  let B (n : ℕ) := {u | ∃ s t : unitInterval, dist (s : ℝ) (t : ℝ) ≤ 3 / r ∧
    ε / 2 ≤ dist (clockSum (a n) u s) (clockSum (a n) u t)}
  let C (n : ℕ) := {u : Fin (m n) → unitInterval | ∃ t : unitInterval,
    1 / (r : ℝ) ≤ dist (clockTime u t : ℝ) (t : ℝ)}
  let P (n : ℕ) := clockMeasure (m n)
  have hc : Tendsto (fun n => (P n).real (C n)) atTop (𝓝 0) :=
    uniform_clockTime hm (by positivity)
  have hle : ∀ᶠ n in atTop, (P n).real (A n) ≤ (P n).real (B n) + (P n).real (C n) := by
    filter_upwards [hm.eventually (eventually_ge_atTop r)] with n hn
    have hsub : ∀ᵐ u ∂P n, u ∈ A n → u ∈ B n ∪ C n := by
      filter_upwards [ae_injective_clocks (m n), ae_pos_clocks (m n)] with u hu hu0 ha
      by_contra hb
      have hb₁ : u ∉ B n := fun h => hb (Or.inl h)
      have hb₂ : u ∉ C n := fun h => hb (Or.inr h)
      have h := dist_sampledClockPath_le (hr.trans_le hn) hr hn (a n) u hu hu0
        (fun s => le_of_lt (lt_of_not_ge (fun h => hb₂ ⟨s, h⟩)))
        (fun s t hst => le_of_lt (lt_of_not_ge (fun h => hb₁ ⟨s, t, hst, h⟩)))
      exact ((not_le_of_gt (half_lt_self hε)) (ha.trans h))
    have hp : (P n).real (A n) ≤ (P n).real (B n ∪ C n) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    exact hp.trans (measureReal_union_le _ _)
  have hlow (D : (n : ℕ) → Set (Fin (m n) → unitInterval)) :
      IsBoundedUnder (· ≥ ·) atTop (fun n => (P n).real (D n)) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => measureReal_nonneg)
  have hupp (D : (n : ℕ) → Set (Fin (m n) → unitInterval)) :
      IsBoundedUnder (· ≤ ·) atTop (fun n => (P n).real (D n)) :=
    isBoundedUnder_of_eventually_le (a := 1)
      (Eventually.of_forall fun n => real_clockMeasure_le_one (D n))
  have hlimC := hc.limsup_eq
  have hl := limsup_add_le (f := atTop) (u := fun n => (P n).real (B n))
    (v := fun n => (P n).real (C n)) (hlow B) (hupp B)
    (hlow C).isCoboundedUnder_le (hupp C)
  rw [hlimC, add_zero] at hl
  have hCobA : IsCoboundedUnder (· ≤ ·) atTop (fun n => (P n).real (A n)) :=
    (hlow A).isCoboundedUnder_le
  have hBoundBC : IsBoundedUnder (· ≤ ·) atTop
      (fun n => (P n).real (B n) + (P n).real (C n)) :=
    isBoundedUnder_of_eventually_le (a := 1 + 1)
      (Eventually.of_forall fun n => add_le_add
        (real_clockMeasure_le_one (B n)) (real_clockMeasure_le_one (C n)))
  exact (limsup_le_limsup hle hCobA hBoundBC).trans hl

/-- Uniform oscillation bounds for the independent-clock sums suffice for weak convergence of
the permutation paths. The bound is needed only in the limit over the mesh size. -/
private theorem tendsto_permutedPathLaw_of_clockOscillation {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (a : (n : ℕ) → Fin (m n) → ℝ) (hsum : Tendsto (fun n => ∑ i, a n i) atTop (𝓝 0))
    (hsq : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    (hosc : ∀ η : ℝ, 0 < η →
      Tendsto (fun r : ℕ => limsup (fun n =>
        (Measure.pi (fun _ : Fin (m n) => (volume : Measure unitInterval))).real
        {u | ∃ s t : unitInterval, dist (s : ℝ) (t : ℝ) ≤ 3 / (r : ℝ) ∧
          η ≤ dist (∑ i, if u i ≤ s then a n i else 0) (∑ i, if u i ≤ t then a n i else 0)})
        atTop) atTop (𝓝 0)) :
    ConvergesInLaw (fun n => permutedPathLaw (a n)) atTop
      (bridgeD 1 : Measure (D 1 ℝ)) := by
  let μ (n : ℕ) : ProbabilityMeasure (Fin (m n) → unitInterval) := ⟨clockMeasure (m n), inferInstance⟩
  let F (n : ℕ) (u : Fin (m n) → unitInterval) := finStepPath (m n) 1 (a n ∘ Tuple.sort u)
  have hF (n : ℕ) : Measurable (F n) :=
    (show Measurable fun π : Equiv.Perm (Fin (m n)) =>
      finStepPath (m n) 1 (a n ∘ π) from Measurable.of_discrete).comp (measurable_sortClocks _)
  have hlim : Tendsto (fun n => (μ n).map (F n)) atTop (𝓝 (bridgeD 1)) := by
    apply BGW.Probability.tendsto_of_tendsto_approx μ hF
      (fun r n => measurable_sampledClockPath (a n) (r := r))
      (Z := fun r => (bridgeD 1).map (gridProjection r))
    · intro r
      have hg := (tendsto_clockFiniteDimensional a hsum hsq hmax
        (fun j : Fin (r + 1) => gridPoint r j)).continuous_comp (continuous_sampleToPath r)
      exact hg.tendsto
    · have h := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto (bridgeD 1)
        measurable_gridProjection measurable_id (ae_of_all _ tendsto_gridProjection)
      have hid : (bridgeD 1).map id = bridgeD 1 :=
        ProbabilityMeasure.toMeasure_injective Measure.map_id
      rwa [hid] at h
    · intro ε hε
      apply squeeze_zero' ?_ ?_ (hosc (ε / 2) (half_pos hε))
      · refine Eventually.of_forall fun r => le_limsup_of_le
          (isBoundedUnder_of_eventually_le (a := 1)
            (Eventually.of_forall fun n => real_clockMeasure_le_one
              {u | ε ≤ dist (sampledClockPath r (a n) u) (F n u)})) ?_
        intro b hb
        obtain ⟨n, hn⟩ := hb.exists
        exact measureReal_nonneg.trans hn
      · filter_upwards [eventually_gt_atTop 0] with r hr
        exact limsup_gridApprox_le hm a hr hε
  intro f
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f
  have hmap (n : ℕ) : ((μ n).map (F n) : Measure (D 1 ℝ)) = permutedPathLaw (a n) :=
    map_sortClocks_finStepPath (a n)
  simpa only [hmap] using h

/-! ## Exponential bounds for the clock oscillation -/

private noncomputable def arrivalHistory {m : ℕ} (A : ℕ → Set unitInterval)
    (k : ℕ) (u : Fin m → unitInterval) (i : Fin m) (j : Fin (k + 1)) : Bool := by
  classical
  exact if u i ∈ A j then true else false

private theorem measurable_arrivalHistory {m : ℕ} {A : ℕ → Set unitInterval}
    (hA : ∀ k, MeasurableSet (A k)) (k : ℕ) :
    Measurable (arrivalHistory (m := m) A k) := by
  classical
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact Measurable.ite ((hA j).preimage (measurable_pi_apply i))
    measurable_const measurable_const

private noncomputable def arrivalFiltration {m : ℕ} {A : ℕ → Set unitInterval}
    (hA : ∀ k, MeasurableSet (A k)) : Filtration ℕ (inferInstance : MeasurableSpace (Fin m → unitInterval)) where
  seq k := MeasurableSpace.comap (arrivalHistory A k) inferInstance
  mono' k l hkl := by
    let r (v : Fin m → Fin (l + 1) → Bool) (i : Fin m) (j : Fin (k + 1)) :=
      v i (Fin.castLE (Nat.succ_le_succ hkl) j)
    have hr : Measurable r := Measurable.of_eval fun i =>
      Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_pi_apply i)
    change MeasurableSpace.comap (r ∘ arrivalHistory A l) _ ≤
      MeasurableSpace.comap (arrivalHistory A l) _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hr.comap_le
  le' k := (measurable_arrivalHistory hA k).comap_le

private noncomputable def arrivalSurvival (A : ℕ → Set unitInterval) (k : ℕ) (x : unitInterval) : ℝ :=
  (A k)ᶜ.indicator 1 x / (1 - volume.real (A k))

private theorem measurable_arrivalSurvival {A : ℕ → Set unitInterval}
    (hA : ∀ k, MeasurableSet (A k)) (k : ℕ) : Measurable (arrivalSurvival A k) :=
  (measurable_const.indicator (hA k).compl).div_const _

private theorem stronglyMeasurable_arrivalSurvival {m : ℕ} {A : ℕ → Set unitInterval}
    (hA : ∀ k, MeasurableSet (A k)) (k : ℕ) (i : Fin m) :
    StronglyMeasurable[arrivalFiltration hA k] (fun u => arrivalSurvival A k (u i)) := by
  classical
  let g (w : Fin m → Fin (k + 1) → Bool) : ℝ :=
    (if w i (Fin.last k) then 0 else 1) / (1 - volume.real (A k))
  have hg : Measurable g := (Measurable.ite
    (measurableSet_eq_fun ((measurable_pi_apply _).comp (measurable_pi_apply i)) measurable_const)
    measurable_const measurable_const).div_const _
  have heq : (fun u => arrivalSurvival A k (u i)) = g ∘ arrivalHistory A k := by
    funext u
    by_cases h : u i ∈ A k <;> simp [arrivalSurvival, g, arrivalHistory, h]
  rw [heq]
  exact (hg.comp (comap_measurable _)).stronglyMeasurable

private theorem integral_arrivalSurvival_atom {m : ℕ} {A : ℕ → Set unitInterval}
    (hA : ∀ k, MeasurableSet (A k)) (hmono : Monotone A)
    (hvol : ∀ k, volume.real (A k) < 1)
    {k l : ℕ} (hkl : k ≤ l) (i : Fin m) (w : Fin m → Fin (k + 1) → Bool) :
    ∫ u in arrivalHistory A k ⁻¹' {w}, arrivalSurvival A l (u i) ∂clockMeasure m =
      ∫ u in arrivalHistory A k ⁻¹' {w}, arrivalSurvival A k (u i) ∂clockMeasure m := by
  classical
  let E (j : Fin m) := {x : unitInterval | ∀ q : Fin (k + 1),
    (if x ∈ A q then true else false) = w j q}
  have hE (j : Fin m) : MeasurableSet (E j) := by
    rw [show E j = ⋂ q : Fin (k + 1), {x : unitInterval |
      (if x ∈ A q then true else false) = w j q} by ext x; simp [E]]
    exact MeasurableSet.iInter fun q => (Measurable.ite (hA q)
      measurable_const measurable_const) (measurableSet_singleton _)
  have heq : arrivalHistory A k ⁻¹' {w} = Set.univ.pi E := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, E, Set.mem_ofPred_eq,
      arrivalHistory, funext_iff]
  let R (v : ℕ) := {u : Fin m → unitInterval | u i ∈ (A v)ᶜ}
  have hR (v : ℕ) : MeasurableSet (R v) := (hA v).compl.preimage (measurable_pi_apply i)
  have hInt (v : ℕ) :
      ∫ u in arrivalHistory A k ⁻¹' {w}, arrivalSurvival A v (u i) ∂clockMeasure m =
        (clockMeasure m).real ((Set.univ.pi E) ∩ R v) / (1 - volume.real (A v)) := by
    rw [heq]
    simp only [arrivalSurvival]
    rw [integral_div]
    change (∫ u in Set.univ.pi E, (R v).indicator 1 u ∂clockMeasure m) / _ = _
    rw [setIntegral_indicator (hR v)]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  rw [hInt l, hInt k]
  have hrect (v : ℕ) : (Set.univ.pi E) ∩ R v =
      Set.univ.pi (fun j => if j = i then E j ∩ (A v)ᶜ else E j) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_univ_pi, R, Set.mem_ofPred_eq]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j
        simp [h.1, h.2]
      · simp [hj, h.1]
    · intro h
      constructor
      · intro j
        by_cases hj : j = i
        · subst j
          exact (by simpa using h i : u i ∈ E i ∧ u i ∈ (A v)ᶜ).1
        · simpa only [ite_eq_right hj] using h j
      · exact (by simpa using h i : u i ∈ E i ∧ u i ∈ (A v)ᶜ).2
  have hmass (v : ℕ) : (clockMeasure m).real ((Set.univ.pi E) ∩ R v) =
      volume.real (E i ∩ (A v)ᶜ) * ∏ j ∈ Finset.univ.erase i, volume.real (E j) := by
    rw [hrect, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true, measureReal_def]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [hmass l, hmass k]
  have hsub {v : ℕ} (hv : k ≤ v) {x : unitInterval} (hx : x ∉ A v) (q : Fin (k + 1)) :
      x ∉ A q := fun hxq => hx (hmono (show q.val ≤ v by omega) hxq)
  by_cases hw : ∀ q, w i q = false
  · have hset (v : ℕ) (hv : k ≤ v) : E i ∩ (A v)ᶜ = (A v)ᶜ := by
      refine Set.inter_eq_right.mpr fun x hx q => ?_
      rw [ite_eq_right (hsub hv hx q), hw q]
    rw [hset l hkl, hset k le_rfl, probReal_compl_eq_one_sub (hA l), probReal_compl_eq_one_sub (hA k)]
    field_simp [ne_of_gt (sub_pos.mpr (hvol l)), ne_of_gt (sub_pos.mpr (hvol k))]
  · have hset (v : ℕ) (hv : k ≤ v) : E i ∩ (A v)ᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hw
      intro q
      have h := hx.1 q
      rw [ite_eq_right (hsub hv hx.2 q)] at h
      exact h.symm
    rw [hset l hkl, hset k le_rfl]
    simp

private theorem martingale_arrivalSurvival {m : ℕ} {A : ℕ → Set unitInterval}
    (hA : ∀ k, MeasurableSet (A k)) (hmono : Monotone A)
    (hvol : ∀ k, volume.real (A k) < 1) (i : Fin m) :
    Martingale (fun k u => arrivalSurvival A k (u i)) (arrivalFiltration hA) (clockMeasure m) := by
  classical
  have hint (k : ℕ) : Integrable (fun u : Fin m → unitInterval => arrivalSurvival A k (u i))
      (clockMeasure m) := by
    exact ((integrable_const (1 : ℝ)).indicator ((hA k).compl.preimage
      (measurable_pi_apply i))).div_const _
  refine ⟨fun k => stronglyMeasurable_arrivalSurvival hA k i, fun k l hkl => ?_⟩
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((arrivalFiltration hA).le k) (hint l)
    (fun s hs _ => (hint k).integrableOn) ?_
    (stronglyMeasurable_arrivalSurvival hA k i).aestronglyMeasurable
  intro s hs _
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hdis : Pairwise (fun v w : S => Disjoint
      (arrivalHistory A k ⁻¹' ({v.val} : Set _)) (arrivalHistory A k ⁻¹' {w.val})) := by
    intro v w hvw
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact hvw (Subtype.ext (hu.symm.trans hv))
  have hset : arrivalHistory A k ⁻¹' S = ⋃ v : S, arrivalHistory A k ⁻¹' {v.val} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨v, h, hv⟩ => hv ▸ h⟩
  have hMeas (v : S) : MeasurableSet (arrivalHistory A k ⁻¹' {v.val}) :=
    measurable_arrivalHistory hA k (measurableSet_singleton _)
  rw [hset, integral_iUnion_fintype hMeas hdis (fun _ => (hint k).integrableOn),
    integral_iUnion_fintype hMeas hdis (fun _ => (hint l).integrableOn)]
  exact Finset.sum_congr rfl fun v _ => (integral_arrivalSurvival_atom hA hmono hvol hkl i v.val).symm

private noncomputable def arrivalMartingale {m : ℕ} (a : Fin m → ℝ)
    (A : ℕ → Set unitInterval) (k : ℕ) (u : Fin m → unitInterval) : ℝ :=
  ∑ i, a i * (1 - arrivalSurvival A k (u i))

private theorem martingale_arrival {m : ℕ} (a : Fin m → ℝ) {A : ℕ → Set unitInterval}
    (hA : ∀ k, MeasurableSet (A k)) (hmono : Monotone A)
    (hvol : ∀ k, volume.real (A k) < 1) :
    Martingale (arrivalMartingale a A) (arrivalFiltration hA) (clockMeasure m) := by
  have hterm (i : Fin m) : Martingale (fun k u => a i * (1 - arrivalSurvival A k (u i)))
      (arrivalFiltration hA) (clockMeasure m) :=
    ((martingale_const _ _ (1 : ℝ)).sub (martingale_arrivalSurvival hA hmono hvol i)).smul (a i)
  have hsum (s : Finset (Fin m)) :
      Martingale (∑ i ∈ s, fun k u => a i * (1 - arrivalSurvival A k (u i)))
        (arrivalFiltration hA) (clockMeasure m) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using martingale_zero ℝ _ _
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hterm i).add ih
  convert hsum Finset.univ using 1
  funext k u
  rw [Finset.sum_apply, Finset.sum_apply]
  rfl

private theorem exp_martingale_maximal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P)
    (hE : ∀ k, Integrable (fun u => Real.exp (M k u)) P) (K : ℕ) (b : ℝ) :
    P.real {u | ∃ k ≤ K, b ≤ M k u} ≤
      Real.exp (-b) * ∫ u, Real.exp (M K u) ∂P := by
  let f (k : ℕ) (u : Ω) := Real.exp (M k u)
  have hsub : Submartingale f ℱ P := by
    refine ⟨fun k => Real.continuous_exp.comp_stronglyMeasurable (hM.stronglyMeasurable k),
      fun k l hkl => ?_, hE⟩
    have h := ConvexOn.map_condExp_le_univ (ℱ.le k) convexOn_exp
      Real.continuous_exp.lowerSemicontinuous (hM.integrable l) (hE l)
    filter_upwards [h, hM.condExp_ae_eq hkl] with u hu heu
    change Real.exp (M k u) ≤ P[Real.exp ∘ M l | ℱ k] u
    simpa only [Function.comp_apply, heu, f] using hu
  let v : ℝ≥0 := (Real.exp b).toNNReal
  let B : Set Ω := {u | (v : ℝ) ≤ (Finset.range (K + 1)).sup'
    Finset.nonempty_range_add_one (fun k => f k u)}
  have hset : B = {u | ∃ k ≤ K, b ≤ M k u} := by
    ext u
    simp only [B, v, Set.mem_ofPred_eq, Real.coe_toNNReal _ (Real.exp_nonneg _), Finset.le_sup'_iff,
      Finset.mem_range, Nat.lt_succ_iff, f, Real.exp_le_exp]
  have h := maximal_ineq hsub (fun k u => Real.exp_nonneg _) (ε := v) K
  change (v : ℝ≥0∞) * P B ≤ ENNReal.ofReal (∫ u in B, f K u ∂P) at h
  have hb : (0 : ℝ) ≤ ∫ u in B, f K u ∂P :=
    integral_nonneg_of_ae (ae_of_all _ fun _ => Real.exp_nonneg _)
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.exp_nonneg _),
    ENNReal.toReal_ofReal hb] at hR
  have hi := setIntegral_le_integral (hE K) (ae_of_all _ fun _ => Real.exp_nonneg _) (s := B)
  rw [← hset]
  have hout := mul_le_mul_of_nonneg_left (hR.trans hi) (Real.exp_nonneg (-b))
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hout

private theorem exp_arrival_integrable {m : ℕ} (a : Fin m → ℝ) (A : ℕ → Set unitInterval)
    (hA : ∀ k, MeasurableSet (A k)) (k : ℕ) :
    Integrable (fun u => Real.exp (arrivalMartingale a A k u)) (clockMeasure m) := by
  have hf : Measurable (fun u => Real.exp (arrivalMartingale a A k u)) :=
    Real.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_const.sub ((measurable_arrivalSurvival hA k).comp (measurable_pi_apply i))).const_mul _))
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bound hf.aestronglyMeasurable
    (Real.exp (∑ i, |a i| * (1 + |(1 - volume.real (A k))⁻¹|)))
  refine ae_of_all _ fun u => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  apply Finset.sum_le_sum
  intro i _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  classical
  by_cases hu : u i ∈ A k <;> simp [arrivalSurvival, hu]

private theorem integral_exp_arrival_factor {A : ℕ → Set unitInterval} (k : ℕ)
    (hA : MeasurableSet (A k)) (hp : volume.real (A k) ≤ 1 / 2)
    (c : ℝ) (hc : |c| ≤ 1) :
    (∫ x, Real.exp (c * (1 - arrivalSurvival A k x))) ≤
      Real.exp (2 * volume.real (A k) * c ^ 2) := by
  classical
  let p := volume.real (A k)
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : 0 < 1 - p := by dsimp [p]; linarith
  let d := -c * p / (1 - p)
  have hd : |d| ≤ 1 := by
    dsimp [d]
    rw [abs_div, abs_of_pos hp1, abs_mul, abs_neg, abs_of_nonneg hp0, div_le_one hp1]
    exact (mul_le_of_le_one_left hp0 hc).trans (by dsimp [p]; linarith)
  have he (z : ℝ) (hz : |z| ≤ 1) : Real.exp z ≤ 1 + z + z ^ 2 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := z) (by rwa [Real.norm_eq_abs])
    have h' := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, sq_abs] using h)
    linarith only [h']
  have hpoint (x : unitInterval) : c * (1 - arrivalSurvival A k x) =
      if x ∈ A k then c else d := by
    by_cases h : x ∈ A k
    · simp [arrivalSurvival, h]
    · simp only [ite_eq_right h, arrivalSurvival, Set.indicator_of_mem (show x ∈ (A k)ᶜ from h), Pi.one_apply, d, p]
      field_simp [show 1 - volume.real (A k) ≠ 0 from hp1.ne']
      ring
  simp_rw [hpoint, apply_ite Real.exp]
  change (∫ x, (A k).piecewise (fun _ => Real.exp c) (fun _ => Real.exp d) x) ≤ _
  rw [integral_piecewise hA (integrable_const _).integrableOn (integrable_const _).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, probReal_compl_eq_one_sub hA]
  change p * Real.exp c + (1 - p) * Real.exp d ≤ _
  calc
    _ ≤ p * (1 + c + c ^ 2) + (1 - p) * (1 + d + d ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (he c hc) hp0)
        (mul_le_mul_of_nonneg_left (he d hd) hp1.le)
    _ = 1 + p / (1 - p) * c ^ 2 := by dsimp [d]; field_simp; ring
    _ ≤ 1 + 2 * p * c ^ 2 := by
      have hh : p / (1 - p) ≤ 2 * p :=
        (div_le_iff₀ hp1).mpr (by nlinarith only [mul_nonneg hp0 (show 0 ≤ 1 - 2 * p by linarith)])
      exact add_le_add_right (mul_le_mul_of_nonneg_right hh (sq_nonneg c)) 1
    _ ≤ _ := Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _)

private theorem integral_exp_arrival_bound {m : ℕ} (a : Fin m → ℝ) {A : ℕ → Set unitInterval}
    {k : ℕ} (hA : MeasurableSet (A k)) (hp : volume.real (A k) ≤ 1 / 2)
    (ha : ∀ i, |a i| ≤ 1) :
    (∫ u, Real.exp (arrivalMartingale a A k u) ∂clockMeasure m) ≤
      Real.exp (2 * volume.real (A k) * ∑ i, a i ^ 2) := by
  simp only [arrivalMartingale, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (μ := fun _ : Fin m => (volume : Measure unitInterval))
    (fun i x => Real.exp (a i * (1 - arrivalSurvival A k x))), Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀
    (fun i _ => integral_nonneg (fun _ => Real.exp_nonneg _))
    (fun i _ => integral_exp_arrival_factor k hA hp (a i) (ha i))

private theorem real_clockInterval (s t : unitInterval) (hst : s ≤ t) :
    (volume : Measure unitInterval).real (Set.Ioc s t) = (t : ℝ) - (s : ℝ) := by
  rw [measureReal_def, unitInterval.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

private theorem arrivalMartingale_eq {m : ℕ} (a : Fin m → ℝ) (s t : unitInterval)
    (hst : s ≤ t) (hlt : (t : ℝ) - s < 1) (u : Fin m → unitInterval) {g : ℕ → unitInterval} (k : ℕ)
    (hk : g k = t) :
    arrivalMartingale a (fun j => Set.Ioc s (g j)) k u =
      ((clockSum a u t - clockSum a u s) - ((t : ℝ) - s) * ∑ i, a i) /
        (1 - ((t : ℝ) - s)) := by
  simp only [arrivalMartingale, arrivalSurvival, hk, real_clockInterval s t hst, clockSum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_div]
  have hden := (sub_pos.mpr hlt).ne'
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : u i ≤ s
  · have ht := hs.trans hst
    have hu : u i ∈ (Set.Ioc s t)ᶜ := fun h => (not_lt_of_ge hs) h.1
    simp only [Set.indicator_of_mem hu, Pi.one_apply, ite_eq_left hs, ite_eq_left ht]
    field_simp [hden]
    ring
  · by_cases ht : u i ≤ t
    · have hu : u i ∉ (Set.Ioc s t)ᶜ := fun h => h ⟨lt_of_not_ge hs, ht⟩
      simp only [Set.indicator_of_notMem hu, zero_div, sub_zero, mul_one, ite_eq_right hs, ite_eq_left ht]
      field_simp [hden]
    · have hu : u i ∈ (Set.Ioc s t)ᶜ := fun h => ht h.2
      simp only [Set.indicator_of_mem hu, Pi.one_apply, ite_eq_right hs, ite_eq_right ht, sub_zero]
      field_simp [hden]
      ring

private theorem finite_clockBlock_tail {m : ℕ} (a : Fin m → ℝ) {s t : unitInterval}
    {L : ℝ} (hL : (t : ℝ) - s ≤ L) (hL' : L ≤ 1 / 2)
    {g : ℕ → unitInterval} (hg : Monotone g) (hs : ∀ k, s ≤ g k) (ht : ∀ k, g k ≤ t)
    {z η : ℝ} (hz : 0 < z) (hη : 0 < η) (hmax : ∀ i, z * |a i| ≤ 1)
    (hsum : |∑ i, a i| ≤ η / 2) (K : ℕ) :
    (clockMeasure m).real {u | ∃ k ≤ K, η ≤ dist (clockSum a u (g k)) (clockSum a u s)} ≤
      2 * Real.exp (2 * L * z ^ 2 * (∑ i, a i ^ 2) - z * η / 2) := by
  let A (k : ℕ) := Set.Ioc s (g k)
  have hA (k : ℕ) : MeasurableSet (A k) := measurableSet_Ioc
  have hmono : Monotone A := fun _ _ h _ hx => ⟨hx.1, hx.2.trans (hg h)⟩
  have hp (k : ℕ) : volume.real (A k) ≤ L := by
    rw [real_clockInterval s (g k) (hs k)]
    exact (sub_le_sub_right (show (g k : ℝ) ≤ (t : ℝ) from ht k) _).trans hL
  have hvol (k : ℕ) : volume.real (A k) < 1 := (hp k).trans_lt (hL'.trans_lt (by norm_num))
  let a' (i : Fin m) := z * a i
  have htail (b : Fin m → ℝ) (hb : ∀ i, |b i| ≤ 1)
      (hbq : ∑ i, b i ^ 2 = z ^ 2 * ∑ i, a i ^ 2) :
      (clockMeasure m).real {u | ∃ k ≤ K, z * η / 2 ≤ arrivalMartingale b A k u} ≤
        Real.exp (2 * L * z ^ 2 * (∑ i, a i ^ 2) - z * η / 2) := by
    have hh := exp_martingale_maximal (martingale_arrival b hA hmono hvol)
      (exp_arrival_integrable b A hA) K (z * η / 2)
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (integral_exp_arrival_bound b (hA K) ((hp K).trans hL') hb) (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add, hbq]
    apply Real.exp_le_exp_of_le
    have hq : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_right (hp K) (mul_nonneg (sq_nonneg z) hq)
    nlinarith only [this]
  have hmax' (i : Fin m) : |a' i| ≤ 1 := by simpa [a', abs_mul, abs_of_pos hz] using hmax i
  have hsq' : ∑ i, a' i ^ 2 = z ^ 2 * ∑ i, a i ^ 2 := by simp only [a', mul_pow, Finset.mul_sum]
  have hneg (k u) : arrivalMartingale (-a') A k u = -arrivalMartingale a' A k u := by
    simp only [arrivalMartingale, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have h₁ := htail a' hmax' hsq'
  have h₂ := htail (-a') (fun i => by simpa only [Pi.neg_apply, abs_neg] using hmax' i)
    (by simpa only [Pi.neg_apply, neg_sq] using hsq')
  refine (measureReal_mono (s₂ := {u | ∃ k ≤ K, z * η / 2 ≤ arrivalMartingale a' A k u} ∪
    {u | ∃ k ≤ K, z * η / 2 ≤ arrivalMartingale (-a') A k u}) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)))
  rintro u ⟨k, hk, h⟩
  let p := (g k : ℝ) - s
  have hp0 : 0 ≤ p := sub_nonneg.mpr (hs k)
  have hp1 : p ≤ 1 / 2 := by simpa only [A, real_clockInterval s (g k) (hs k)] using (hp k).trans hL'
  have hpos : 0 < 1 - p := by linarith only [hp1]
  have he : arrivalMartingale a' A k u =
      z * ((clockSum a u (g k) - clockSum a u s) - p * ∑ i, a i) / (1 - p) := by
    rw [mul_div_assoc, ← arrivalMartingale_eq a s (g k) (hs k) (by linarith only [hp1]) u k rfl]
    simp only [arrivalMartingale, a', mul_assoc, Finset.mul_sum]
    rfl
  have hprod : |p * ∑ i, a i| ≤ η / 2 := by
    rw [abs_mul, abs_of_nonneg hp0]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hp1])).trans hsum
  rw [Real.dist_eq] at h
  have hl : z * η / 2 ≤ |arrivalMartingale a' A k u| := by
    rw [he, abs_div, abs_of_pos hpos, abs_mul, abs_of_pos hz, le_div_iff₀ hpos]
    have hr := abs_sub_abs_le_abs_sub (clockSum a u (g k) - clockSum a u s) (p * ∑ i, a i)
    have hA' := mul_le_mul_of_nonneg_left (show η / 2 ≤
      |(clockSum a u (g k) - clockSum a u s) - p * ∑ i, a i| by linarith only [h, hr, hprod]) hz.le
    nlinarith only [hA', mul_nonneg (mul_nonneg hz.le hη.le) hp0]
  rw [abs_eq_max_neg, le_max_iff] at hl
  rcases hl with hpos' | hneg'
  · exact Or.inl ⟨k, hk, hpos'⟩
  · exact Or.inr ⟨k, hk, by rwa [hneg]⟩

private theorem clockBlock_tail {m : ℕ} (a : Fin m → ℝ) {s t : unitInterval}
    (hst : s ≤ t) {L : ℝ} (hL : (t : ℝ) - s ≤ L) (hL' : L ≤ 1 / 2)
    {z η : ℝ} (hz : 0 < z) (hη : 0 < η) (hmax : ∀ i, z * |a i| ≤ 1)
    (hsum : |∑ i, a i| ≤ η / 2) :
    (clockMeasure m).real {u | ∃ w ∈ Set.Icc s t, η ≤ dist (clockSum a u w) (clockSum a u s)} ≤
      2 * Real.exp (2 * L * z ^ 2 * (∑ i, a i ^ 2) - z * η / 2) := by
  classical
  let D := (Set.Icc s t ∩ Subtype.val ⁻¹' Set.range (fun q : ℚ => (q : ℝ))) ∪ {t}
  have hD : D.Countable :=
    ((Set.countable_range (fun q : ℚ => (q : ℝ))).preimage Subtype.val_injective
      |>.mono Set.inter_subset_right).union (Set.countable_singleton _)
  have htD : t ∈ D := Or.inr rfl
  have hDI : D ⊆ Set.Icc s t := by
    intro w h
    rcases h with h | h
    · exact h.1
    · have hw : w = t := h
      rw [hw]
      exact ⟨hst, le_rfl⟩
  obtain ⟨d, hd⟩ := hD.exists_surjective ⟨t, htD⟩
  let E (N : ℕ) := {u | ∃ k ≤ N, η ≤ dist (clockSum a u (d k)) (clockSum a u s)}
  let b := 2 * Real.exp (2 * L * z ^ 2 * (∑ i, a i ^ 2) - z * η / 2)
  have hE (N : ℕ) : MeasurableSet (E N) := by
    let B (k : ℕ) := {u | η ≤ dist (clockSum a u (d k)) (clockSum a u s)}
    have hmeas (w : unitInterval) : Measurable (fun u => clockSum a u w) := by
      apply Finset.measurable_fun_sum
      intro i _
      exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
    have hB (k : ℕ) : MeasurableSet (B k) := measurableSet_le measurable_const
      ((hmeas _).dist (hmeas _))
    rw [show E N = ⋃ k : Fin (N + 1), B k by
      ext u
      simp only [E, B, Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_iff, Nat.lt_succ_iff]
      exact exists_congr fun _ => exists_prop.symm]
    exact MeasurableSet.iUnion fun k => hB k
  have hbound (N : ℕ) : (clockMeasure m).real (E N) ≤ b := by
    let S := (Finset.range (N + 1)).image (fun j => (d j : unitInterval))
    let g (j : ℕ) := if hj : j < S.card then S.orderEmbOfFin rfl ⟨j, hj⟩ else t
    have hSI (w : unitInterval) (hw : w ∈ S) : w ∈ Set.Icc s t := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      exact hDI (d j).2
    have hs (k : ℕ) : s ≤ g k := by
      by_cases hk : k < S.card
      · simp only [g, dite_eq_left hk]
        exact (hSI _ (Finset.orderEmbOfFin_mem _ _ _)).1
      · simpa [g, hk] using hst
    have ht (k : ℕ) : g k ≤ t := by
      by_cases hk : k < S.card
      · simp only [g, dite_eq_left hk]
        exact (hSI _ (Finset.orderEmbOfFin_mem _ _ _)).2
      · simp [g, hk]
    have hg : Monotone g := by
      intro j k hjk
      by_cases hk : k < S.card
      · simp only [g, dite_eq_left hk, dite_eq_left (hjk.trans_lt hk)]
        exact (S.orderEmbOfFin rfl).monotone hjk
      · exact (ht j).trans (by simp [g, hk])
    refine (measureReal_mono (s₂ := {u | ∃ k ≤ S.card,
      η ≤ dist (clockSum a u (g k)) (clockSum a u s)}) ?_).trans
      (finite_clockBlock_tail a hL hL' hg hs ht hz hη hmax hsum _)
    rintro u ⟨k, hk, hu⟩
    have hmem : (d k : unitInterval) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hj' : (d k : unitInterval) ∈ Set.range (S.orderEmbOfFin (k := S.card) rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, hj⟩ := hj'
    exact ⟨j, j.isLt.le, by simpa only [g, dite_eq_left j.isLt, hj] using hu⟩
  have hsubset :
      {u | ∃ w ∈ Set.Icc s t, η ≤ dist (clockSum a u w) (clockSum a u s)} ⊆ ⋃ N, E N := by
    rintro u ⟨w, hw, hu⟩
    have hEq : ∃ v : D, clockSum a u v = clockSum a u w := by
      by_cases hwt : w = t
      · exact ⟨⟨t, htD⟩, by rw [hwt]⟩
      let F := insert t ((Finset.univ.image u).filter fun x => w < x)
      have hF : F.Nonempty := ⟨t, Finset.mem_insert_self _ _⟩
      let top := F.min' hF
      have htmin : top ≤ t := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      have hmin : w < top := by
        rcases Finset.mem_insert.mp (Finset.min'_mem F hF) with he | he
        · change w < F.min' hF
          rw [he]
          exact lt_of_le_of_ne hw.2 hwt
        · exact (Finset.mem_filter.mp he).2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (w : ℝ) < top from hmin)
      let v : unitInterval := ⟨q, w.2.1.trans hq1.le, hq2.le.trans top.2.2⟩
      refine ⟨⟨v, Or.inl ⟨⟨hw.1.trans hq1.le, hq2.le.trans htmin⟩, q, rfl⟩⟩, ?_⟩
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : u i ≤ w
      · rw [ite_eq_left hi, ite_eq_left (hi.trans (show w ≤ v from hq1.le))]
      · have hFi : u i ∈ F := Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), lt_of_not_ge hi⟩)
        have hvi : ¬u i ≤ v := not_le_of_gt (hq2.trans_le (Finset.min'_le F _ hFi))
        rw [ite_eq_right hi, ite_eq_right hvi]
    obtain ⟨v, hv⟩ := hEq
    obtain ⟨k, rfl⟩ := hd v
    exact Set.mem_iUnion.2 ⟨k, k, le_rfl, hv ▸ hu⟩
  refine (measureReal_mono hsubset).trans ?_
  have hmono : Monotone E := fun _ _ h _ ⟨k, hk, ht⟩ => ⟨k, hk.trans h, ht⟩
  have hb : 0 ≤ b := by dsimp [b]; positivity
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mp
  rw [hmono.directed_le.measure_iUnion]
  exact iSup_le fun N => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mpr (hbound N)

private theorem clockOscillation_cover {r : ℕ} (hr : 0 < r) {s t : unitInterval}
    (hst : dist (s : ℝ) (t : ℝ) ≤ 3 / r) :
    ∃ j : Fin (r + 1), s ∈ Set.Icc (gridPoint r j) (gridPoint r (j.val + 4)) ∧
      t ∈ Set.Icc (gridPoint r j) (gridPoint r (j.val + 4)) := by
  let w := min s t
  let j := gridIndexLast r w
  refine ⟨j, ?_⟩
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hj : (gridPoint r j : ℝ) = (j.val : ℝ) / r := coe_gridPoint (Nat.le_of_lt_succ j.isLt)
  have hlo : (gridPoint r j : ℝ) ≤ (w : ℝ) := by
    rw [hj, div_le_iff₀ hr']
    exact (Nat.floor_le (mul_nonneg hr'.le w.2.1)).trans_eq (mul_comm _ _)
  have hhi : (w : ℝ) < ((j.val : ℝ) + 1) / r := by
    apply (lt_div_iff₀ hr').mpr
    rw [mul_comm]
    exact Nat.lt_floor_add_one _
  have hs : (s : ℝ) ≤ (w : ℝ) + 3 / r := by
    rw [Real.dist_eq, abs_le] at hst
    rcases le_total s t with h | h
    · simp only [w, min_eq_left h]
      linarith only [show 0 ≤ (3 : ℝ) / r by positivity]
    · simp only [w, min_eq_right h]
      linarith only [hst.2]
  have ht : (t : ℝ) ≤ (w : ℝ) + 3 / r := by
    rw [Real.dist_eq, abs_le] at hst
    rcases le_total s t with h | h
    · simp only [w, min_eq_left h]
      linarith only [hst.1]
    · simp only [w, min_eq_right h]
      linarith only [show 0 ≤ (3 : ℝ) / r by positivity]
  have htgt : ((j.val : ℝ) + 1) / r + 3 / r = ((j.val + 4 : ℕ) : ℝ) / r := by
    push_cast
    ring
  exact ⟨⟨hlo.trans (show w ≤ s from min_le_left _ _),
      le_min s.2.2 (hs.trans ((add_le_add_left hhi.le (3 / (r : ℝ))).trans_eq htgt))⟩,
    ⟨hlo.trans (show w ≤ t from min_le_right _ _),
      le_min t.2.2 (ht.trans ((add_le_add_left hhi.le (3 / (r : ℝ))).trans_eq htgt))⟩⟩

private theorem gridPoint_window_le {r : ℕ} (hr : 0 < r) (j : Fin (r + 1)) :
    (gridPoint r j : ℝ) ≤ (gridPoint r (j.val + 4) : ℝ) ∧
      (gridPoint r (j.val + 4) : ℝ) - (gridPoint r j : ℝ) ≤ 4 / r := by
  have hlo : (gridPoint r j : ℝ) = (j.val : ℝ) / r := coe_gridPoint (Nat.le_of_lt_succ j.isLt)
  have hup : ((j.val + 4 : ℕ) : ℝ) / r = (j.val : ℝ) / r + 4 / r := by
    push_cast
    rw [add_div]
  change (gridPoint r j : ℝ) ≤ min 1 (((j.val + 4 : ℕ) : ℝ) / r) ∧
    min 1 (((j.val + 4 : ℕ) : ℝ) / r) - (gridPoint r j : ℝ) ≤ 4 / r
  rw [hup]
  refine ⟨le_min (gridPoint r j).2.2 ?_, ?_⟩
  · rw [hlo]
    exact le_add_of_nonneg_right (by positivity)
  · have h := min_le_right 1 ((j.val : ℝ) / r + 4 / r)
    rw [hlo]
    linarith only [h]

private theorem clockOscillation_tail {m r : ℕ} (hr : 8 ≤ r) (a : Fin m → ℝ)
    {η : ℝ} (hη : 0 < η) (hmax : ∀ i, ((r : ℝ) * η / 128) * |a i| ≤ 1)
    (hsum : |∑ i, a i| ≤ η / 4) (hsq : ∑ i, a i ^ 2 ≤ 2) :
    (clockMeasure m).real {u | ∃ s t : unitInterval, dist (s : ℝ) (t : ℝ) ≤ 3 / r ∧
      η ≤ dist (clockSum a u s) (clockSum a u t)} ≤
      2 * ((r : ℝ) + 1) * Real.exp (-(r : ℝ) * (η ^ 2 / 1024)) := by
  have hr0 : 0 < r := by omega
  have hr' : (8 : ℝ) ≤ r := by exact_mod_cast hr
  let B (j : Fin (r + 1)) := {u | ∃ w ∈ Set.Icc (gridPoint r j) (gridPoint r (j.val + 4)),
    η / 2 ≤ dist (clockSum a u w) (clockSum a u (gridPoint r j))}
  have hB (j) : (clockMeasure m).real (B j) ≤ 2 * Real.exp (-(r : ℝ) * (η ^ 2 / 1024)) := by
    let z := (r : ℝ) * η / 128
    obtain ⟨hst, hL⟩ := gridPoint_window_le hr0 j
    have hL' : (4 : ℝ) / r ≤ 1 / 2 := (div_le_iff₀ (Nat.cast_pos.mpr hr0)).mpr (by linarith)
    have h := clockBlock_tail a hst hL hL' (show 0 < z by dsimp [z]; positivity)
      (half_pos hη) hmax (by linarith only [hsum] : |∑ i, a i| ≤ (η / 2) / 2)
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le ?_) (by norm_num))
    have hh := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (4 / (r : ℝ)) * z ^ 2 by positivity)
    calc
      _ ≤ 2 * (4 / (r : ℝ)) * z ^ 2 * 2 - z * (η / 2) / 2 := sub_le_sub_right hh _
      _ = _ := by dsimp [z]; field_simp [Nat.cast_ne_zero.mpr hr0.ne']; ring
  refine (measureReal_mono (s₂ := ⋃ j, B j) ?_).trans
    ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun j _ => hB j)).trans_eq ?_))
  · rintro u ⟨s, t, hst, hdist⟩
    obtain ⟨j, hs, ht⟩ := clockOscillation_cover hr0 hst
    by_cases h : η / 2 ≤ dist (clockSum a u s) (clockSum a u (gridPoint r j))
    · exact Set.mem_iUnion.2 ⟨j, s, hs, h⟩
    · have h' := dist_triangle_right (clockSum a u s) (clockSum a u t) (clockSum a u (gridPoint r j))
      exact Set.mem_iUnion.2 ⟨j, t, ht, by linarith only [h', hdist, lt_of_not_ge h]⟩
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    ring

private theorem tendsto_clockOscillation {m : ℕ → ℕ} (a : (n : ℕ) → Fin (m n) → ℝ)
    (hsum : Tendsto (fun n => ∑ i, a n i) atTop (𝓝 0))
    (hsq : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun r : ℕ => limsup (fun n => (clockMeasure (m n)).real
      {u | ∃ s t : unitInterval, dist (s : ℝ) (t : ℝ) ≤ 3 / (r : ℝ) ∧
        η ≤ dist (clockSum (a n) u s) (clockSum (a n) u t)}) atTop) atTop (𝓝 0) := by
  let c := η ^ 2 / 1024
  have hc : 0 < c := by dsimp [c]; positivity
  have hx : Tendsto (fun r : ℕ => (r : ℝ) * c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  have hy := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
  have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx))
  have hfinal : Tendsto (fun r : ℕ => 2 * ((r : ℝ) + 1) * Real.exp (-(r : ℝ) * c)) atTop (𝓝 0) := by
    have hh := ((hy.div_const c).add he).const_mul 2
    rw [zero_div, add_zero, mul_zero] at hh
    refine hh.congr fun r => ?_
    simp only [Function.comp_apply, pow_one]
    rw [show -(r : ℝ) * c = -((r : ℝ) * c) by ring]
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun r => ?_) ?_ hfinal
  · refine le_limsup_of_le
      (isBoundedUnder_of_eventually_le (a := 1)
        (Eventually.of_forall fun n => real_clockMeasure_le_one _)) ?_
    intro b hb
    obtain ⟨n, hn⟩ := hb.exists
    exact measureReal_nonneg.trans hn
  · filter_upwards [eventually_ge_atTop 8] with r hr
    apply limsup_le_of_le
      (isBoundedUnder_of_eventually_ge (a := 0)
        (Eventually.of_forall fun _ => measureReal_nonneg)).isCoboundedUnder_le
    let z := (r : ℝ) * η / 128
    have hz : 0 < z := by dsimp [z]; positivity
    have hsn : Tendsto (fun n => |∑ i, a n i|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, norm_zero] using hsum.norm
    have hs := hsn.eventually_lt_const (show 0 < η / 4 by positivity)
    filter_upwards [hs, hsq.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
      hmax z⁻¹ (inv_pos.mpr hz)] with n hsum' hsq' hmax'
    apply clockOscillation_tail hr (a n) hη _ hsum'.le hsq'.le
    intro i
    exact (mul_le_mul_of_nonneg_left (hmax' i) hz.le).trans_eq (mul_inv_cancel₀ hz.ne')

/-- Uniformly permuted infinitesimal increments with total tending to zero and square sum
tending to one converge in law to the Brownian bridge. -/
theorem tendsto_permutedPathLaw {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (a : (n : ℕ) → Fin (m n) → ℝ) (hsum : Tendsto (fun n => ∑ i, a n i) atTop (𝓝 0))
    (hsq : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε) :
    ConvergesInLaw (fun n => permutedPathLaw (a n)) atTop
      (BGW.ContinuumTrees.BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
  exact tendsto_permutedPathLaw_of_clockOscillation hm a hsum hsq hmax
    (fun η hη => tendsto_clockOscillation a hsum hsq hmax hη)

end TriangulatingStableLaminations.Proofs
