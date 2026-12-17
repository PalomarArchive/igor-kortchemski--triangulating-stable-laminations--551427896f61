/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.ModifiedLaw
import BGW.Spine.RootModifiedSize
import BGW.StableTrees.ExcursionLifetime

/-!
# Proofs: Proposition 5.6 and Lemma 5.7
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open BGW BGW.LocallyFinite BGW.StableTrees
open scoped ENNReal Topology

namespace TriangulatingStableLaminations.Proofs

private theorem measure_image_eq_tsum {X Y : Type*} [Countable X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {e : X → Y} (he : Function.Injective e)
    (Q : Measure Y) (S : Set X) :
    Q (e '' S) = ∑' x : S, Q {e x.1} := by
  have hunion : e '' S = ⋃ x : S, {e x.1} := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  rw [hunion, measure_iUnion]
  · intro x y hxy
    exact Set.disjoint_singleton.mpr (fun h => hxy (Subtype.ext (he h)))
  · intro x
    exact measurableSet_singleton _

private theorem measure_image_of_atoms {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {e : X → Y} (he : Function.Injective e) {P : Measure X} {Q : Measure Y}
    (hatom : ∀ x, P {x} = Q {e x}) (S : Set X) :
    P S = Q (e '' S) := by
  have hP := measure_image_eq_tsum Function.injective_id P S
  rw [Set.image_id] at hP
  rw [hP, measure_image_eq_tsum he Q S]
  exact tsum_congr fun x => hatom x

private theorem condModifiedLaw_transfer (μ₀ μ : PMF ℕ) (n : ℕ) (S : Set PlaneTree)
    (A : Set LocallyFinite.Tree) (hA : PlaneTree.toLocallyFinite '' (sizeSet n ∩ S) = sizeEvent n ∩ A) :
    (condModifiedLaw μ₀ μ n) S = rootModifiedCondSize μ₀.toMeasure μ.toMeasure n A := by
  rw [condModifiedLaw, rootModifiedCondSize, cond_apply (MeasurableSet.of_discrete : MeasurableSet (sizeSet n)),
    cond_apply (measurableSet_sizeEvent n), modifiedLaw_size, modifiedLaw_image, hA]

private theorem rootMean_bridge (μ₀ : PMF ℕ) :
    (offspringMean μ₀.toMeasure).toReal = rootMean μ₀ := by
  simp only [rootMean, offspringMean_eq_tsum,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

private theorem offspringMean_ne_top_of_summable (μ₀ : PMF ℕ)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    offspringMean μ₀.toMeasure ≠ ⊤ := by
  rw [offspringMean, lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have he (k : ℕ) : ENNReal.ofReal ((k : ℝ) * (μ₀ k).toReal) = (k : ℝ≥0∞) * μ₀ k := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (μ₀.apply_ne_top k)]
  simp_rw [← he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hmean]
  exact ENNReal.ofReal_ne_top

private theorem offspringMean_ne_zero_of_zero_atom (μ₀ : PMF ℕ) (h0 : μ₀ 0 = 0) :
    offspringMean μ₀.toMeasure ≠ 0 := by
  intro hm
  rw [offspringMean, lintegral_countable', ENNReal.tsum_eq_zero] at hm
  have hall (k : ℕ) : μ₀ k = 0 := by
    rcases eq_or_ne k 0 with rfl | hk
    · exact h0
    · have h := hm k
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
      exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hk)
  simpa only [hall, tsum_zero, zero_ne_one] using μ₀.tsum_coe

private theorem density_zero_inv_abs_gamma {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    Scalar.stableDensity α 0 = |Real.Gamma (-1 / α)|⁻¹ := by
  have ha : 0 < α := zero_lt_one.trans hα.1
  have hx : 0 < 1 / α := one_div_pos.mpr ha
  have hx' : 1 / α < 1 := (div_lt_one ha).mpr hα.1
  have hG := Real.Gamma_add_one (ne_of_lt (neg_neg_of_pos hx))
  rw [neg_add_eq_sub] at hG
  have hpos := Real.Gamma_pos_of_pos (sub_pos.mpr hx')
  have hneg : Real.Gamma (-(1 / α)) < 0 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos h (neg_nonpos.mpr hx.le)
    linarith
  rw [stableDensity_zero_eq_inv_theta_gamma hα, neg_div, abs_of_neg hneg, one_div]
  congr 1
  rw [hG]
  field_simp

/-- Lemma 5.7 (i). -/
theorem lemma5_7_i {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B)
    (hap : Attraction.Aperiodic μ) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    Tendsto (fun n : ℕ => (modifiedLaw μ₀ μ).real (sizeSet n) * (n * B n)) atTop
      (𝓝 (|Real.Gamma (-1 / α)|⁻¹ * rootMean μ₀)) := by
  have ht := tendsto_rootModified_sizeNorm μ h hap
    (offspringMean_ne_zero_of_zero_atom μ₀ h0) (offspringMean_ne_top_of_summable μ₀ hmean)
  simpa only [← modifiedLaw_size, measureReal_def, rootMean_bridge, density_zero_inv_abs_gamma h.alpha_mem,
    mul_comm] using ht

/-- Lemma 5.7 (ii). -/
theorem lemma5_7_ii {μ₀ μ : PMF ℕ} {α : ℝ} (hatt : IsAttracted μ α)
    (hap : Attraction.Aperiodic μ) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) :
    TendstoUniformly (fun n k => (condModifiedLaw μ₀ μ n).real {t | t.rootDegree = k})
      (fun k : ℕ => k * (μ₀ k).toReal / rootMean μ₀) atTop := by
  obtain ⟨B, h⟩ := hatt
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := tendsto_rootModified_rootDegree_uniform μ h hap
    (offspringMean_ne_zero_of_zero_atom μ₀ h0) (offspringMean_ne_top_of_summable μ₀ hmean)
    (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn L
  have he : PlaneTree.toLocallyFinite '' (sizeSet n ∩ {t | t.rootDegree = L}) =
      sizeEvent n ∩ {T | degree T = L} := by
    rw [show {t : PlaneTree | t.rootDegree = L} = PlaneTree.toLocallyFinite ⁻¹'
        {T : LocallyFinite.Tree | degree T = L} by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, PlaneTree.degree_toLocallyFinite],
      Set.image_inter_preimage]
    exact congrArg (· ∩ _) (sizeEvent_eq_image n).symm
  have hbound := hN n hn L
  rw [← condModifiedLaw_transfer μ₀ μ n _ _ he, BGW.Spine.sizeBiased_apply, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), rootMean_bridge] at hbound
  rw [dist_comm, Real.dist_eq]
  exact hbound.trans_lt (half_lt_self hε)

private instance bgwLaw_isFiniteMeasure (μ : PMF ℕ) : IsFiniteMeasure (bgwLaw μ) := by
  constructor
  rw [bgwLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  have h := tsum_weight_le_one μ.toMeasure
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
  exact h.trans_lt ENNReal.one_lt_top

private theorem bgwLaw_singleton (μ : PMF ℕ) (t : PlaneTree) :
    bgwLaw μ {t} = bienaymeLaw μ.toMeasure {t.toLocallyFinite} := by
  classical
  rw [bgwLaw, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single t]
  · rw [bienaymeLaw_toLocallyFinite]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
      mul_one, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · intro u hu
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton t), hu]

private def forestEmbedding {j : ℕ} (F : Fin j → PlaneTree) : Fin j → LocallyFinite.Tree :=
  fun i => (F i).toLocallyFinite

private theorem forestEmbedding_injective (j : ℕ) :
    Function.Injective (forestEmbedding (j := j)) := by
  intro F G he
  funext i
  exact PlaneTree.toLocallyFinite_injective (congrFun he i)

private theorem forestLaw_image (μ : PMF ℕ) {j : ℕ} (S : Set (Fin j → PlaneTree)) :
    forestLaw μ j S = LocallyFinite.forestLaw μ.toMeasure j (forestEmbedding '' S) := by
  apply measure_image_of_atoms (forestEmbedding_injective j) _ S
  intro F
  simp only [forestLaw, LocallyFinite.forestLaw, Measure.pi_singleton, forestEmbedding,
    bgwLaw_singleton]

private theorem forestSizeEvent_image (j n : ℕ) :
    forestEmbedding '' forestSizeSet j n = forestSizeEvent j n := by
  ext F
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact ⟨G, hG, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    exact ⟨G, hG, rfl⟩

private theorem forestLaw_size (μ : PMF ℕ) (j n : ℕ) :
    forestLaw μ j (forestSizeSet j n) = forestWeight μ j n := by
  rw [forestLaw_image, forestSizeEvent_image, forestLaw_forestSizeEvent]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem foldr_max_ofFn {j : ℕ} (f : Fin j → ℕ) :
    (List.ofFn f).foldr max 0 = Finset.univ.sup f := by
  change (List.ofFn f).foldr (· ⊔ ·) ⊥ = Finset.univ.sup f
  rw [List.foldr_sup_eq_sup_toFinset]
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
    exact Finset.le_sup (Finset.mem_univ i)
  · apply Finset.sup_le
    intro i _
    exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))

private theorem condForest_complement (μ : PMF ℕ) (j n m : ℕ) :
    (forestLaw μ j)[|forestSizeSet j n]
        {F | n - Finset.univ.sup (fun i => (F i).size) = m} =
      (LocallyFinite.forestLaw μ.toMeasure j)[|forestSizeEvent j n]
        (forestLargestSubtreeComplementEvent j n m) := by
  have he : forestEmbedding '' (forestSizeSet j n ∩
      {F | n - Finset.univ.sup (fun i => (F i).size) = m}) =
      forestLargestSubtreeComplementEvent j n m := by
    ext F
    constructor
    · rintro ⟨G, ⟨hsize, hmax⟩, rfl⟩
      exact ⟨⟨G, hsize, rfl⟩, G, rfl, by simpa only [foldr_max_ofFn, Set.mem_ofPred_eq] using hmax⟩
    · rintro ⟨⟨G, hsize, rfl⟩, H, he, hmax⟩
      have hGH : G = H := forestEmbedding_injective j he
      subst H
      exact ⟨G, ⟨hsize, by simpa only [Set.mem_ofPred_eq, ← foldr_max_ofFn] using hmax⟩, rfl⟩
  rw [cond_apply (MeasurableSet.of_discrete : MeasurableSet (forestSizeSet j n)),
    cond_apply (measurableSet_forestSizeEvent j n), forestLaw_image μ (forestSizeSet j n),
    forestSizeEvent_image, forestLaw_image, he,
    Set.inter_eq_right.mpr (fun _ h => h.1)]

/-- Lemma 5.7 (iii). -/
theorem lemma5_7_iii {μ : PMF ℕ} {α : ℝ} (hatt : IsAttracted μ α)
    (hap : Attraction.Aperiodic μ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Tendsto (fun n => ((forestLaw μ k)[|forestSizeSet k n]).real
        {F | n - Finset.univ.sup (fun i => (F i).size) = m}) atTop
      (𝓝 ((forestLaw μ (k - 1)).real (forestSizeSet (k - 1) m))) := by
  obtain ⟨B, h⟩ := hatt
  have ht := tendsto_condForest_largestSubtreeComplement μ h hap hk m
  have hr := (ENNReal.continuousAt_toReal (Scalar.forestWeight_ne_top μ (k - 1) m)).tendsto.comp ht
  simpa only [Function.comp_def, measureReal_def, condForest_complement, forestLaw_size] using hr

/-- Proposition 5.6. -/
theorem proposition5_6 {μ₀ μ : PMF ℕ} {α : ℝ} (hatt : IsAttracted μ α)
    (hap : Attraction.Aperiodic μ) (h0 : μ₀ 0 = 0)
    (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) (k L : ℕ) (hL : 1 ≤ L) :
    Tendsto (fun n => (condModifiedLaw μ₀ μ n).real
        {t | n - 1 - maxRootSubtree t = k ∧ t.rootDegree = L}) atTop
      (𝓝 ((forestLaw μ (L - 1)).real (forestSizeSet (L - 1) k) *
        (L * (μ₀ L).toReal / rootMean μ₀))) := by
  obtain ⟨B, h⟩ := hatt
  have hm0 := offspringMean_ne_zero_of_zero_atom μ₀ h0
  have hmfin := offspringMean_ne_top_of_summable μ₀ hmean
  have ht := tendsto_rootModified_largestSubtreeComplement μ h hap hm0 hmfin hL k
  have htop : (L : ℝ≥0∞) * μ₀.toMeasure {L} / offspringMean μ₀.toMeasure *
      forestWeight μ (L - 1) k ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) (measure_ne_top _ _)) hm0)
      (Scalar.forestWeight_ne_top μ (L - 1) k)
  have hr := (ENNReal.continuousAt_toReal htop).tendsto.comp ht
  have he (n : ℕ) : PlaneTree.toLocallyFinite '' (sizeSet n ∩
      {t | n - 1 - maxRootSubtree t = k ∧ t.rootDegree = L}) =
      sizeEvent n ∩ rootDegreeLargestSubtreeComplementEvent n L k := by
    ext T
    constructor
    · rintro ⟨t, ⟨hs, hc, hd⟩, rfl⟩
      have hsize := (toLocallyFinite_mem_sizeEvent_iff t n).mpr hs
      exact ⟨hsize, hsize, t, rfl, hd, hc⟩
    · rintro ⟨hs, _, t, rfl, hd, hc⟩
      exact ⟨t, ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mp hs, hc, hd⟩, rfl⟩
  simpa only [Function.comp_def, measureReal_def, fun n => condModifiedLaw_transfer μ₀ μ n _ _ (he n),
    forestLaw_size, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), rootMean_bridge, mul_comm] using hr

end TriangulatingStableLaminations.Proofs
