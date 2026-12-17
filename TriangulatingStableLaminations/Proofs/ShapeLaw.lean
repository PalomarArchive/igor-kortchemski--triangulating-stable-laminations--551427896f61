/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.ModifiedLaw
import TriangulatingStableLaminations.Proofs.Enumeration
import BGW.Laminations.RootModifiedResidualWalk
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.OfScalars

/-!
# Proofs: Theorem 5.1 and Remarks 5.3 and 5.8
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.LocallyFinite BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

private theorem treeWeight_eq_noncrossingTreeWeight (w : ℕ → ℝ≥0) {n : ℕ} (hn : 2 ≤ n)
    (θ : NoncrossingTree n) :
    treeWeight w θ = (noncrossingTreeWeight w (by omega) θ : ℝ≥0∞) := by
  classical
  rw [noncrossingTreeWeight_eq_prod_degree w hn]
  unfold treeWeight
  push_cast
  apply Finset.prod_congr rfl
  intro v _
  rw [vertexDegree_eq_chordGraph_degree]

private theorem modifiedLaw_atom (μ₀ μ : PMF ℕ) (t : PlaneTree) :
    modifiedLaw μ₀ μ {t} =
      μ₀ t.rootDegree * (t.children.map (PlaneTree.weight (fun k => μ k))).prod := by
  classical
  rw [modifiedLaw, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single t]
  · simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    cases t with
    | node ts =>
      simp only [PlaneTree.degrees_node, List.map_cons, List.tail_cons, PlaneTree.children_node,
        List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def]
      rfl
  · intro u hu
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton t), hu]

private theorem bgwLaw_atom (μ : PMF ℕ) (t : PlaneTree) :
    bgwLaw μ {t} = PlaneTree.weight (fun k => μ k) t := by
  classical
  rw [bgwLaw, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single t]
  · simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  · intro u hu
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton t), hu]

private theorem bgwWeight_eq_root_mul (μ : PMF ℕ) (t : PlaneTree) :
    PlaneTree.weight (fun k => μ k) t =
      μ t.rootDegree * (t.children.map (PlaneTree.weight (fun k => μ k))).prod := by
  cases t with
  | node ts => simp [PlaneTree.weight_node]


private theorem modifiedLaw_isFinite (μ₀ μ : PMF ℕ) : IsFiniteMeasure (modifiedLaw μ₀ μ) := by
  let _ := rootModifiedLaw_probability μ₀.toMeasure μ.toMeasure
  constructor
  rw [modifiedLaw_image]
  exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top _ _)

private theorem modifiedLaw_self (μ : PMF ℕ) : modifiedLaw μ μ = bgwLaw μ := by
  unfold modifiedLaw bgwLaw
  congr 1
  funext t
  cases t with
  | node ts =>
    have htail : (List.map (fun k => μ k) (PlaneTree.node ts).degrees.tail).prod =
        (ts.map (PlaneTree.weight (fun k => μ k))).prod := by
      simp only [PlaneTree.degrees_node, List.tail_cons,
        List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def]
      rfl
    simp only [htail, PlaneTree.weight_node,
      PlaneTree.rootDegree_node]

private theorem bgwLaw_isFinite (μ : PMF ℕ) : IsFiniteMeasure (bgwLaw μ) :=
  modifiedLaw_self μ ▸ modifiedLaw_isFinite μ μ

private theorem partitionSum_eq_coe (w : ℕ → ℝ≥0) {n : ℕ} (hn : 2 ≤ n) :
    partitionSum w n = (partitionFunction w n (by omega) : ℝ≥0∞) := by
  classical
  unfold partitionSum partitionFunction
  rw [ENNReal.ofNNReal_finsetSum]
  exact Finset.sum_congr rfl fun θ _ => treeWeight_eq_noncrossingTreeWeight w hn θ

private theorem partitionFunction_pos_of_partitionSum_ne_zero (w : ℕ → ℝ≥0) {n : ℕ}
    (hn : 2 ≤ n) (hZ : partitionSum w n ≠ 0) :
    0 < partitionFunction w n (by omega) := by
  have hpos : 0 < partitionSum w n := pos_iff_ne_zero.mpr hZ
  rw [partitionSum_eq_coe w hn] at hpos
  exact_mod_cast hpos

private theorem simplyGeneratedLaw_eq (w : ℕ → ℝ≥0) {n : ℕ} (hn : 2 ≤ n)
    (hZ : partitionSum w n ≠ 0) :
    simplyGeneratedLaw w n =
      (simplyGeneratedNoncrossingTreePMF w n (by omega)
        (partitionFunction_pos_of_partitionSum_ne_zero w hn hZ)).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro θ
  have hsum : (∑ θ' : NoncrossingTree n, treeWeight w θ' • Measure.dirac θ') {θ} =
      treeWeight w θ := by
    simp [Measure.dirac_apply' _ (measurableSet_singleton θ), Pi.single_apply]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton θ)]
  unfold simplyGeneratedNoncrossingTreePMF BGW.Probability.weightedFinitePMFNNReal
  rw [BGW.Probability.weightedFinitePMF_apply]
  unfold simplyGeneratedLaw
  rw [Measure.smul_apply, hsum, partitionSum_eq_coe w hn,
    treeWeight_eq_noncrossingTreeWeight w hn]
  unfold partitionFunction
  rw [ENNReal.ofNNReal_finsetSum, ENNReal.div_eq_inv_mul, smul_eq_mul, mul_comm]

private theorem map_treeShape_eq_condModifiedLaw {n : ℕ} (hn : 0 < n)
    (P : PMF (NoncrossingTree n)) (μ₀ μ : PMF ℕ)
    (hshape : (P.map fun θ => (shape hn θ).toLocallyFinite).toMeasure =
      rootModifiedCondSize μ₀.toMeasure μ.toMeasure n) :
    P.toMeasure.map treeShape = condModifiedLaw μ₀ μ n := by
  have hpos : rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n) ≠ 0 := by
    intro hz
    rw [rootModifiedCondSize_eq_zero _ _ hz] at hshape
    have hmass := congrArg (fun M : Measure LocallyFinite.Tree => M Set.univ) hshape
    simp at hmass
  calc
    P.toMeasure.map treeShape =
        (P.toMeasure.map fun θ => (shape hn θ).toLocallyFinite).map
          BGW.Looptrees.finiteTreeOrLeaf := by
      rw [Measure.map_map BGW.Looptrees.measurable_finiteTreeOrLeaf measurable_from_top]
      congr 1
      funext θ
      exact (BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite (shape hn θ)).symm
    _ = ((P.map fun θ => (shape hn θ).toLocallyFinite).toMeasure).map
          BGW.Looptrees.finiteTreeOrLeaf := by
      rw [PMF.toMeasure_map _ _ measurable_from_top]
    _ = (rootModifiedCondSize μ₀.toMeasure μ.toMeasure n).map
          BGW.Looptrees.finiteTreeOrLeaf := by rw [hshape]
    _ = (rootModifiedPlaneTreeLaw μ₀.toMeasure μ n : Measure PlaneTree) :=
      (coe_rootModifiedPlaneTreeLaw μ n hpos).symm
    _ = condModifiedLaw μ₀ μ n := (condModifiedLaw_eq μ₀ μ n hpos).symm


private theorem normalized_full_data {m : ℕ → ℝ≥0∞} (hm : ∀ k, m k ≠ ∞)
    (hsum : ∑' k, m k = 1) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hμ : ∀ k, (m k).toReal = f k / ∑' l, f l) :
    Summable f ∧ (∑' l, ENNReal.ofReal (f l)) ≠ 0 ∧
      (∑' l, ENNReal.ofReal (f l)) ≠ ∞ ∧
      ∀ k, m k = (∑' l, ENNReal.ofReal (f l))⁻¹ * ENNReal.ofReal (f k) := by
  have hreal : (1 : ℝ) = ∑' k, (m k).toReal := by
    rw [← ENNReal.tsum_toReal_eq hm, hsum, ENNReal.toReal_one]
  have hS : ∑' l, f l ≠ 0 := by
    intro hS
    have hz : (fun k => (m k).toReal) = fun _ => 0 := by
      funext k
      rw [hμ k, hS, div_zero]
    rw [hz, tsum_zero] at hreal
    norm_num at hreal
  have hms : Summable (fun k => (m k).toReal) :=
    ENNReal.summable_toReal (by rw [hsum]; exact ENNReal.one_ne_top)
  have heq (k : ℕ) : f k = (∑' l, f l) * (m k).toReal := by
    have h := (eq_div_iff hS).mp (hμ k)
    rw [← h]
    ring
  have hs : Summable f := by
    rw [show f = fun k => (∑' l, f l) * (m k).toReal from funext heq]
    exact hms.mul_left _
  have hnorm : ∑' l, ENNReal.ofReal (f l) = ENNReal.ofReal (∑' l, f l) :=
    (ENNReal.ofReal_tsum_of_nonneg hf hs).symm
  have hSpos : 0 < ∑' l, f l := lt_of_le_of_ne (tsum_nonneg hf) (Ne.symm hS)
  refine ⟨hs, ?_, hs.tsum_ofReal_ne_top, fun k => ?_⟩
  · rw [hnorm]
    exact (ENNReal.ofReal_pos.mpr hSpos).ne'
  · calc
      m k = ENNReal.ofReal ((m k).toReal) := (ENNReal.ofReal_toReal (hm k)).symm
      _ = ENNReal.ofReal (f k / ∑' l, f l) := congrArg ENNReal.ofReal (hμ k)
      _ = ENNReal.ofReal (f k) / ENNReal.ofReal (∑' l, f l) :=
        ENNReal.ofReal_div_of_pos hSpos
      _ = (∑' l, ENNReal.ofReal (f l))⁻¹ * ENNReal.ofReal (f k) := by
        rw [hnorm, div_eq_mul_inv, mul_comm]

private theorem node_tilt_data (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b) (μ : PMF ℕ)
    (hμ : IsNodeOffspring w b μ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * w (k + 1) * b ^ k) ∧
      (∑' k : ℕ, (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * ENNReal.ofReal b ^ k) ≠ 0 ∧
      (∑' k : ℕ, (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * ENNReal.ofReal b ^ k) ≠ ∞ ∧
      ∀ k, μ.toMeasure {k} =
        (∑' k : ℕ, (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * ENNReal.ofReal b ^ k)⁻¹ *
          (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * ENNReal.ofReal b ^ k := by
  let f : ℕ → ℝ := fun k => ((k : ℝ) + 1) * w (k + 1) * b ^ k
  obtain ⟨hs, h0, htop, hatom⟩ := normalized_full_data
    (m := fun k => μ k) (fun k => μ.apply_ne_top k) μ.tsum_coe (fun k => by positivity) hμ
  have heq (k : ℕ) : ENNReal.ofReal (f k) =
      (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * ENNReal.ofReal b ^ k := by
    dsimp only [f]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_pow hb.le]
    simp
  have hnorm : (∑' k, ENNReal.ofReal (f k)) =
      ∑' k : ℕ, (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * ENNReal.ofReal b ^ k :=
    tsum_congr heq
  refine ⟨hs, ?_, ?_, fun k => ?_⟩
  · rwa [← hnorm]
  · rwa [← hnorm]
  · calc
      μ.toMeasure {k} = μ k := PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)
      _ = (∑' l, ENNReal.ofReal (f l))⁻¹ * ENNReal.ofReal (f k) := hatom k
      _ = _ := by rw [heq k, hnorm]; ac_rfl

private theorem root_tilt_data (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b) (μ₀ : PMF ℕ)
    (hμ₀ : IsRootOffspring w b μ₀) :
    Summable (fun l : ℕ => (w (l + 1) : ℝ) * b ^ (l + 1)) ∧
      (∑' k : ℕ, if k = 0 then 0 else (w k : ℝ≥0∞) * ENNReal.ofReal b ^ k) ≠ 0 ∧
      (∑' k : ℕ, if k = 0 then 0 else (w k : ℝ≥0∞) * ENNReal.ofReal b ^ k) ≠ ∞ ∧
      ∀ k, k ≠ 0 → μ₀.toMeasure {k} =
        (∑' k : ℕ, if k = 0 then 0 else (w k : ℝ≥0∞) * ENNReal.ofReal b ^ k)⁻¹ *
          (w k : ℝ≥0∞) * ENNReal.ofReal b ^ k := by
  let f : ℕ → ℝ := fun l => (w (l + 1) : ℝ) * b ^ (l + 1)
  have hsum : ∑' l : ℕ, μ₀ (l + 1) = 1 := by
    have h := μ₀.tsum_coe
    rw [tsum_eq_zero_add' ENNReal.summable, hμ₀.1, zero_add] at h
    exact h
  obtain ⟨hs, h0, htop, hatom⟩ := normalized_full_data
    (m := fun l => μ₀ (l + 1)) (fun l => μ₀.apply_ne_top (l + 1)) hsum
    (fun l => by positivity) (fun l => hμ₀.2 (l + 1) (by omega))
  have hnorm : (∑' k : ℕ, if k = 0 then 0 else (w k : ℝ≥0∞) * ENNReal.ofReal b ^ k) =
      ∑' l, ENNReal.ofReal (f l) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [ite_true, zero_add]
    apply tsum_congr
    intro l
    simp only [Nat.succ_ne_zero, ite_false, f]
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_pow hb.le]
    simp
  refine ⟨hs, by rwa [hnorm], by rwa [hnorm], fun k hk => ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  calc
    μ₀.toMeasure {l.succ} = μ₀ (l + 1) :=
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
    _ = (∑' j, ENNReal.ofReal (f j))⁻¹ * ENNReal.ofReal (f l) := hatom l
    _ = _ := by
      rw [← hnorm]
      dsimp only [f]
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_pow hb.le]
      simp
      ac_rfl



private theorem uniformOn_univ_eq_uniformNoncrossingTreePMF (n : ℕ) (hn : 0 < n) :
    (uniformOn (Set.univ : Set (NoncrossingTree n))) =
      (uniformNoncrossingTreePMF n hn).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro θ
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton θ)]
  unfold uniformNoncrossingTreePMF simplyGeneratedNoncrossingTreePMF
    BGW.Probability.weightedFinitePMFNNReal
  rw [BGW.Probability.weightedFinitePMF_apply]
  rw [uniformOn_univ, Measure.count_singleton]
  simp [noncrossingTreeWeight, planeShapeWeight]

private theorem uniform_criticalEquation : CriticalEquation (fun _ => 1) (1 / 3) := by
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have hg : HasSum (fun k : ℕ => (1 / 3 : ℝ) ^ k) (1 - 1 / 3)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  unfold CriticalEquation
  convert h2.sub hg using 1
  · funext k
    simp only [NNReal.coe_one, mul_one]
    ring
  · norm_num

private theorem uniform_node_real (k : ℕ) :
    (uniformTreeOrdinaryOffspring k).toReal =
      4 * ((k : ℝ) + 1) * (3 : ℝ)⁻¹ ^ (k + 2) := by
  rw [uniformTreeOrdinaryOffspring_apply, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_one]
  simp only [div_eq_mul_inv, inv_pow]

private theorem uniform_root_real (k : ℕ) (hk : 1 ≤ k) :
    (uniformTreeRootOffspring k).toReal = 2 * (3 : ℝ)⁻¹ ^ k := by
  rw [uniformTreeRootOffspring_apply, ite_eq_right (by omega), ENNReal.toReal_div,
    ENNReal.toReal_pow]
  simp only [ENNReal.toReal_ofNat, div_eq_mul_inv, inv_pow]

/-- Remark 5.3: the offspring laws and shape law in the uniform case. -/
theorem remark5_3 :
    CriticalEquation (fun _ => 1) (1 / 3) ∧
      ∃ μ₀ μ : PMF ℕ, (∀ k, (μ k).toReal = 4 * ((k : ℝ) + 1) * (3 : ℝ)⁻¹ ^ (k + 2)) ∧ μ₀ 0 = 0 ∧
        (∀ k, 1 ≤ k → (μ₀ k).toReal = 2 * (3 : ℝ)⁻¹ ^ k) ∧
        ∀ n, 2 ≤ n →
          (uniformOn (univ : Set (NoncrossingTree n))).map treeShape = condModifiedLaw μ₀ μ n := by
  refine ⟨uniform_criticalEquation, uniformTreeRootOffspring, uniformTreeOrdinaryOffspring,
    uniform_node_real, uniformTreeRootOffspring_zero, uniform_root_real, fun n hn => ?_⟩
  rw [uniformOn_univ_eq_uniformNoncrossingTreePMF n (by omega)]
  exact map_treeShape_eq_condModifiedLaw (by omega : 0 < n)
    (uniformNoncrossingTreePMF n (by omega)) uniformTreeRootOffspring
    uniformTreeOrdinaryOffspring (map_uniformNoncrossingTreePMF_shape hn)

/-- Theorem 5.1: simply generated noncrossing trees have root-modified conditioned BGW shapes. -/
theorem theorem5_1 (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b) {μ₀ μ : PMF ℕ}
    (hμ₀ : IsRootOffspring w b μ₀) (hμ : IsNodeOffspring w b μ) {n : ℕ} (hn : 2 ≤ n)
    (hZ : partitionSum w n ≠ 0) :
    (simplyGeneratedLaw w n).map treeShape = condModifiedLaw μ₀ μ n := by
  classical
  obtain ⟨hs, hord0, hordtop, hord⟩ := node_tilt_data w hb μ hμ
  obtain ⟨hsr, hroot0, hroottop, hroot⟩ := root_tilt_data w hb μ₀ hμ₀
  have hshape := map_shape_eq_rootModifiedCondSize_reciprocalTilt
    μ₀.toMeasure μ.toMeasure w (ENNReal.ofReal b) (ENNReal.ofReal_pos.mpr hb).ne'
    ENNReal.ofReal_ne_top hroot0 hroottop hord0 hordtop
    hroot hord hn
    (partitionFunction_pos_of_partitionSum_ne_zero w hn hZ)
  have htransport := map_treeShape_eq_condModifiedLaw (by omega : 0 < n)
    (simplyGeneratedNoncrossingTreePMF w n (by omega)
      (partitionFunction_pos_of_partitionSum_ne_zero w hn hZ)) μ₀ μ hshape
  rw [simplyGeneratedLaw_eq w hn hZ]
  exact htransport

private theorem summable_weight_pow (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b)
    (hbρ : ENNReal.ofReal b < weightRadius w) :
    Summable (fun k : ℕ => (w k : ℝ) * b ^ k) := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun k => (w k : ℝ))
  have hradius : p.radius = weightRadius w := by
    calc
      p.radius = (p.radius⁻¹)⁻¹ := (inv_inv _).symm
      _ = (limsup (fun n => ((‖p n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop)⁻¹ :=
        congrArg Inv.inv p.radius_inv_eq_limsup
      _ = weightRadius w := by
        unfold weightRadius
        congr 1
        apply congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop)
        funext k
        have hnorm : ‖p k‖₊ = w k := by
          apply NNReal.eq
          simp [p, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        rw [hnorm, ENNReal.coe_rpow_of_nonneg _ (by positivity : 0 ≤ (1 / (k : ℝ)))]
  have hbr : ((Real.toNNReal b : ℝ≥0) : ℝ≥0∞) < p.radius := by
    rw [hradius]
    exact hbρ
  have hs := p.summable_norm_mul_pow hbr
  simpa [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg,
    Real.coe_toNNReal b hb.le] using hs

private theorem summable_node_weight_pow (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b)
    (hbρ : ENNReal.ofReal b < weightRadius w) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * w (k + 1) * b ^ k) := by
  obtain ⟨r, hbr, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbρ
  have hbr_real : b < (r : ℝ) := by
    change ((Real.toNNReal b : ℝ≥0) : ℝ≥0∞) < (r : ℝ≥0∞) at hbr
    rw [Real.toNNReal_of_nonneg hb.le] at hbr
    exact_mod_cast hbr
  have hr : 0 < (r : ℝ) := hb.trans hbr_real
  have hbase : Summable (fun k : ℕ => (w k : ℝ) * (r : ℝ) ^ k) :=
    summable_weight_pow w hr (by simpa only [ENNReal.ofReal_coe_nnreal] using hrρ)
  let base : ℕ → ℝ := fun k => (w (k + 1) : ℝ) * (r : ℝ) ^ (k + 1)
  have hbase_sum : Summable base := by
    exact (summable_nat_add_iff 1).mpr hbase
  have hq : ‖b / (r : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hb.le hr.le)]
    exact (div_lt_one hr).mpr hbr_real
  have hg1 := (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable
  have hg0 : Summable (fun k : ℕ => (b / (r : ℝ)) ^ k) :=
    summable_geometric_of_lt_one (div_nonneg hb.le hr.le) ((div_lt_one hr).mpr hbr_real)
  have hg : Summable (fun k : ℕ => ((k : ℝ) + 1) / (r : ℝ) * (b / (r : ℝ)) ^ k) := by
    convert (hg1.add hg0).mul_left (r : ℝ)⁻¹ using 1
    funext k
    ring
  let g : ℕ → ℝ := fun k => ((k : ℝ) + 1) / (r : ℝ) * (b / (r : ℝ)) ^ k
  have hgg : Summable g := hg
  have hg_nonneg (k : ℕ) : 0 ≤ g k := by
    dsimp only [g]
    positivity
  have hid' (k : ℕ) : ((k : ℝ) + 1) * w (k + 1) * b ^ k = base k * g k := by
    dsimp only [base, g]
    rw [div_pow]
    field_simp [hr.ne']
    ring
  apply Summable.of_nonneg_of_le (fun k => by positivity)
    (f := fun k => base k * ∑' l, g l)
  · intro k
    rw [hid' k]
    exact mul_le_mul_of_nonneg_left (hgg.le_tsum k (fun j _ => hg_nonneg j))
      (by dsimp only [base]; positivity)
  · exact hbase_sum.mul_right _

private theorem exists_normalized_pmf {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f)
    {j : ℕ} (hj : 0 < f j) : ∃ μ : PMF ℕ, ∀ k, (μ k).toReal = f k / ∑' l, f l := by
  have hS : 0 < ∑' l, f l := hs.tsum_pos hf j hj
  have hnorm : ∑' k, ENNReal.ofReal (f k) = ENNReal.ofReal (∑' k, f k) :=
    (ENNReal.ofReal_tsum_of_nonneg hf hs).symm
  have h0 : (∑' k, ENNReal.ofReal (f k)) ≠ 0 := by
    rw [hnorm]
    exact (ENNReal.ofReal_pos.mpr hS).ne'
  let μ := PMF.normalize (fun k => ENNReal.ofReal (f k)) h0 hs.tsum_ofReal_ne_top
  refine ⟨μ, fun k => ?_⟩
  simp only [μ, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, hnorm,
    ENNReal.toReal_ofReal (hf k), ENNReal.toReal_ofReal hS.le, div_eq_mul_inv]

/-- Theorem 5.1: the root and ordinary offspring laws exist below the weight radius. -/
theorem theorem5_1_exists (w : ℕ → ℝ≥0) (hw : ∃ k, 1 ≤ k ∧ w k ≠ 0) {b : ℝ} (hb : 0 < b)
    (hbρ : ENNReal.ofReal b < weightRadius w) :
    ∃ μ₀ μ : PMF ℕ, IsRootOffspring w b μ₀ ∧ IsNodeOffspring w b μ := by
  obtain ⟨k, hk, hwk⟩ := hw
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hj : 0 < ((j : ℝ) + 1) * w (j + 1) * b ^ j := by
    have hwpos : 0 < (w (j + 1) : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hwk)
    positivity
  obtain ⟨μ, hμ⟩ := exists_normalized_pmf
    (f := fun l : ℕ => ((l : ℝ) + 1) * w (l + 1) * b ^ l)
    (fun l => by positivity) (summable_node_weight_pow w hb hbρ) hj
  have hjroot : 0 < (if j + 1 = 0 then 0 else (w (j + 1) : ℝ) * b ^ (j + 1)) := by
    simp only [Nat.succ_ne_zero, ite_false]
    have hwpos : 0 < (w (j + 1) : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hwk)
    positivity
  have hsbase : Summable (fun l : ℕ => (w l : ℝ) * b ^ l) := summable_weight_pow w hb hbρ
  have hstail : Summable (fun l : ℕ => (w (l + 1) : ℝ) * b ^ (l + 1)) :=
    (summable_nat_add_iff 1).mpr hsbase
  have hsfull : Summable (fun l : ℕ => if l = 0 then 0 else (w l : ℝ) * b ^ l) := by
    apply (summable_nat_add_iff 1).mp
    convert hstail using 1
    funext l
    simp
  obtain ⟨μ₀, hμ₀⟩ := exists_normalized_pmf
    (f := fun l : ℕ => if l = 0 then 0 else (w l : ℝ) * b ^ l)
    (fun l => by split_ifs <;> positivity) hsfull hjroot
  refine ⟨μ₀, μ, ⟨?_, ?_⟩, hμ⟩
  · have hz := hμ₀ 0
    simp only [ite_true, zero_div] at hz
    rcases (ENNReal.toReal_eq_zero_iff _).mp hz with hz | hz
    · exact hz
    · exact (μ₀.apply_ne_top 0 hz).elim
  · intro l hl
    have hden : (∑' m : ℕ, if m = 0 then 0 else (w m : ℝ) * b ^ m) =
        ∑' m : ℕ, (w (m + 1) : ℝ) * b ^ (m + 1) := by
      rw [hsfull.tsum_eq_zero_add]
      simp
    rw [hμ₀ l, hden, ite_eq_right (by omega)]


/-- Remark 5.8: conditioning further on the root degree removes the modified root law. -/
theorem remark5_8 (μ₀ μ : PMF ℕ) (n k : ℕ) (h0 : μ₀ k ≠ 0) (h1 : μ k ≠ 0) :
    (condModifiedLaw μ₀ μ n)[|{t | t.rootDegree = k}] =
      (condBgwLaw μ n)[|{t | t.rootDegree = k}] := by
  classical
  let _ := modifiedLaw_isFinite μ₀ μ
  let _ := bgwLaw_isFinite μ
  let c : ℝ≥0∞ := μ₀ k / μ k
  let R : Set PlaneTree := {t | t.rootDegree = k}
  have hc0 : c ≠ 0 := ENNReal.div_ne_zero.mpr ⟨h0, μ.apply_ne_top k⟩
  have hctop : c ≠ ∞ := by
    simp [c, ENNReal.div_eq_top, h0, h1, μ₀.apply_ne_top k]
  have hR : (modifiedLaw μ₀ μ).restrict R = c • (bgwLaw μ).restrict R := by
    apply Measure.ext_of_singleton
    intro t
    simp only [Measure.restrict_apply (measurableSet_singleton t), Measure.smul_apply,
      smul_eq_mul]
    by_cases ht : t.rootDegree = k
    · have hset : ({t} : Set PlaneTree) ∩ R = {t} :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr ht)
      rw [hset, modifiedLaw_atom, bgwLaw_atom, bgwWeight_eq_root_mul, ht]
      change _ = c * _
      dsimp only [c]
      rw [← mul_assoc, ENNReal.div_mul_cancel h1 (μ.apply_ne_top k)]
    · have hset : ({t} : Set PlaneTree) ∩ R = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        rcases hu with ⟨rfl, hu⟩
        exact ht hu
      simp [hset]
  have hE : (modifiedLaw μ₀ μ).restrict (sizeSet n ∩ R) =
      c • (bgwLaw μ).restrict (sizeSet n ∩ R) := by
    have h := congrArg (fun ν : Measure PlaneTree => ν.restrict (sizeSet n)) hR
    simpa only [Measure.restrict_restrict MeasurableSet.of_discrete,
      Measure.restrict_smul] using h
  have hmass : modifiedLaw μ₀ μ (sizeSet n ∩ R) = c * bgwLaw μ (sizeSet n ∩ R) := by
    have h := congrArg (fun ν : Measure PlaneTree => ν Set.univ) hE
    simpa using h
  change ((modifiedLaw μ₀ μ)[|sizeSet n])[|R] = ((bgwLaw μ)[|sizeSet n])[|R]
  rw [ProbabilityTheory.cond_cond_eq_cond_inter MeasurableSet.of_discrete
      MeasurableSet.of_discrete,
    ProbabilityTheory.cond_cond_eq_cond_inter MeasurableSet.of_discrete
      MeasurableSet.of_discrete]
  unfold ProbabilityTheory.cond
  rw [hE, hmass, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
  simp only [smul_smul]
  rw [show c⁻¹ * (bgwLaw μ (sizeSet n ∩ R))⁻¹ * c =
      (bgwLaw μ (sizeSet n ∩ R))⁻¹ * (c⁻¹ * c) by ac_rfl,
    ENNReal.inv_mul_cancel hc0 hctop, mul_one]


end TriangulatingStableLaminations.Proofs
