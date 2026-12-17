/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.Enumeration
public import TriangulatingStableLaminations.Proofs.Dimension
import TriangulatingStableLaminations.Proofs.Attraction
import TriangulatingStableLaminations.Proofs.ContinuousInvariance
import TriangulatingStableLaminations.Proofs.ShapeLaw
import TriangulatingStableLaminations.Proofs.ModifiedTree
import TriangulatingStableLaminations.Proofs.LongestChord
import BGW.LocallyFinite.CriticalSupport
import TriangulatingStableLaminations.Proofs.MainTheoremAuxStable
import BGW.Laminations.NoncrossingTreeCodingAuxConvergence
import BGW.Laminations.ConditionedDissectionBrownianAux
import BGW.MetricMeasure.WeakPerturbation
import Mathlib.Data.List.GetD
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import BGW.Probability.SkorokhodLift
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Proofs: Theorem 1.1, the dimensions of its limits and Corollary 1.3
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

noncomputable section

private theorem treeWeight_eq_shapeWeight (w : ℕ → ℝ≥0) {n : ℕ} (hn : 2 ≤ n)
    (θ : NoncrossingTree n) :
    treeWeight w θ = (planeShapeWeight w (treeShape θ) : ℝ≥0∞) := by
  classical
  change _ = (noncrossingTreeWeight w (size_pos θ) θ : ℝ≥0∞)
  rw [noncrossingTreeWeight_eq_prod_degree w hn]
  unfold treeWeight
  push_cast
  exact Finset.prod_congr rfl fun v _ => by rw [vertexDegree_eq_chordGraph_degree]

/-- The partition function is finite. -/
theorem partitionSum_ne_top (w : ℕ → ℝ≥0) (n : ℕ) : partitionSum w n ≠ ∞ := by
  classical
  exact ENNReal.sum_ne_top.mpr fun θ _ =>
    ENNReal.prod_ne_top fun _ _ => ENNReal.coe_ne_top

open scoped Classical in
/-- The simply generated law of a set is its normalised total weight. -/
theorem simplyGeneratedLaw_apply (w : ℕ → ℝ≥0) {n : ℕ} (S : Set (NoncrossingTree n)) :
    simplyGeneratedLaw w n S =
      (partitionSum w n)⁻¹ * ∑ θ, if θ ∈ S then treeWeight w θ else 0 := by
  classical
  rw [simplyGeneratedLaw, Measure.smul_apply, Measure.finsetSum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro θ _
  by_cases h : θ ∈ S <;> simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, h]

/-- The simply generated law is a probability measure when the partition function is nonzero. -/
theorem simplyGeneratedLaw_probability (w : ℕ → ℝ≥0) {n : ℕ}
    (hZ : partitionSum w n ≠ 0) : IsProbabilityMeasure (simplyGeneratedLaw w n) := by
  constructor
  rw [simplyGeneratedLaw_apply]
  simp only [Set.mem_univ, ite_true]
  change (partitionSum w n)⁻¹ * partitionSum w n = 1
  exact ENNReal.inv_mul_cancel hZ (partitionSum_ne_top w n)

private theorem weight_ne_zero_of_node {w : ℕ → ℝ≥0} {b : ℝ} {μ : PMF ℕ}
    (hμ : IsNodeOffspring w b μ) {k : ℕ} (hk : μ k ≠ 0) : w (k + 1) ≠ 0 := by
  intro hz
  have he := hμ k
  simp [hz] at he
  exact hk ((ENNReal.toReal_eq_zero_iff _).mp he |>.resolve_right (μ.apply_ne_top k))

private def branchingTree (k : ℕ) : ℕ → PlaneTree
  | 0 => PlaneTree.node []
  | m + 1 => PlaneTree.node (branchingTree k m :: List.replicate (k - 1) (PlaneTree.node []))

private theorem branchingTree_degrees (k m : ℕ) (hk : 0 < k) :
    ∀ d ∈ (branchingTree k m).degrees, d = 0 ∨ d = k := by
  induction m with
  | zero => simp [branchingTree]
  | succ m ih =>
    intro d hd
    simp only [branchingTree, PlaneTree.degrees_node, List.length_cons, List.length_replicate,
      List.map_cons, List.flatten_cons, List.mem_cons, List.mem_append, List.mem_flatten,
      List.mem_map] at hd
    rcases hd with hd | hd | ⟨l, ⟨t, ht, rfl⟩, hd⟩
    · exact Or.inr (by omega)
    · exact ih d hd
    · obtain rfl := List.eq_of_mem_replicate ht
      exact Or.inl (by simpa using hd)


private theorem branchingTree_size (k m : ℕ) (hk : 0 < k) :
    (branchingTree k m).size = m * k + 1 := by
  induction m with
  | zero => simp [branchingTree]
  | succ m ih =>
    simp [branchingTree, PlaneTree.size_node, ih, Nat.succ_mul]
    omega

/-- Under the assumptions of Theorem 1.1, the partition sum is positive at arbitrarily large sizes. -/
theorem theorem1_1_sizes {α : ℝ} (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b) {μ : PMF ℕ}
    (hμ : IsNodeOffspring w b μ) (hatt : IsAttracted μ α) :
    ∃ᶠ n in atTop, partitionSum w n ≠ 0 := by
  classical
  have _ := hb
  obtain ⟨B, hB⟩ := hatt
  have h1 := weight_ne_zero_of_node hμ (hB.critical.apply_zero_ne_zero hB.nondegenerate)
  obtain ⟨k, hk, hμk⟩ := hB.critical.exists_two_le_ne_zero hB.nondegenerate
  have hwk := weight_ne_zero_of_node hμ hμk
  rw [frequently_atTop]
  intro m
  let t := PlaneTree.node [branchingTree k m]
  let n := t.size
  have hn : n = m * k + 2 := by
    simp [n, t, branchingTree_size k m (by omega)]
    omega
  have h2 : 2 ≤ n := by omega
  have hm : m ≤ n := by nlinarith
  let D : DecoratedPlaneTree n :=
    ⟨⟨t, rfl⟩, ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ => rfl⟩⟩
  let θ := leftCornerInverse (by omega : 0 < n) D
  refine ⟨n, hm, fun hz => ?_⟩
  have hle : treeWeight w θ ≤ partitionSum w n := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ θ)
  have he : treeShape θ = t := shape_leftCornerInverse _ _
  rw [treeWeight_eq_shapeWeight w h2, he] at hle
  have hp : planeShapeWeight w t ≠ 0 := by
    simp only [planeShapeWeight, t, PlaneTree.rootDegree_node, List.length_cons, List.length_nil,
      zero_add, one_ne_zero, ite_false, PlaneTree.degrees_node, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.tail_cons, mul_ne_zero_iff]
    refine ⟨h1, List.prod_ne_zero ?_⟩
    intro hx
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp hx
    rcases branchingTree_degrees k m (by omega) d hd with rfl | rfl
    · exact h1 heq
    · exact hwk heq
  exact hp (by simpa [hz] using hle)


private theorem rootOffspring_exists {w : ℕ → ℝ≥0} {b : ℝ} (hb : 0 < b) {μ : PMF ℕ}
    (hμ : IsNodeOffspring w b μ) (h0 : μ 0 ≠ 0) :
    ∃ μ₀ : PMF ℕ, IsRootOffspring w b μ₀ ∧ Summable (fun k : ℕ => (k : ℝ) * (μ₀ k).toReal) := by
  let D := ∑' l : ℕ, ((l : ℝ) + 1) * w (l + 1) * b ^ l
  let f (k : ℕ) := (w k : ℝ) * b ^ k
  let g (k : ℕ) := if k = 0 then 0 else f k
  have hm := ENNReal.summable_toReal μ.tsum_coe_ne_top
  have hf (k : ℕ) : ((k : ℝ) + 1) * f (k + 1) = b * D * (μ k).toReal := by
    have hD : D ≠ 0 := by
      intro hz
      have hh := hμ 0
      change _ = _ / D at hh
      simp only [hz, div_zero] at hh
      exact (ENNReal.toReal_pos h0 (μ.apply_ne_top 0)).ne' hh
    have hh := hμ k
    change _ = _ / D at hh
    rw [hh]
    dsimp only [f]
    rw [pow_succ]
    field_simp
  have hs : Summable (fun k : ℕ => ((k : ℝ) + 1) * f (k + 1)) :=
    (hm.mul_left (b * D)).congr fun k => (hf k).symm
  have hs' : Summable (fun k : ℕ => f (k + 1)) :=
    .of_nonneg_of_le (fun _ => by dsimp [f]; positivity)
      (fun k => le_mul_of_one_le_left (by dsimp [f]; positivity) (le_add_of_nonneg_left (Nat.cast_nonneg k))) hs
  have hg : Summable g := by
    apply (summable_nat_add_iff 1).mp
    simpa [g] using hs'
  have hg0 (k : ℕ) : 0 ≤ g k := by dsimp [g, f]; split_ifs <;> positivity
  have hg1 : 0 < g 1 := by
    have hw : 0 < (w 1 : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr (weight_ne_zero_of_node hμ h0)
    simp [g, f, mul_pos hw hb]
  have hS : 0 < ∑' k, g k := hg.tsum_pos hg0 1 hg1
  have hsum : ∑' k, ENNReal.ofReal (g k) = ENNReal.ofReal (∑' k, g k) :=
    (ENNReal.ofReal_tsum_of_nonneg hg0 hg).symm
  let μ₀ := PMF.normalize (fun k => ENNReal.ofReal (g k))
    (hsum ▸ (ENNReal.ofReal_pos.mpr hS).ne') hg.tsum_ofReal_ne_top
  have hμ₀ (k : ℕ) : (μ₀ k).toReal = g k / ∑' l, g l := by
    simp [μ₀, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, hsum,
      ENNReal.toReal_ofReal (hg0 k), ENNReal.toReal_ofReal hS.le, div_eq_mul_inv]
  refine ⟨μ₀, ⟨by simp [μ₀, PMF.normalize_apply, g], ?_⟩, ?_⟩
  · intro k hk
    rw [hμ₀, hg.tsum_eq_zero_add]
    simp [g, f, show k ≠ 0 by omega]
  · apply (summable_nat_add_iff 1).mp
    apply (hs.div_const (∑' l, g l)).congr
    intro k
    rw [hμ₀, ← mul_div_assoc, Nat.cast_add, Nat.cast_one]
    simp [g]

private theorem simplyGeneratedLaw_bind (w : ℕ → ℝ≥0) {n : ℕ} (hn : 2 ≤ n) :
    simplyGeneratedLaw w n =
      ((simplyGeneratedLaw w n).map treeShape).bind (uniformEmbeddingLaw (by omega)) := by
  classical
  apply Measure.ext_of_singleton
  intro θ
  let t := treeShape θ
  let E := shapeFiber (by omega : 0 < n) t
  let a := (partitionSum w n)⁻¹ * (planeShapeWeight w t : ℝ≥0∞)
  have hθ : θ ∈ E := by simp [E, t, shapeFiber, treeShape]
  have hE0 : (E.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr ⟨θ, hθ⟩
  have ha (x : NoncrossingTree n) (hx : treeShape x = t) :
      simplyGeneratedLaw w n {x} = a := by
    rw [simplyGeneratedLaw_apply]
    simp [treeWeight_eq_shapeWeight w hn, hx, a, Finset.sum_ite_eq']
  have hmass : ((simplyGeneratedLaw w n).map treeShape) {t} = (E.card : ℝ≥0∞) * a := by
    rw [Measure.map_apply measurable_from_top (measurableSet_singleton t)]
    have hpre : treeShape ⁻¹' {t} = (↑E : Set (NoncrossingTree n)) := by
      ext x
      simp [E, shapeFiber, treeShape]
    rw [hpre, ← sum_measure_singleton]
    rw [Finset.sum_congr rfl (fun x hx => ha x (by simpa [E, shapeFiber, treeShape] using hx)),
      Finset.sum_const, nsmul_eq_mul]
  let f : PlaneTree → ℝ≥0∞ := fun x => (uniformEmbeddingLaw (by omega : 0 < n) x) {θ}
  have hf : f = ({t} : Set PlaneTree).indicator (fun _ => (E.card : ℝ≥0∞)⁻¹) := by
    funext x
    by_cases hx : x = t
    · subst x
      simp [f, uniformEmbeddingLaw, E, hθ]
    · have hnot : θ ∉ shapeFiber (by omega : 0 < n) x := by
        simpa [shapeFiber, t, treeShape, eq_comm] using hx
      simp [f, uniformEmbeddingLaw, hnot, hx]
  rw [Measure.bind_apply (measurableSet_singleton θ) measurable_from_top.aemeasurable]
  change simplyGeneratedLaw w n {θ} = ∫⁻ x, f x ∂(simplyGeneratedLaw w n).map treeShape
  rw [hf, lintegral_indicator_const (measurableSet_singleton t), hmass, ha θ rfl,
    ← mul_assoc, ENNReal.inv_mul_cancel hE0 (ENNReal.natCast_ne_top _), one_mul]

/-- A sequence tends to a limit along the indices satisfying `p` if every strictly increasing subsequence of such indices tends to it. -/
theorem tendsto_along_of_subseq {X : Type*} [TopologicalSpace X]
    {p : ℕ → Prop} {u : ℕ → X} {a : X}
    (h : ∀ q : ℕ → ℕ, StrictMono q → (∀ k, p (q k)) →
      Tendsto (fun k => u (q k)) atTop (𝓝 a)) :
    Tendsto u (along p) (𝓝 a) := by
  rw [tendsto_def]
  intro s hs
  by_contra hns
  have hf : ∃ᶠ n in along p, u n ∉ s := Filter.not_eventually.mp hns
  rw [along, frequently_inf_principal] at hf
  obtain ⟨q, hq, hqu⟩ := extraction_of_frequently_atTop hf
  obtain ⟨k, hk⟩ := ((h q hq (fun k => (hqu k).1)).eventually hs).exists
  exact (hqu k).2 hk

private theorem height_div_size_tendsto {q : ℕ → ℕ} (Q : ℕ → ProbabilityMeasure PlaneTree)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {ν : ProbabilityMeasure ℝ}
    (h : Tendsto (fun k => (Q k).map (fun t => b k / q k * (t.treeHeight : ℝ))) atTop (𝓝 ν)) :
    ∀ ε > 0, Tendsto (fun k => (Q k : Measure PlaneTree).real
      {t | ε < (t.treeHeight : ℝ) / q k}) atTop (𝓝 0) := by
  intro ε hε
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨R, hR⟩ := weak_distance_tail h (0 : ℝ) (ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [hR, hb.eventually_gt_atTop (max 0 ((R : ℝ) / ε))] with k hk hbk
  have hbpos := (le_max_left 0 ((R : ℝ) / ε)).trans_lt hbk
  have hRk := (div_lt_iff₀ hε).mp ((le_max_right 0 ((R : ℝ) / ε)).trans_lt hbk)
  have hm : MeasurableSet {x : ℝ | (R : ℝ) ≤ dist x 0} :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_from_top hm] at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono ?_).trans_lt
    ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hk |>.trans_eq
      (ENNReal.toReal_ofReal hδ.le))
  intro t ht
  change ε < (t.treeHeight : ℝ) / q k at ht
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
  exact ((hRk.trans (mul_lt_mul_of_pos_left ht hbpos)).le.trans
    (by rw [div_mul_eq_mul_div, mul_div_assoc])).trans (le_abs_self _)

private theorem transfer_walk_height {α : ℝ} (hα : 1 < α ∧ α ≤ 2) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hqpos : ∀ k, 0 < q k)
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (hbtop : Tendsto b atTop atTop)
    (P : (k : ℕ) → ProbabilityMeasure (NoncrossingTree (q k)))
    (hbind : ∀ k, (P k : Measure (NoncrossingTree (q k))) =
      ((P k).map treeShape : Measure PlaneTree).bind (uniformEmbeddingLaw (hqpos k)))
    (hW : Tendsto (fun k => ((P k).map treeShape).map (fun t => lukPath t (b k))) atTop
      (𝓝 (levyExcLaw α)))
    (hH : ∀ ε > 0, Tendsto (fun k => ((P k).map treeShape : Measure PlaneTree).real
      {t | ε < (t.treeHeight : ℝ) / q k}) atTop (𝓝 0)) :
    ConvergesInLaw (fun k => (P k : Measure (NoncrossingTree (q k))).map noncrossingTreeCompacts)
      atTop (uniformTriangulationLaw α) := by
  intro f
  let Q (k : ℕ) := (P k).map treeShape
  by_cases hlt : α < 2
  · have hsize (k : ℕ) : ∀ᵐ t ∂(Q k : Measure PlaneTree), t.size = q k := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact (ae_map_iff measurable_from_top.aemeasurable MeasurableSet.of_discrete).mpr
        (Eventually.of_forall fun θ => size_shape (size_pos θ) θ)
    have ht := MainTheorem.stable_of_walk_height ⟨hα.1, hlt⟩ hqtop hqpos
      b hb hbtop Q P hbind hsize hW hH
    simpa only [uniformTriangulationLaw, ite_eq_left hlt, ProbabilityMeasure.toMeasure_map]
      using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f
  · have heq : α = 2 := le_antisymm hα.2 (le_of_not_gt hlt)
    rw [heq] at hW
    have hWP : Tendsto (fun k => (P k).map (fun θ =>
        stepPath (shape (hqpos k) θ).increments (b k))) atTop (𝓝 (levyExcLaw 2)) := by
      apply hW.congr
      intro k
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map measurable_from_top measurable_from_top]
      rfl
    have hHP (ε : ℝ) (hε : 0 < ε) : Tendsto (fun k =>
        (P k : Measure (NoncrossingTree (q k))).real
        {θ | ε < ((shape (hqpos k) θ).treeHeight : ℝ) / q k}) atTop (𝓝 0) := by
      apply (hH ε hε).congr
      intro k
      simp only [ProbabilityMeasure.toMeasure_map, measureReal_def]
      rw [Measure.map_apply measurable_from_top MeasurableSet.of_discrete]
      rfl
    have ht := brownian_of_walk_height hqpos P b hb hWP hHP
    simpa only [uniformTriangulationLaw, ite_eq_right hlt, ProbabilityMeasure.toMeasure_map]
      using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f

/-- Theorem 1.1. -/
theorem theorem1_1 {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    (∀ᵐ L : NonemptyCompacts ClosedDisk ∂(uniformTriangulationLaw α),
      dimH (L : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α)) ∧
    ∀ (w : ℕ → ℝ≥0) (b : ℝ), 0 < b → CriticalEquation w b →
      ∀ μ : PMF ℕ, IsNodeOffspring w b μ → IsAttracted μ α →
        ConvergesInLaw (fun n => (simplyGeneratedLaw w n).map noncrossingTreeCompacts)
          (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0) (uniformTriangulationLaw α) := by
  refine ⟨(dimH_uniformTriangulation hα).mono fun _ h => h.2, ?_⟩
  intro w b hb hcrit μ hμ hatt
  have _ := hcrit -- Criticality is also part of stable attraction.
  obtain ⟨B, hB⟩ := hatt
  have hμzero := hB.critical.apply_zero_ne_zero hB.nondegenerate
  obtain ⟨μ₀, hμ₀, hmean⟩ := rootOffspring_exists hb hμ hμzero
  intro f
  apply tendsto_along_of_subseq
  intro q hq hvalid
  let P (k : ℕ) : ProbabilityMeasure (NoncrossingTree (q k)) :=
    ⟨simplyGeneratedLaw w (q k), simplyGeneratedLaw_probability w (hvalid k).2⟩
  let Q (k : ℕ) := (P k).map treeShape
  let c (k : ℕ) := B (q k)
  have hqpos (k : ℕ) : 0 < q k := by have := (hvalid k).1; omega
  have hcpos (k : ℕ) : 0 < c k := hB.pos _ (by have := hqpos k; omega)
  have hctop : Tendsto c atTop atTop := (Scalar.tendsto_atTop hB).comp hq.tendsto_atTop
  have hshape (k : ℕ) : (Q k : Measure PlaneTree) = condModifiedLaw μ₀ μ (q k) :=
    (ProbabilityMeasure.toMeasure_map _).trans
      (theorem5_1 w hb hμ₀ hμ (hvalid k).1 (hvalid k).2)
  have hmod (k : ℕ) : modifiedLaw μ₀ μ (sizeSet (q k)) ≠ 0 := by
    intro hz
    have hu := congrArg (fun M : Measure PlaneTree => M univ) (hshape k)
    rw [measure_univ, condModifiedLaw, cond_apply MeasurableSet.of_discrete,
      Set.inter_univ, hz, mul_zero] at hu
    exact one_ne_zero hu
  have hqmod : Tendsto q atTop (along fun n => modifiedLaw μ₀ μ (sizeSet n) ≠ 0) :=
    tendsto_inf.mpr ⟨hq.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall hmod)⟩
  have hW : Tendsto (fun k => (Q k).map (fun t => stepPath t.increments (c k))) atTop
      (𝓝 (levyExcLaw α)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    simpa only [ProbabilityMeasure.toMeasure_map, hshape, c, Function.comp_def, lukPath] using
      ((theorem5_4 hB hμ₀.1 hmean g).comp hqmod)
  have hH := height_div_size_tendsto (q := q) Q hctop (ν := (excLaw α).map fun p => ⨆ s, p.2 s)
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mpr fun g => by
      simpa only [ProbabilityMeasure.toMeasure_map, hshape, c, Function.comp_def, lukPath] using
        (((remark5_9_height hB hμ₀.1 hmean).1 g).comp hqmod))
  have ht := transfer_walk_height hα hq.tendsto_atTop hqpos c hcpos hctop P
    (fun k => simplyGeneratedLaw_bind w (hvalid k).1) hW hH f
  exact ht

open Classical in
private theorem degree_critical_root {A : Set ℕ} (h0 : 0 ∉ A) (h1 : 1 ∈ A)
    (hA1 : A ≠ {1}) (hA : A ≠ {1, 2}) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ CriticalEquation (fun k => if k ∈ A then 1 else 0) b := by
  obtain ⟨j, hj, hjA⟩ := exists_degree_ge_three h0 h1 hA1 hA
  have hjc := enumCoeff_large hj hjA
  have hj0 : j ≠ 0 := by omega
  let f (x : ℝ) := ∑' k : ℕ, enumCoeff A k * x ^ k
  have hf0 : f 0 = 0 := by
    unfold f
    rw [show (fun k : ℕ => enumCoeff A k * (0 : ℝ) ^ k) = 0 from by
      funext k
      rcases k with _ | k <;> simp [enumCoeff]]
    exact tsum_zero
  have hc : Continuous (fun x : ℝ => enumCoeff A j * x ^ j) := by fun_prop
  obtain ⟨r, hr, hrc⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (2 : ℝ) ∈ Icc (enumCoeff A j * (0 : ℝ) ^ j) (enumCoeff A j * (1 : ℝ) ^ j) from
      ⟨by simp [zero_pow hj0], by simpa using (show (2 : ℝ) ≤ enumCoeff A j by linarith)⟩)
  have hr1 : r < 1 := lt_of_le_of_ne hr.2 (fun he => by
    simp [he] at hrc
    linarith)
  have hfr : 1 ≤ f r := by
    have := (enumSeries_summable A hr.1 hr1).le_tsum j
      (fun k _ => mul_nonneg (enumCoeff_nonneg A k) (pow_nonneg hr.1 k))
    change enumCoeff A j * r ^ j ≤ f r at this
    linarith
  have hf : ContinuousOn f (Icc 0 r) := by
    refine continuousOn_tsum (fun k => (by fun_prop : Continuous (fun x : ℝ =>
      enumCoeff A k * x ^ k)).continuousOn) (enumSeries_summable A hr.1 hr1) ?_
    intro k x hx
    rw [Real.norm_of_nonneg (mul_nonneg (enumCoeff_nonneg A k) (pow_nonneg hx.1 k))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 k) (enumCoeff_nonneg A k)
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc hr.1 hf ⟨by rw [hf0]; norm_num, hfr⟩
  have hb0 : 0 < b := lt_of_le_of_ne hb.1 (fun he => by simp [← he, hf0] at hfb)
  have hb1 := hb.2.trans_lt hr1
  have hs : HasSum (fun k => enumCoeff A k * b ^ k) 1 := by
    rw [← hfb]
    exact (enumSeries_summable A hb.1 hb1).hasSum
  refine ⟨b, hb0, hb1, ?_⟩
  apply (enumRoot_iff h1 b).mpr hs |>.congr_fun
  intro k
  by_cases hk : k + 1 ∈ A <;> simp [hk]

open scoped Classical in
private def degreeWeights (A : Set ℕ) (k : ℕ) : ℝ≥0 := if k ∈ A then 1 else 0

private theorem treeWeight_degreeWeights {A : Set ℕ} {n : ℕ} (θ : NoncrossingTree n) :
    treeWeight (degreeWeights A) θ = (degreeConstrained A n).indicator 1 θ := by
  classical
  by_cases h : θ ∈ degreeConstrained A n
  · have h' : ∀ v, vertexDegree θ v ∈ A := h
    simp [treeWeight, degreeWeights, h, h']
  · have h' : ¬ ∀ v, vertexDegree θ v ∈ A := h
    obtain ⟨v, hv⟩ := not_forall.mp h'
    rw [Set.indicator_of_notMem h, treeWeight, Finset.prod_eq_zero (Finset.mem_univ v)]
    simp [degreeWeights, hv]

private theorem partitionSum_degreeWeights {A : Set ℕ} (n : ℕ) :
    partitionSum (degreeWeights A) n = Measure.count (degreeConstrained A n) := by
  classical
  let E := Finset.univ.filter (fun θ : NoncrossingTree n => θ ∈ degreeConstrained A n)
  have he : (E : Set _) = degreeConstrained A n := by ext θ; simp [E]
  rw [← he, Measure.count_apply_finset, partitionSum]
  simp only [treeWeight_degreeWeights, Set.indicator, Pi.one_apply]
  rw [← show (∑ θ ∈ E, (1 : ℝ≥0∞)) = E.card by simp]
  exact (Finset.sum_filter _ _).symm

private theorem simplyGeneratedLaw_degreeWeights {A : Set ℕ} (n : ℕ) :
    simplyGeneratedLaw (degreeWeights A) n = uniformOn (degreeConstrained A n) := by
  classical
  ext S hS
  rw [uniformOn, cond_apply MeasurableSet.of_discrete, simplyGeneratedLaw_apply,
    partitionSum_degreeWeights]
  congr 1
  let E := Finset.univ.filter (fun θ : NoncrossingTree n => θ ∈ degreeConstrained A n ∩ S)
  have he : (E : Set _) = degreeConstrained A n ∩ S := by ext θ; simp [E]
  rw [← he, Measure.count_apply_finset]
  simp only [treeWeight_degreeWeights, Set.indicator, Pi.one_apply]
  rw [← show (∑ θ ∈ E, (1 : ℝ≥0∞)) = E.card by simp]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun θ _ => by
    by_cases hθ : θ ∈ degreeConstrained A n <;> by_cases hs : θ ∈ S <;> simp [hθ, hs]

private theorem degreeFilter_eq_bot {A : Set ℕ} (h : ∀ n, 3 ≤ n →
    ¬ (degreeConstrained A n).Nonempty) :
    along (fun n => (degreeConstrained A n).Nonempty) = ⊥ := by
  apply Filter.empty_mem_iff_bot.mp
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 3] with n hn hne
  exact h n hn hne

private theorem degreeOffspring_exists {A : Set ℕ} (h1 : 1 ∈ A)
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ μ : PMF ℕ, IsNodeOffspring (degreeWeights A) b μ ∧ μ 1 ≠ 1 ∧
      Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) := by
  let f (k : ℕ) : ℝ := ((k : ℝ) + 1) * (degreeWeights A (k + 1) : ℝ) * b ^ k
  have hr : ‖b‖ < 1 := by simpa [Real.norm_of_nonneg hb.le]
  classical
  have hw (k : ℕ) : (degreeWeights A k : ℝ) ≤ 1 := by
    by_cases hk : k ∈ A <;> simp [degreeWeights, hk]
  have hf (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hle (k : ℕ) : f k ≤ ((k : ℝ) + 1) * b ^ k := by
    have := mul_le_mul_of_nonneg_left (hw (k + 1)) (show (0 : ℝ) ≤ k + 1 by positivity)
    simpa [f] using mul_le_mul_of_nonneg_right this (pow_nonneg hb.le k)
  have hs : Summable f := by
    refine .of_nonneg_of_le hf hle ?_
    apply ((hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.add
      (summable_geometric_of_norm_lt_one hr)).congr
    intro k
    ring
  have hf0 : f 0 = 1 := by simp [f, degreeWeights, h1]
  have hS := hs.tsum_pos hf 0 (by rw [hf0]; norm_num)
  have hsum : ∑' k, ENNReal.ofReal (f k) = ENNReal.ofReal (∑' k, f k) :=
    (ENNReal.ofReal_tsum_of_nonneg hf hs).symm
  have hne : (∑' k, ENNReal.ofReal (f k)) ≠ 0 := by
    rw [hsum]
    exact (ENNReal.ofReal_pos.mpr hS).ne'
  let μ := PMF.normalize (fun k => ENNReal.ofReal (f k)) hne hs.tsum_ofReal_ne_top
  have hμ : IsNodeOffspring (degreeWeights A) b μ := by
    intro k
    change (μ k).toReal = f k / ∑' j, f j
    simp [μ, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, hsum,
      ENNReal.toReal_ofReal (hf k), ENNReal.toReal_ofReal hS.le, div_eq_mul_inv]
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro hm
    have hz : μ 0 = 0 := by
      have hh := (PMF.apply_eq_one_iff μ 1).mp hm
      by_contra hn
      have hh0 : 0 ∈ μ.support := (μ.mem_support_iff 0).mpr hn
      simp [hh] at hh0
    have h := hμ 0
    change (μ 0).toReal = f 0 / ∑' k, f k at h
    rw [hz, ENNReal.toReal_zero, hf0] at h
    exact (one_div_pos.mpr hS).ne' h.symm
  · refine Summable.of_nonneg_of_le
      (f := fun k : ℕ => (k : ℝ) ^ 2 * (((k : ℝ) + 1) * b ^ k / ∑' j, f j))
      (fun _ => by positivity) (fun k => ?_) ?_
    · have hμk := hμ k
      change (μ k).toReal = f k / ∑' j, f j at hμk
      rw [hμk]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hle k) hS.le) (sq_nonneg _)
    · apply (((summable_pow_mul_geometric_of_norm_lt_one 3 hr).add
        (summable_pow_mul_geometric_of_norm_lt_one 2 hr)).div_const (∑' j, f j)).congr
      intro k
      ring

private theorem degreeOffspring_critical {A : Set ℕ} {b : ℝ} {μ : PMF ℕ}
    (hμ : IsNodeOffspring (degreeWeights A) b μ)
    (hc : CriticalEquation (degreeWeights A) b) : IsCritical μ := by
  let D := ∑' l : ℕ, ((l : ℝ) + 1) * (degreeWeights A (l + 1) : ℝ) * b ^ l
  have hm := ENNReal.summable_toReal μ.tsum_coe_ne_top
  have hm1 : HasSum (fun k : ℕ => (μ k).toReal) 1 := by
    convert hm.hasSum using 1
    rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]
  have hscaled : HasSum (fun k : ℕ => ((k : ℝ) - 1) * (μ k).toReal) 0 := by
    convert hc.div_const D using 1
    · funext k
      rw [hμ]
      change _ * (_ / D) = _ / D
      ring
    · simp
  have hmean : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1 := by
    convert hscaled.add hm1 using 1
    · funext k
      ring
    · simp
  unfold IsCritical
  rw [← ENNReal.toReal_eq_one_iff,
    ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (μ.apply_ne_top k))]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using hmean.tsum_eq

/-- Corollary 1.3. -/
theorem corollary1_3 {A : Set ℕ} (h0 : 0 ∉ A) (h12 : A ≠ {1, 2}) :
    ConvergesInLaw (fun n => (uniformOn (degreeConstrained A n)).map noncrossingTreeCompacts)
      (along fun n => (degreeConstrained A n).Nonempty) (uniformTriangulationLaw 2) := by
  classical
  by_cases h1 : 1 ∈ A
  · by_cases hA : A = {1}
    · have hbot := degreeFilter_eq_bot (A := A) (fun n hn ⟨θ, hθ⟩ => by
        have hv (v : Fin n) : vertexDegree θ v = 1 := by simpa [hA] using hθ v
        have hsum := enum_degree_sum θ
        simp [hv] at hsum
        omega)
      intro f
      rw [hbot]
      exact tendsto_bot
    · obtain ⟨b, hb, hb1, hcrit⟩ := degree_critical_root h0 h1 hA h12
      obtain ⟨μ, hμ, hne, hvar⟩ := degreeOffspring_exists h1 hb hb1
      have hc := degreeOffspring_critical hμ hcrit
      have ht := (theorem1_1 (α := 2) (by norm_num)).2 (degreeWeights A) b hb hcrit μ hμ
        (isAttracted_of_finiteVariance hc hne hvar)
      intro f
      simp_rw [simplyGeneratedLaw_degreeWeights] at ht
      apply (ht f).mono_left
      refine le_inf inf_le_left (le_principal_iff.mpr (eventually_inf_principal.mpr ?_))
      filter_upwards [eventually_ge_atTop 2] with n hn hA
      exact ⟨hn, by rw [partitionSum_degreeWeights]; exact Measure.count_ne_zero_iff.mpr hA⟩
  · have hbot := degreeFilter_eq_bot (A := A) (fun _ hn h => h1 (enum_has_one (by omega) h))
    intro f
    rw [hbot]
    exact tendsto_bot
/-- The longest-edge limit in Corollary 1.3, given the Brownian longest-chord law. -/
theorem corollary1_3_longestChord_of {A : Set ℕ} (h0 : 0 ∉ A) (h12 : A ≠ {1, 2})
    (hlaw : (uniformTriangulationLaw 2).map longestChord = longestChordLaw) :
    ConvergesInLaw (fun n => (uniformOn (degreeConstrained A n)).map treeLongestChord)
      (along fun n => (degreeConstrained A n).Nonempty) longestChordLaw := by
  let g := longestChordContinuousMap
  have hmap : (uniformTriangulationLaw 2).map g = longestChordLaw := by
    refine (Measure.map_congr ?_).trans hlaw
    rw [show uniformTriangulationLaw 2 = (brownianTriangulationLaw :
      Measure (NonemptyCompacts ClosedDisk)) by simp [uniformTriangulationLaw]]
    filter_upwards [ae_brownianTriangulationLaw_good] with L hL
    obtain ⟨f, hf, he, hmin, hK, hgeo, hmax⟩ := hL
    exact longestChordContinuousMap_eq hgeo
  intro f
  have ht := corollary1_3 h0 h12 (f.compContinuous g)
  have heq (M : Measure (NonemptyCompacts ClosedDisk)) :
      ∫ x, f.compContinuous g x ∂M = ∫ y, f y ∂M.map g :=
    (integral_map g.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm
  simp only [heq, hmap] at ht
  apply ht.congr'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 2] with n hn _
  have hg (θ : NoncrossingTree n) : g (noncrossingTreeCompacts θ) = treeLongestChord θ := by
    have hgeo : IsGeodesicLamination (noncrossingTreeCompacts θ) :=
      isGeodesicLamination_codedCompactsOfRelation (nonCrossingFamily_noncrossingTreeChordRelation θ)
    exact (longestChordContinuousMap_eq hgeo).trans (longestChord_noncrossingTreeCompacts hn θ)
  rw [Measure.map_map g.continuous.measurable measurable_from_top]
  simp only [Function.comp_def, hg]


end

end TriangulatingStableLaminations.Proofs
