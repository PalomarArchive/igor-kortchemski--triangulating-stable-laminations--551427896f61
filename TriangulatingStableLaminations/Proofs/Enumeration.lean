/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import BGW.Combinatorics.NonCrossingTree.ShapeLaw
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Scalar.ForestBounds
import BGW.Tree.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proofs: Theorem 1.4
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.StableTrees BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal
open scoped Topology

namespace TriangulatingStableLaminations.Proofs

noncomputable section

/-! ## The critical equation -/

/-- If the degree set is neither `{1}` nor `{1, 2}`, it contains some degree at least three. -/
theorem exists_degree_ge_three {A : Set ℕ} (h0 : 0 ∉ A) (h1 : 1 ∈ A)
    (hA1 : A ≠ {1}) (hA : A ≠ {1, 2}) : ∃ j : ℕ, 2 ≤ j ∧ j + 1 ∈ A := by
  by_contra! h
  have hsmall {k : ℕ} (hk : k ∈ A) : k = 1 ∨ k = 2 := by
    rcases k with _ | k
    · exact (h0 hk).elim
    · have hn : ¬ 2 ≤ k := fun hle => h k hle (by simpa [Nat.succ_eq_add_one] using hk)
      omega
  by_cases h2 : 2 ∈ A
  · apply hA
    ext k
    simp only [mem_insert_iff, mem_singleton_iff]
    exact ⟨hsmall, fun hk => hk.elim (fun h => h ▸ h1) (fun h => h ▸ h2)⟩
  · apply hA1
    ext k
    simp only [mem_singleton_iff]
    exact ⟨fun hk => (hsmall hk).resolve_right (fun h => h2 (h ▸ hk)),
      fun h => h ▸ h1⟩

open Classical in
/-- The coefficient of the enumeration series: `(k + 1) (k - 1)` when `k ≥ 2` and `k + 1` is an allowed degree, and `0` otherwise. -/
@[expose] noncomputable def enumCoeff (A : Set ℕ) (k : ℕ) : ℝ :=
  if 2 ≤ k ∧ k + 1 ∈ A then ((k : ℝ) + 1) * ((k : ℝ) - 1) else 0

/-- The enumeration coefficients are nonnegative. -/
theorem enumCoeff_nonneg (A : Set ℕ) (k : ℕ) : 0 ≤ enumCoeff A k := by
  unfold enumCoeff
  split_ifs with h
  · have hk : (2 : ℝ) ≤ k := by exact_mod_cast h.1
    exact mul_nonneg (by positivity) (by linarith)
  · rfl

/-- The enumeration coefficients are at most `k ^ 2`. -/
theorem enumCoeff_le (A : Set ℕ) (k : ℕ) : enumCoeff A k ≤ (k : ℝ)^2 := by
  unfold enumCoeff
  split_ifs <;> nlinarith

/-- The coefficient of an allowed degree `j + 1 ≥ 3` is at least `3`. -/
theorem enumCoeff_large {A : Set ℕ} {j : ℕ} (hj : 2 ≤ j) (hjA : j + 1 ∈ A) :
    3 ≤ enumCoeff A j := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rw [enumCoeff, ite_eq_left ⟨hj, hjA⟩]
  nlinarith

/-- The enumeration series is summable on `[0, 1)`. -/
theorem enumSeries_summable (A : Set ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    Summable fun k : ℕ => enumCoeff A k * x ^ k :=
  .of_nonneg_of_le (fun k => mul_nonneg (enumCoeff_nonneg A k) (pow_nonneg hx k))
    (fun k => mul_le_mul_of_nonneg_right (enumCoeff_le A k) (pow_nonneg hx k))
    (summable_pow_mul_geometric_of_norm_lt_one 2 (by simpa [Real.norm_of_nonneg hx] using hx1))

open Classical in
/-- The critical equation for the enumeration series is equivalent to the series with coefficients `enumCoeff` summing to `1`. -/
theorem enumRoot_iff {A : Set ℕ} (h1 : 1 ∈ A) (x : ℝ) :
    HasSum (fun k : ℕ => if k + 1 ∈ A then ((k : ℝ) + 1) * ((k : ℝ) - 1) * x ^ k else 0) 0 ↔
      HasSum (fun k : ℕ => enumCoeff A k * x ^ k) 1 := by
  conv_lhs => rw [← hasSum_nat_add_iff' 2]
  conv_rhs => rw [← hasSum_nat_add_iff' 2]
  simp [Finset.sum_range_succ, h1, enumCoeff, show ∀ k : ℕ, 2 ≤ k + 2 from by omega]

open Classical in
/-- The equation in Theorem 1.4 has a unique positive root, in `(0, 1)`. -/
theorem theorem1_4_root {A : Set ℕ} (h0 : 0 ∉ A) (h1 : 1 ∈ A) (hA1 : A ≠ {1}) (hA : A ≠ {1, 2}) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ x : ℝ, 0 < x →
      (HasSum (fun k : ℕ => if k + 1 ∈ A then ((k : ℝ) + 1) * ((k : ℝ) - 1) * x ^ k else 0) 0 ↔
        x = b) := by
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
  have hstrict {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
      (hy : Summable fun k => enumCoeff A k * y ^ k) : f x < f y :=
    Summable.tsum_lt_tsum_of_nonneg (fun k => mul_nonneg (enumCoeff_nonneg A k) (pow_nonneg hx k))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le k) (enumCoeff_nonneg A k))
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx hj0) (by linarith)) hy
  refine ⟨b, hb0, hb1, fun x hx => (enumRoot_iff h1 x).trans ⟨?_, ?_⟩⟩
  · intro hsx
    rcases lt_trichotomy x b with h | h | h
    · have := hstrict hx.le h hs.summable
      have hfx : f x = 1 := hsx.tsum_eq
      rw [hfx, hfb] at this
      exact (lt_irrefl _ this).elim
    · exact h
    · have := hstrict hb.1 h hsx.summable
      have hfx : f x = 1 := hsx.tsum_eq
      rw [hfx, hfb] at this
      exact (lt_irrefl _ this).elim
  · rintro rfl
    exact hs

/-! ## Degrees and admissible sizes -/

/-- The degree of a vertex of a noncrossing tree is its degree in the associated simple graph. -/
theorem vertexDegree_eq_chordGraph_degree {n : ℕ} (θ : NoncrossingTree n) (v : Fin n) :
    vertexDegree θ v = (by classical exact (chordGraph θ.edges).degree v) := by
  classical
  let G := chordGraph θ.edges
  let _ : Fintype (G.neighborSet v) :=
    Set.Finite.fintype (Set.finite_univ.subset (Set.subset_univ _))
  rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]
  unfold vertexDegree
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hv⟩
    refine ⟨?_, hv⟩
    rw [SimpleGraph.mem_edgeFinset]
    dsimp only [G, chordGraph]
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨he, θ.noLoops e he⟩
  · rintro ⟨he, hv⟩
    refine ⟨?_, hv⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    dsimp only [G, chordGraph] at he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    exact he.1

private theorem enum_treeWeight_eq_noncrossingTreeWeight (w : ℕ → ℝ≥0) {n : ℕ} (hn : 2 ≤ n)
    (θ : NoncrossingTree n) :
    treeWeight w θ = (noncrossingTreeWeight w (by omega) θ : ℝ≥0∞) := by
  classical
  rw [noncrossingTreeWeight_eq_prod_degree w hn]
  unfold treeWeight
  push_cast
  apply Finset.prod_congr rfl
  intro v _
  rw [vertexDegree_eq_chordGraph_degree]

/-- The vertex degrees of a noncrossing tree on `n` vertices sum to `2 (n - 1)`. -/
theorem enum_degree_sum {n : ℕ} (θ : NoncrossingTree n) :
    ∑ v, vertexDegree θ v = 2 * (n - 1) := by
  classical
  simp_rw [vertexDegree_eq_chordGraph_degree]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  have he := θ.isTree.card_edgeFinset
  simp only [Fintype.card_fin] at he
  omega

/-- Every vertex of a noncrossing tree on at least two vertices has positive degree. -/
theorem enum_degree_pos {n : ℕ} (hn : 2 ≤ n) (θ : NoncrossingTree n) (v : Fin n) :
    0 < vertexDegree θ v := by
  classical
  let : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    fun h => by simpa using congrArg Fin.val h⟩⟩
  rw [vertexDegree_eq_chordGraph_degree]
  exact θ.isTree.connected.preconnected.degree_pos_of_nontrivial v

/-- A nonempty degree-constrained family on at least two vertices allows the degree `1`. -/
theorem enum_has_one {A : Set ℕ} {n : ℕ} (hn : 2 ≤ n)
    (h : (degreeConstrained A n).Nonempty) : 1 ∈ A := by
  obtain ⟨θ, hθ⟩ := h
  by_contra h1
  have hle : (∑ _v : Fin n, 2) ≤ ∑ v, vertexDegree θ v := by
    apply Finset.sum_le_sum
    intro v _
    have hv := enum_degree_pos hn θ v
    have hne : vertexDegree θ v ≠ 1 := fun he => h1 (he ▸ hθ v)
    omega
  rw [enum_degree_sum] at hle
  simp at hle
  omega

private theorem enum_empty_filter {A : Set ℕ} (h1 : 1 ∉ A) :
    (along fun n => (degreeConstrained A n).Nonempty) = ⊥ := by
  apply Filter.empty_mem_iff_bot.mp
  filter_upwards [(eventually_ge_atTop 2).filter_mono (show
    (along fun n => (degreeConstrained A n).Nonempty) ≤ atTop from inf_le_left),
    (eventually_principal.mpr fun _ h => h).filter_mono (show
    (along fun n => (degreeConstrained A n).Nonempty) ≤ 𝓟 {n | (degreeConstrained A n).Nonempty}
      from inf_le_right)] with n hn h
  exact h1 (enum_has_one hn h)

private theorem enum_size_residue {A : Set ℕ} {n d : ℕ} (hn : 2 ≤ n)
    (hd : ∀ k ∈ A, d ∣ k - 1) (h : (degreeConstrained A n).Nonempty) :
    d ∣ n - 2 := by
  obtain ⟨θ, hθ⟩ := h
  have hs : (∑ v, (vertexDegree θ v - 1)) + n = 2 * (n - 1) := by
    have he (v : Fin n) : vertexDegree θ v - 1 + 1 = vertexDegree θ v := by
      have := enum_degree_pos hn θ v
      omega
    simpa [Finset.sum_add_distrib, enum_degree_sum] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => he v)
  have he : (∑ v, (vertexDegree θ v - 1)) = n - 2 := by omega
  rw [← he]
  exact Finset.dvd_sum fun v _ => hd _ (hθ v)

open Classical in
private theorem enum_has_large {A : Set ℕ} (h1 : 1 ∈ A) {b : ℝ}
    (hroot : HasSum
      (fun k : ℕ => if k + 1 ∈ A then ((k : ℝ) + 1) * ((k : ℝ) - 1) * b ^ k else 0) 0) :
    ∃ j : ℕ, 2 ≤ j ∧ j + 1 ∈ A := by
  have hs := (enumRoot_iff h1 b).mp hroot
  by_contra! h
  have hz (k : ℕ) : enumCoeff A k = 0 := by
    rw [enumCoeff, ite_eq_right]
    exact fun hk => h k hk.1 hk.2
  simpa [hz] using hs.tsum_eq

/-! ## Offspring laws and lattice span -/

open Classical in
private noncomputable def enumNode (A : Set ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  if k + 1 ∈ A then ((k : ℝ) + 1) * b ^ k else 0

open Classical in
private noncomputable def enumRoot (A : Set ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  if k ∈ A then b ^ k else 0

private theorem enumNode_moment (A : Set ℕ) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) (d : ℕ) :
    Summable fun k : ℕ => (k : ℝ) ^ d * enumNode A b k := by
  have hn : ‖b‖ < 1 := by rwa [Real.norm_of_nonneg hb]
  refine .of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one (d + 1) hn).add
      (summable_pow_mul_geometric_of_norm_lt_one d hn))
  · unfold enumNode
    split_ifs <;> positivity
  · have he : (k : ℝ) ^ (d + 1) * b ^ k + (k : ℝ) ^ d * b ^ k =
        (k : ℝ) ^ d * (((k : ℝ) + 1) * b ^ k) := by rw [pow_succ]; ring
    simp only [he, enumNode]
    split_ifs
    · rfl
    · rw [mul_zero]
      positivity

private theorem enumRoot_moment (A : Set ℕ) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) (d : ℕ) :
    Summable fun k : ℕ => (k : ℝ) ^ d * enumRoot A b k := by
  refine .of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hb]))
  · unfold enumRoot
    split_ifs <;> positivity
  · unfold enumRoot
    split_ifs
    · rfl
    · rw [mul_zero]
      positivity

private theorem enum_normalized_pmf {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f)
    (hS : 0 < ∑' l, f l) : ∃ μ : PMF ℕ, ∀ k, (μ k).toReal = f k / ∑' l, f l := by
  have hnorm : ∑' k, ENNReal.ofReal (f k) = ENNReal.ofReal (∑' k, f k) :=
    (ENNReal.ofReal_tsum_of_nonneg hf hs).symm
  have h0 : (∑' k, ENNReal.ofReal (f k)) ≠ 0 := by
    rw [hnorm]
    exact (ENNReal.ofReal_pos.mpr hS).ne'
  let μ := PMF.normalize (fun k => ENNReal.ofReal (f k)) h0 hs.tsum_ofReal_ne_top
  refine ⟨μ, fun k => ?_⟩
  simp only [μ, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, hnorm,
    ENNReal.toReal_ofReal (hf k), ENNReal.toReal_ofReal hS.le, div_eq_mul_inv]

open Classical in
private theorem enum_node_critical {A : Set ℕ} {b : ℝ}
    (hroot : HasSum
      (fun k : ℕ => if k + 1 ∈ A then ((k : ℝ) + 1) * ((k : ℝ) - 1) * b ^ k else 0) 0)
    (hb : 0 ≤ b) (hb1 : b < 1) (hS : 0 < ∑' l, enumNode A b l) {μ : PMF ℕ}
    (hμ : ∀ k, (μ k).toReal = enumNode A b k / ∑' l, enumNode A b l) : IsCritical μ := by
  have h0 : Summable (enumNode A b) := by simpa using enumNode_moment A hb hb1 0
  have h1 : Summable fun k : ℕ => (k : ℝ) * enumNode A b k := by
    simpa using enumNode_moment A hb hb1 1
  have heq : ∑' k : ℕ, (k : ℝ) * enumNode A b k = ∑' k, enumNode A b k := by
    apply sub_eq_zero.mp
    rw [← h1.tsum_sub h0]
    rw [← hroot.tsum_eq]
    apply tsum_congr
    intro k
    unfold enumNode
    split_ifs <;> ring
  change ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1
  have he (k : ℕ) : (k : ℝ≥0∞) * μ k =
      ENNReal.ofReal ((k : ℝ) * enumNode A b k / ∑' l, enumNode A b l) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by simp) (μ.apply_ne_top k)),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, hμ, mul_div_assoc]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => by apply div_nonneg _ hS.le; unfold enumNode; split_ifs <;> positivity)
    (h1.div_const _), tsum_div_const, heq, div_self hS.ne', ENNReal.ofReal_one]

private theorem enum_node_support {A : Set ℕ} {b : ℝ} (hb : 0 < b)
    (hS : 0 < ∑' l, enumNode A b l) {μ : PMF ℕ}
    (hμ : ∀ k, (μ k).toReal = enumNode A b k / ∑' l, enumNode A b l)
    (k : ℕ) : μ k ≠ 0 ↔ k + 1 ∈ A := by
  have he : (μ k).toReal ≠ 0 ↔ μ k ≠ 0 := by
    rw [ENNReal.toReal_ne_zero, and_iff_left (μ.apply_ne_top k)]
  rw [← he, hμ, div_ne_zero_iff, and_iff_left hS.ne']
  · unfold enumNode
    split_ifs with h
    · simp [h, (show 0 < ((k : ℝ) + 1) * b ^ k by positivity).ne']
    · simp [h]

private theorem enum_latticeSpan {A : Set ℕ} (h0 : 0 ∉ A) {μ : PMF ℕ}
    (hμ : ∀ k : ℕ, μ k ≠ 0 ↔ k + 1 ∈ A) (hz : μ 0 ≠ 0) :
    Scalar.latticeSpan μ = gcdPred A := by
  unfold Scalar.latticeSpan gcdPred
  congr 1
  ext d
  constructor
  · intro h k hk
    have hk0 : k ≠ 0 := fun he => h0 (he ▸ hk)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hi : (d : ℤ) ∣ (i : ℤ) := by
      simpa using h i 0 ((hμ i).mpr (by simpa [Nat.succ_eq_add_one] using hk)) hz
    simpa using (Int.natCast_dvd.mp hi)
  · intro h i j hi hj
    have hi' : d ∣ i := by simpa using h (i + 1) ((hμ i).mp hi)
    have hj' : d ∣ j := by simpa using h (j + 1) ((hμ j).mp hj)
    exact dvd_sub (Int.natCast_dvd.mpr hi') (Int.natCast_dvd.mpr hj')

/-! ## Exact size probability -/

private theorem prod_scalar_pow (a b : ℝ≥0∞) (ds : List ℕ) :
    (ds.map (fun k => a * b ^ k)).prod = a ^ ds.length * b ^ ds.sum := by
  induction ds with
  | nil => simp
  | cons k ds ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.sum_cons, pow_succ', pow_add]
    ac_rfl

private theorem rootModifiedLaw_atom_of_tilt (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0)
    (a b c : ℝ≥0∞)
    (hμ₀ : ∀ k : ℕ, k ≠ 0 → μ₀ {k} = c * (w k : ℝ≥0∞) * b ^ k)
    (hμ : ∀ k : ℕ, μ {k} = a * (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k)
    (t : PlaneTree) (ht : t.rootDegree ≠ 0) :
    rootModifiedLaw μ₀ μ {t.toLocallyFinite} =
      (c * a ^ (t.size - 1) * b ^ (t.size - 1)) * (w t.rootDegree : ℝ≥0∞) *
        (t.degrees.tail.map fun k : ℕ =>
          ((k : ℝ≥0∞) + 1) * (w (k + 1) : ℝ≥0∞)).prod := by
  cases t with
  | node ts =>
    let ds := (ts.map PlaneTree.degrees).flatten
    have hlen : ds.length = (PlaneTree.node ts).size - 1 := by
      have hl := PlaneTree.length_degrees (PlaneTree.node ts)
      simp only [PlaneTree.degrees_node, List.length_cons] at hl
      change ds.length + 1 = _ at hl
      omega
    have hsum : ts.length + ds.sum = (PlaneTree.node ts).size - 1 := by
      have hs := PlaneTree.sum_degrees_add_one (PlaneTree.node ts)
      simp only [PlaneTree.degrees_node, List.sum_cons] at hs
      change ts.length + ds.sum + 1 = _ at hs
      omega
    have hroot : ts.length ≠ 0 := by simpa using ht
    let v : ℕ → ℝ≥0∞ := fun k => (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞)
    have hfactor (k : ℕ) : μ {k} = (a * b ^ k) * v k := by
      rw [hμ]
      unfold v
      ac_rfl
    rw [rootModifiedLaw_toLocallyFinite]
    simp only [PlaneTree.children_node, PlaneTree.rootDegree_node, hμ₀ _ hroot,
      PlaneTree.degrees_node, List.tail_cons]
    change c * (w ts.length : ℝ≥0∞) * b ^ ts.length *
      (ts.map fun s => (s.degrees.map (fun k => μ {k})).prod).prod = _
    have hflat : (ts.map fun s => (s.degrees.map (fun k => μ {k})).prod).prod =
        (ds.map fun k => μ {k}).prod := by
      simp only [ds, List.map_flatten, List.prod_flatten, List.map_map]
      rfl
    rw [hflat]
    simp_rw [hfactor]
    rw [List.prod_map_mul, prod_scalar_pow, hlen, ← hsum, pow_add b ts.length ds.sum]
    change c * (w ts.length : ℝ≥0∞) * b ^ ts.length *
        (a ^ (ts.length + ds.sum) * b ^ ds.sum * (ds.map v).prod) =
      c * a ^ (ts.length + ds.sum) * (b ^ ts.length * b ^ ds.sum) *
        (w ts.length : ℝ≥0∞) * (ds.map v).prod
    ac_rfl


/-- Left corner labellings of a plane tree correspond to independent choices of a corner at each vertex. -/
def cornerChoices (t : PlaneTree) (m : ℕ) :
    LeftCornerLabels t (m + 1) ≃ ((i : Fin m) → Fin (t.degrees.getD (i.1 + 1) 0 + 1)) where
  toFun l i := ⟨l.1 i.succ, Nat.lt_succ_of_le (l.2.1 i.succ)⟩
  invFun f := ⟨Fin.cases 0 (fun i => (f i).1), by
    constructor
    · intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      simpa using Nat.le_of_lt_succ (f j).2
    · intro h
      rfl⟩
  left_inv l := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (l.2.2 (Nat.succ_pos m)).symm
    · simp
  right_inv f := by
    funext i
    apply Fin.ext
    simp

private theorem rootDegree_ne_zero_of_size {t : PlaneTree} (ht : 2 ≤ t.size) :
    t.rootDegree ≠ 0 := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons a ts => simp

private theorem degrees_tail_ofFn {t : PlaneTree} {m : ℕ} (ht : t.size = m + 1) :
    (List.ofFn fun i : Fin m => t.degrees.getD (i.1 + 1) 0) = t.degrees.tail := by
  have hdeg := PlaneTree.length_degrees t
  rw [ht] at hdeg
  apply List.ext_getElem (by simp [hdeg])
  intro j hj hj'
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (by omega)]
  simp

private theorem prod_degrees_tail {t : PlaneTree} {m : ℕ} (ht : t.size = m + 1)
    {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ i : Fin m, f (t.degrees.getD (i.1 + 1) 0)) = (t.degrees.tail.map f).prod := by
  rw [← List.prod_ofFn, ← degrees_tail_ofFn ht, List.map_ofFn]
  rfl

private theorem corner_count {t : PlaneTree} {m : ℕ} [Fintype (LeftCornerLabels t (m + 1))]
    (ht : t.size = m + 1) :
    ((Fintype.card (LeftCornerLabels t (m + 1)) : ℕ) : ℝ≥0∞) =
      (t.degrees.tail.map (fun k : ℕ => (k : ℝ≥0∞) + 1)).prod := by
  rw [Fintype.card_congr (cornerChoices t m), Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  exact prod_degrees_tail ht (fun k : ℕ => (k : ℝ≥0∞) + 1)

private theorem coe_prod_weight (w : ℕ → ℝ≥0) (ds : List ℕ) :
    ((ds.map fun k => w (k + 1)).prod : ℝ≥0∞) =
      (ds.map fun k => (w (k + 1) : ℝ≥0∞)).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [ih]

private theorem enum_mass_tilt (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0)
    (a b c : ℝ≥0∞)
    (hμ₀ : ∀ k : ℕ, k ≠ 0 → μ₀ {k} = c * (w k : ℝ≥0∞) * b ^ k)
    (hμ : ∀ k : ℕ, μ {k} = a * (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k)
    {n : ℕ} (hn : 2 ≤ n) :
    rootModifiedLaw μ₀ μ (sizeEvent n) = c * a ^ (n - 1) * b ^ (n - 1) * partitionSum w n := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let p : 0 < m + 1 := Nat.succ_pos m
  let K : ℝ≥0∞ := c * a ^ m * b ^ m
  let ν := rootModifiedLaw μ₀ μ
  let S := {t : PlaneTree // t.size = m + 1}
  let _ : ∀ t : S, Fintype (LeftCornerLabels t.1 (m + 1)) :=
    fun t => Fintype.ofEquiv _ (cornerChoices t.1 m).symm
  let _ : Fintype (DecoratedPlaneTree (m + 1)) :=
    inferInstanceAs (Fintype (Σ t : S, LeftCornerLabels t.1 (m + 1)))
  have hatom (t : S) :
      ν {t.1.toLocallyFinite} = K *
        (((Fintype.card (LeftCornerLabels t.1 (m + 1))) : ℕ) : ℝ≥0∞) *
        (planeShapeWeight w t.1 : ℝ≥0∞) := by
    have ht := t.2
    have hr := rootDegree_ne_zero_of_size (show 2 ≤ t.1.size by omega)
    rw [rootModifiedLaw_atom_of_tilt μ₀ μ w a b c hμ₀ hμ t.1 hr, ht,
      Nat.add_sub_cancel, corner_count ht, planeShapeWeight, ite_eq_right hr, ENNReal.coe_mul,
      coe_prod_weight, List.prod_map_mul]
    dsimp only [K]
    ac_rfl
  have hU : sizeEvent (m + 1) = ⋃ t : S, {t.1.toLocallyFinite} := by
    rw [BGW.LocallyFinite.sizeEvent_eq_image]
    ext T
    simp [S, eq_comm]
  change ν (sizeEvent (m + 1)) = K * partitionSum w (m + 1)
  rw [hU, measure_iUnion, tsum_fintype]
  · unfold partitionSum
    simp_rw [enum_treeWeight_eq_noncrossingTreeWeight w hn]
    rw [Finset.mul_sum, ← Equiv.sum_comp (decoratedPlaneTreeEquivNoncrossingTree p)]
    change (∑ t : S, ν {t.1.toLocallyFinite}) = ∑ D : Σ t : S, LeftCornerLabels t.1 (m + 1),
      K * (noncrossingTreeWeight w p (leftCornerInverse p D) : ℝ≥0∞)
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro t _
    have he (l : LeftCornerLabels t.1 (m + 1)) : shape p (leftCornerInverse p ⟨t, l⟩) = t.1 :=
      shape_leftCornerInverse p _
    simp only [noncrossingTreeWeight, he, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hatom]
    ac_rfl
  · intro t s hts
    exact Set.disjoint_singleton.mpr (fun h => hts
      (Subtype.ext (PlaneTree.toLocallyFinite_injective h)))
  · exact fun _ => measurableSet_singleton _

open Classical in
private noncomputable def enumWeight (A : Set ℕ) (k : ℕ) : ℝ≥0 :=
  if k ∈ A then 1 else 0

private theorem enum_partition_card (A : Set ℕ) (n : ℕ) :
    partitionSum (enumWeight A) n = ((degreeConstrained A n).ncard : ℝ≥0∞) := by
  classical
  have h (θ : NoncrossingTree n) : treeWeight (enumWeight A) θ =
      if θ ∈ degreeConstrained A n then 1 else 0 := by
    by_cases hθ : θ ∈ degreeConstrained A n
    · have hmem (v : Fin n) : vertexDegree θ v ∈ A := hθ v
      simp [treeWeight, enumWeight, hmem, hθ]
    · have hnot : ¬ ∀ v, vertexDegree θ v ∈ A := hθ
      push Not at hnot
      obtain ⟨v, hv⟩ := hnot
      rw [ite_eq_right hθ, treeWeight]
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [enumWeight, hv])
  simp_rw [partitionSum, h]
  rw [Set.ncard_eq_toFinset_card, ← Finset.sum_filter]
  simp

/-! ## Finite variance and the lattice limit -/

private theorem enum_pmf_memLp {μ : PMF ℕ}
    (hs : Summable fun k : ℕ => (k : ℝ)^2 * (μ k).toReal) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure := by
  refine (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun k : ℕ => sq_nonneg (k : ℝ)),
    lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have he (k : ℕ) : ENNReal.ofReal ((k : ℝ)^2) * μ k =
      ENNReal.ofReal ((k : ℝ)^2 * (μ k).toReal) := by
    rw [ENNReal.ofReal_mul (sq_nonneg (k : ℝ)), ENNReal.ofReal_toReal (μ.apply_ne_top k)]
  simpa only [he] using hs.tsum_ofReal_ne_top.lt_top

private theorem enum_variance {μ : PMF ℕ} (hc : IsCritical μ)
    (hfin : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure) :
    ∫ z : ℤ, (z : ℝ)^2 ∂stepLaw μ =
      ∑' k : ℕ, ((k : ℝ)^2 - 1) * (μ k).toReal := by
  have hsq := (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).1 hfin
  have hi := hfin.integrable (by norm_num)
  have hminus : Integrable (fun k : ℕ => (k : ℝ)^2 - 1) μ.toMeasure :=
    hsq.sub (integrable_const _)
  have hc' : (∫ k : ℕ, (k : ℝ) - 1 ∂μ.toMeasure) = 0 := by
    rw [integral_sub hi (integrable_const (1 : ℝ)), Scalar.offspring_integral_eq_one hc]
    simp
  have he : (∫ k : ℕ, ((k : ℝ) - 1)^2 ∂μ.toMeasure) =
      ∫ k : ℕ, ((k : ℝ)^2 - 1) ∂μ.toMeasure := by
    calc
      _ = ∫ k : ℕ, ((k : ℝ)^2 - 1) - 2 * ((k : ℝ) - 1) ∂μ.toMeasure := by
        apply integral_congr_ae
        exact Eventually.of_forall fun _ => by ring
      _ = _ := by
        have hint : Integrable (fun k : ℕ => 2 * ((k : ℝ) - 1)) μ.toMeasure :=
          (hi.sub (integrable_const (1 : ℝ))).const_mul 2
        rw [integral_sub hminus hint,
          integral_const_mul, hc', mul_zero, sub_zero]
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [he, integral_countable hminus]
  simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul, mul_comm]

private theorem enum_lattice_difference (d q L : ℕ) (hq : 0 < q) (hL : 0 < L)
    (hdq : d ∣ q - 1) (hdL : d ∣ L - 1) : (d : ℤ) ∣ -(L : ℤ) + q := by
  have he : -(L : ℤ) + q = ((q - 1 : ℕ) : ℤ) - ((L - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ L)]
    ring
  rw [he]
  exact dvd_sub (Int.natCast_dvd.mpr hdq) (Int.natCast_dvd.mpr hdL)

private theorem enum_forest_limit {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) {L : ℕ} (hL : 0 < L) (hdL : Scalar.latticeSpan μ ∣ L - 1) :
    Tendsto (fun q : ℕ => (q : ℝ) * B q * (forestWeight μ L q).toReal)
      (along fun q => Scalar.latticeSpan μ ∣ q - 1)
      (𝓝 (L * ((Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α 0))) := by
  let d := Scalar.latticeSpan μ
  let l := along fun q => d ∣ q - 1
  have hq : ∀ᶠ q : ℕ in l, 0 < q := (eventually_gt_atTop 0).filter_mono inf_le_left
  have hr : ∀ᶠ q in l, d ∣ q - 1 :=
    (eventually_principal.mpr fun _ hq => hq).filter_mono inf_le_right
  have harg : Tendsto (fun q : ℕ => -(L : ℝ) / B q) atTop (𝓝 0) :=
    (Scalar.tendsto_atTop h).const_div_atTop _
  have hc := (((Scalar.continuous_stableDensity h.alpha_mem).tendsto 0).comp
    harg).const_mul (d : ℝ)
  have he : Tendsto (fun q : ℕ => B q * walkProb μ q (-(L : ℤ)) -
      (d : ℝ) * Scalar.stableDensity α (-(L : ℝ) / B q)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Scalar.localLimit h (half_pos hε)
    filter_upwards [(eventually_ge_atTop N).filter_mono (show l ≤ atTop from inf_le_left), hq, hr]
      with q hNq hq' hqr
    have hb := hN q hNq (-(L : ℤ)) (enum_lattice_difference d q L hq' hL hqr hdL)
    simpa only [Real.dist_eq, sub_zero, Int.cast_neg, Int.cast_natCast] using
      hb.trans_lt (half_lt_self hε)
  have hw : Tendsto (fun q => B q * walkProb μ q (-(L : ℤ))) l
      (𝓝 ((d : ℝ) * Scalar.stableDensity α 0)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add (hc.mono_left inf_le_left)
  apply (hw.const_mul (L : ℝ)).congr'
  filter_upwards [hq] with q hq
  rw [mul_comm (q : ℝ) (B q), mul_assoc, Scalar.natCast_mul_forestWeight_toReal μ hL]
  ring

private theorem enum_root_size_limit {μ₀ μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal)
    (hsupport : ∀ L : ℕ, μ₀ L ≠ 0 → 0 < L ∧ Scalar.latticeSpan μ ∣ L - 1) :
    Tendsto (fun q : ℕ => (q : ℝ) * B q *
      (rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent (q + 1))).toReal)
      (along fun q => Scalar.latticeSpan μ ∣ q - 1)
      (𝓝 (rootMean μ₀ * ((Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α 0))) := by
  let l := along fun q => Scalar.latticeSpan μ ∣ q - 1
  let D := (Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α 0
  obtain ⟨C, hC, hbound⟩ := Scalar.forestWeight_toReal_le h
  have hb : Summable (fun L : ℕ => C * ((L : ℝ) * (μ₀ L).toReal)) := hmean.mul_left _
  have hpoint (L : ℕ) : Tendsto (fun q : ℕ => (μ₀ L).toReal *
      ((q : ℝ) * B q * (forestWeight μ L q).toReal)) l
      (𝓝 ((μ₀ L).toReal * (L * D))) := by
    by_cases hL : μ₀ L = 0
    · simpa [hL] using (tendsto_const_nhds (f := l) (x := (0 : ℝ)))
    · exact (enum_forest_limit h (hsupport L hL).1 (hsupport L hL).2).const_mul _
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
  have htarget : (∑' L : ℕ, (μ₀ L).toReal * (L * D)) = rootMean μ₀ * D := by
    rw [rootMean, ← tsum_mul_right]
    apply tsum_congr
    intro L
    ring
  rw [htarget] at hlim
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

private theorem enum_density_two_zero :
    Scalar.stableDensity 2 0 = 1 / (2 * Real.sqrt Real.pi) := by
  rw [Scalar.stableDensity_zero (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2)]
  rw [show 1 / (2 : ℝ) + 1 = 1 / 2 + 1 by ring,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 Real.pi_pos).ne']
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

private theorem enum_real_mass {A : Set ℕ} {b S R : ℝ} (hb : 0 < b) (hS : 0 < S)
    (hR : 0 < R) {μ₀ μ : PMF ℕ} (hμ₀ : ∀ k, (μ₀ k).toReal = enumRoot A b k / R)
    (hμ : ∀ k, (μ k).toReal = enumNode A b k / S) {n : ℕ} (hn : 2 ≤ n) :
    (rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n)).toReal * R *
      (S / b) ^ (n - 1) = ((degreeConstrained A n).ncard : ℝ) := by
  classical
  have hr (k : ℕ) (_ : k ≠ 0) : μ₀.toMeasure {k} =
      ENNReal.ofReal R⁻¹ * (enumWeight A k : ℝ≥0∞) * ENNReal.ofReal b ^ k := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← ENNReal.ofReal_toReal (μ₀.apply_ne_top k), hμ₀]
    by_cases hk : k ∈ A
    · simp only [enumWeight, enumRoot, hk, ite_true, ENNReal.coe_one, mul_one]
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), ENNReal.ofReal_pow hb.le]
    · simp [enumWeight, enumRoot, hk]
  have ho (k : ℕ) : μ.toMeasure {k} =
      ENNReal.ofReal S⁻¹ * ((k : ℝ≥0∞) + 1) * (enumWeight A (k + 1) : ℝ≥0∞) *
        ENNReal.ofReal b ^ k := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← ENNReal.ofReal_toReal (μ.apply_ne_top k), hμ]
    by_cases hk : k + 1 ∈ A
    · simp only [enumWeight, enumNode, hk, ite_true, ENNReal.coe_one, mul_one]
      rw [div_eq_inv_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (inv_nonneg.mpr hS.le), ENNReal.ofReal_pow hb.le,
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    · simp [enumWeight, enumNode, hk]
  rw [enum_mass_tilt μ₀.toMeasure μ.toMeasure (enumWeight A) _ _ _ hr ho hn, enum_partition_card]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le), ENNReal.toReal_ofReal (inv_nonneg.mpr hS.le),
    ENNReal.toReal_ofReal hb.le]
  have he : S⁻¹ ^ (n - 1) * b ^ (n - 1) * (S / b) ^ (n - 1) = 1 := by
    rw [← mul_pow, ← mul_pow, show S⁻¹ * b * (S / b) = 1 by field_simp, one_pow]
  calc
    _ = (R⁻¹ * R) * (S⁻¹ ^ (n - 1) * b ^ (n - 1) * (S / b) ^ (n - 1)) *
        ((degreeConstrained A n).ncard : ℝ) := by ring
    _ = _ := by rw [he, inv_mul_cancel₀ hR.ne', mul_one, one_mul]

private theorem enum_shift_ratio :
    Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn0]

private theorem enum_rpow_scale {q n : ℕ} (hq : 0 < q) :
    ((q : ℝ) / n) ^ (3 / 2 : ℝ) =
      (q : ℝ) * Real.sqrt q * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  have he : (q : ℝ) * Real.sqrt q = (q : ℝ) ^ (3 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr hq)]
    norm_num
  rw [he, Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

/-! ## Enumeration asymptotics -/

open Classical in
/-- Theorem 1.4, assuming the sizes admitting a noncrossing tree with degrees in `A` are unbounded. -/
theorem theorem1_4 {A : Set ℕ} (h0 : 0 ∉ A) {b : ℝ} (hb : 0 < b)
    (hroot : HasSum
      (fun k : ℕ => if k + 1 ∈ A then ((k : ℝ) + 1) * ((k : ℝ) - 1) * b ^ k else 0) 0)
    (hsizes : (along fun n => (degreeConstrained A n).Nonempty).NeBot) :
    Tendsto (fun n : ℕ => ((degreeConstrained A n).ncard : ℝ) /
        (enumConst A b * (sumPred A (fun k => ((k : ℝ) + 1) * b ^ ((k : ℤ) - 1))) ^ (n - 1) *
          (n : ℝ) ^ (-(3 / 2) : ℝ)))
      (along fun n => (degreeConstrained A n).Nonempty) (𝓝 1) := by
  have h1 : 1 ∈ A := by
    by_contra h
    exact hsizes.ne (enum_empty_filter h)
  obtain ⟨j, hj, hjA⟩ := enum_has_large h1 hroot
  have hA1 : A ≠ {1} := fun he => by
    have hh : j + 1 = 1 := Set.mem_singleton_iff.mp (he ▸ hjA)
    omega
  have hA12 : A ≠ {1, 2} := fun he => by
    have hh : j + 1 = 1 ∨ j + 1 = 2 := by
      exact Set.mem_insert_iff.mp (he ▸ hjA)
    omega
  obtain ⟨b', _, hb'1, hb'⟩ := theorem1_4_root h0 h1 hA1 hA12
  have hb1 : b < 1 := (hb' b hb).mp hroot ▸ hb'1
  let S := ∑' k, enumNode A b k
  let R := ∑' k, enumRoot A b k
  have hn0 : Summable (enumNode A b) := by simpa using enumNode_moment A hb.le hb1 0
  have hr0 : Summable (enumRoot A b) := by simpa using enumRoot_moment A hb.le hb1 0
  have hnn (k : ℕ) : 0 ≤ enumNode A b k := by unfold enumNode; split_ifs <;> positivity
  have hrn (k : ℕ) : 0 ≤ enumRoot A b k := by unfold enumRoot; split_ifs <;> positivity
  have hS : 0 < S := hn0.tsum_pos hnn 0 (by simp [enumNode, h1])
  have hR : 0 < R := hr0.tsum_pos hrn 1 (by simpa [enumRoot, h1] using hb)
  obtain ⟨μ, hμ⟩ := enum_normalized_pmf hnn hn0 hS
  obtain ⟨μ₀, hμ₀⟩ := enum_normalized_pmf hrn hr0 hR
  have hc := enum_node_critical hroot hb.le hb1 hS hμ
  have hsupp := enum_node_support hb hS hμ
  have hμzero : μ 0 ≠ 0 := (hsupp 0).mpr h1
  have hne : μ 1 ≠ 1 := by
    intro he
    have hh : (0 : ℕ) ∈ μ.support := PMF.mem_support_iff _ _ |>.mpr hμzero
    rw [(μ.apply_eq_one_iff 1).mp he] at hh
    simp at hh
  have hsq : Summable fun k : ℕ => (k : ℝ)^2 * (μ k).toReal := by
    simp_rw [hμ, ← mul_div_assoc]
    exact (enumNode_moment A hb.le hb1 2).div_const _
  have hfinite := enum_pmf_memLp hsq
  let V := ∫ z : ℤ, (z : ℝ)^2 ∂stepLaw μ
  have hV : 0 < V := Scalar.step_secondMoment_pos hc hne hfinite
  let H := Real.sqrt V / Real.sqrt 2
  have hstable : StableDomain μ 2 (fun n : ℕ => H * Real.sqrt n) :=
    Scalar.stableDomain_of_finiteVariance hc hne hfinite
  have hspan := enum_latticeSpan h0 hsupp hμzero
  have hdiv (k : ℕ) (hk : k ∈ A) : Scalar.latticeSpan μ ∣ k - 1 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 from fun e => h0 (e ▸ hk))
    simpa using Int.natCast_dvd.mp (Scalar.latticeSpan_dvd_of_ne_zero hc hne ((hsupp i).mpr hk))
  have hrootSupport (k : ℕ) (hk : μ₀ k ≠ 0) : 0 < k ∧ Scalar.latticeSpan μ ∣ k - 1 := by
    have ht := ENNReal.toReal_ne_zero.mpr ⟨hk, μ₀.apply_ne_top k⟩
    rw [hμ₀] at ht
    have hk' : k ∈ A := by
      by_contra hno
      simp [enumRoot, hno] at ht
    exact ⟨Nat.pos_of_ne_zero (fun e => h0 (e ▸ hk')), hdiv k hk'⟩
  have hmean : Summable fun k : ℕ => (k : ℝ) * (μ₀ k).toReal := by
    simp_rw [hμ₀, ← mul_div_assoc]
    simpa using (enumRoot_moment A hb.le hb1 1).div_const R
  let M := sumPred A (fun k => ((k : ℝ) + 1) * b ^ (k + 1))
  have hRM : rootMean μ₀ = M / R := by
    rw [rootMean]
    simp_rw [hμ₀, ← mul_div_assoc]
    rw [tsum_div_const]
    congr 1
    have hr1 : Summable fun k : ℕ => (k : ℝ) * enumRoot A b k := by
      simpa using enumRoot_moment A hb.le hb1 1
    rw [hr1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    unfold M sumPred
    apply tsum_congr
    intro k
    simp only [enumRoot, Nat.cast_add, Nat.cast_one, mul_ite, mul_zero]
  have hrootPos : 0 < rootMean μ₀ := hmean.tsum_pos (fun _ => by positivity) 1 (by
    simp only [hμ₀, enumRoot, h1, ite_true, pow_one, Nat.cast_one, one_mul]
    exact div_pos hb hR)
  have hS' : sumPred A (fun k => ((k : ℝ) + 1) * b ^ k) = S := rfl
  have hV' : sumPred A (fun k => ((k : ℝ) + 1) * ((k : ℝ)^2 - 1) * b ^ k) = V * S := by
    dsimp only [V]
    rw [enum_variance hc hfinite]
    simp_rw [hμ, ← mul_div_assoc]
    rw [tsum_div_const, div_mul_cancel₀ _ hS.ne']
    unfold sumPred
    apply tsum_congr
    intro k
    unfold enumNode
    split_ifs <;> ring
  have hbase : sumPred A (fun k => ((k : ℝ) + 1) * b ^ ((k : ℤ) - 1)) = S / b := by
    dsimp only [S, sumPred]
    rw [← tsum_div_const]
    apply tsum_congr
    intro k
    rw [zpow_sub₀ hb.ne', zpow_natCast, zpow_one]
    unfold enumNode
    split_ifs <;> ring
  let L := rootMean μ₀ * ((Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity 2 0)
  have hL : 0 < L := mul_pos hrootPos (mul_pos
    (Nat.cast_pos.mpr (Scalar.latticeSpan_pos hc hne)) (Scalar.stableDensity_zero_pos (by norm_num)))
  have hconstant : H * enumConst A b = R * L := by
    unfold enumConst
    rw [hS', hV', ← hspan]
    change H * (↑(Scalar.latticeSpan μ) * √(S / (2 * Real.pi * (V * S))) * M) = R * L
    rw [show S / (2 * Real.pi * (V * S)) = 1 / (2 * Real.pi * V) by
      field_simp [Real.pi_ne_zero, hV.ne', hS.ne']]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [H, L]
    rw [hRM, enum_density_two_zero]
    have hs2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr hV).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hR.ne']
    rw [hs2]
    ring
  let F := along fun n => (degreeConstrained A n).Nonempty
  have hlarge : ∀ᶠ n in F, 2 ≤ n := (eventually_ge_atTop 2).filter_mono inf_le_left
  have hadm : ∀ᶠ n in F, (degreeConstrained A n).Nonempty :=
    (eventually_principal.mpr fun _ h => h).filter_mono inf_le_right
  have hshift : Tendsto (fun n : ℕ => n - 1) F
      (along fun q => Scalar.latticeSpan μ ∣ q - 1) := by
    refine tendsto_inf.mpr ⟨(tendsto_sub_atTop_nat 1).mono_left inf_le_left, tendsto_principal.mpr ?_⟩
    filter_upwards [hlarge, hadm] with n hn h
    rw [Nat.sub_sub]
    exact enum_size_residue hn hdiv h
  have hprob := (enum_root_size_limit hstable hmean hrootSupport).comp hshift
  change Tendsto _ F (𝓝 L) at hprob
  have hratio := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).tendsto 1).comp
    (enum_shift_ratio.mono_left (show F ≤ atTop from inf_le_left))
  rw [Real.one_rpow] at hratio
  have hlim := hprob.div (hratio.const_mul L) (by simpa using hL.ne')
  simp only [mul_one, div_self hL.ne'] at hlim
  rw [hbase]
  apply hlim.congr'
  filter_upwards [hlarge] with n hn
  let q := n - 1
  have hq : 0 < q := by dsimp [q]; omega
  have hqn : q + 1 = n := by dsimp [q]; omega
  let P := (rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent n)).toReal
  change ((q : ℝ) * (H * Real.sqrt q) *
      (rootModifiedLaw μ₀.toMeasure μ.toMeasure (sizeEvent (q + 1))).toReal) /
      (L * ((q : ℝ) / n) ^ (3 / 2 : ℝ)) = _
  rw [hqn, enum_rpow_scale hq, ← enum_real_mass hb hS hR hμ₀ hμ hn]
  change ((q : ℝ) * (H * Real.sqrt q) * P) /
      (L * ((q : ℝ) * Real.sqrt q * (n : ℝ) ^ (-(3 / 2) : ℝ))) =
      P * R * (S / b)^q / (enumConst A b * (S / b)^q * (n : ℝ) ^ (-(3 / 2) : ℝ))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : enumConst A b ≠ 0 := by
    intro he
    rw [he, mul_zero] at hconstant
    exact (mul_pos hR hL).ne' hconstant.symm
  field_simp [hK, hL.ne', (Nat.cast_pos.mpr hq : 0 < (q : ℝ)).ne',
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne', (div_pos hS hb).ne',
    (Real.rpow_pos_of_pos hn' _).ne']
  linear_combination P * hconstant

end

end TriangulatingStableLaminations.Proofs
