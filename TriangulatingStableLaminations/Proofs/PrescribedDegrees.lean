/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import TriangulatingStableLaminations.Proofs.PermutedPath
public import TriangulatingStableLaminations.Proofs.PrescribedDegreesAuxShape
public import BGW.ContinuumTrees.BrownianD
import TriangulatingStableLaminations.Proofs.ContinuousInvariance
import TriangulatingStableLaminations.Proofs.PermutedBridge
import TriangulatingStableLaminations.Proofs.PrescribedDegreesHeight
import BGW.Tree.ForestCycle
import BGW.Tree.DegreeCount
import BGW.Skorokhod.VervaatStep
import BGW.StableTrees.StableBridgeMinimum
import BGW.StableTrees.BrownianIdentification
import BGW.StableTrees.VervaatIto
import BGW.Probability.WeakConvergence

/-!
# Proofs: Corollary 4.3

Conditionally on the root degree, the shape has the uniform forest-code law.
Inserting the root at a good rotation index changes the rescaled bridge by at most
two maximal increments. Its Vervaat transform is the rooted walk. The maximum-degree
bound gives convergence for arbitrary sequences of allowed root degrees, which
allows averaging over the root-degree distribution.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

noncomputable section

private theorem prescribed_p_zero_pos {d : ℕ → ℕ →₀ ℕ} {N : ℕ → ℕ}
    {p : ℕ → ℝ} (hp : ∀ i, Tendsto (fun n => (d n i : ℝ) / N n) atTop (𝓝 (p i)))
    (hsum : HasSum p 1) (hmean : HasSum (fun i : ℕ => (i : ℝ) * p i) 1)
    {v : ℝ} (hv : 0 < v) (hvar : HasSum (fun i : ℕ => (i : ℝ) ^ 2 * p i) (v + 1)) :
    0 < p 0 := by
  have hp_nonneg (i : ℕ) : 0 ≤ p i :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hp i) fun n => by positivity
  by_contra! hzero
  have hzero' : p 0 = 0 := le_antisymm hzero (hp_nonneg 0)
  have hnonneg (i : ℕ) : 0 ≤ (i : ℝ) * p i - p i := by
    cases i with
    | zero => simp [hzero']
    | succ i =>
      have hi : (1 : ℝ) ≤ (i.succ : ℝ) := by exact_mod_cast Nat.succ_pos i
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (hp_nonneg i.succ)]
  have heq : (fun i : ℕ => (i : ℝ) * p i - p i) = 0 :=
    (hasSum_zero_iff_of_nonneg hnonneg).mp (by simpa only [sub_self] using hmean.sub hsum)
  have hsupport (i : ℕ) (hi : i ≠ 1) : p i = 0 := by
    have hc : (i : ℝ) - 1 ≠ 0 := by
      intro he
      apply hi
      exact_mod_cast sub_eq_zero.mp he
    have hprod : ((i : ℝ) - 1) * p i = 0 := by
      rw [sub_mul, one_mul]
      exact congrFun heq i
    exact (mul_eq_zero.mp hprod).resolve_left hc
  have hsame : (fun i : ℕ => (i : ℝ) ^ 2 * p i) = p := by
    funext i
    by_cases hi : i = 1
    · simp [hi]
    · simp [hsupport i hi]
  rw [hsame] at hvar
  linarith [hvar.unique hsum]

private theorem prescribed_secondMoment_bound (d : ℕ → ℕ →₀ ℕ) (N : ℕ → ℕ)
    (hpos : ∀ n, 0 < N n) {v : ℝ}
    (hvarlim : Tendsto (fun n => (d n).sum (fun i m => (i : ℝ) ^ 2 * ((m : ℝ) / N n)) - 1)
      atTop (𝓝 v)) :
    ∃ C : ℝ, ∀ n, (d n).sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C * N n := by
  let M (n : ℕ) := (d n).sum (fun i m => (i : ℝ) ^ 2 * ((m : ℝ) / N n))
  have hM : Tendsto M atTop (𝓝 (v + 1)) := by
    simpa only [sub_add_cancel] using hvarlim.add_const 1
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto M hM).bddAbove
  refine ⟨C, fun n => (div_le_iff₀ (Nat.cast_pos.mpr (hpos n))).mp ?_⟩
  have hn : M n ≤ C := hC (mem_range_self n)
  simpa only [M, Finsupp.sum, Finset.sum_div, mul_div_assoc] using hn

private theorem prescribed_size_pos {d : ℕ → ℕ →₀ ℕ} {N : ℕ → ℕ}
    (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m) (n : ℕ) : 0 < N n := by
  rw [htree n]
  omega

private def prescribedLaw (d : ℕ → ℕ →₀ ℕ) (N : ℕ → ℕ)
    (hsize : ∀ n, N n = (d n).sum fun _ m => m)
    (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m)
    (n : ℕ) : ProbabilityMeasure (NoncrossingTree (N n)) :=
  ⟨uniformOn (prescribedDegrees (d n) (N n)),
    isProbabilityMeasure_uniformOn (Set.toFinite _)
      (PrescribedDegrees.prescribedDegrees_nonempty _ _ (hsize n) (htree n))⟩

/-- For Corollary 4.3, the excursion limit for the walks and the given height estimate imply
convergence of the noncrossing trees. -/
private theorem corollary4_3_of_walk
    (hheight : (d : ℕ → ℕ →₀ ℕ) → (N : ℕ → ℕ) →
      (hsize : ∀ n, N n = (d n).sum fun _ m => m) →
      (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m) → (hN : Tendsto N atTop atTop) →
      {p₀ : ℝ} → (hp₀ : 0 < p₀) → (hp : Tendsto (fun n => (d n 0 : ℝ) / N n) atTop (𝓝 p₀)) →
      {C : ℝ} → (hC : ∀ n, (d n).sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C * N n) →
      {ε : ℝ} → (hε : 0 < ε) →
      Tendsto (fun n => (uniformOn (prescribedDegrees (d n) (N n))).real
        {θ | ε < ((treeShape θ).treeHeight : ℝ) / N n}) atTop (𝓝 0))
    (d : ℕ → ℕ →₀ ℕ) (N : ℕ → ℕ) (hsize : ∀ n, N n = (d n).sum fun _ m => m)
    (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m) (hN : Tendsto N atTop atTop)
    {p : ℕ → ℝ} (hp : ∀ i, Tendsto (fun n => (d n i : ℝ) / N n) atTop (𝓝 (p i)))
    (hsum : HasSum p 1) (hmean : HasSum (fun i : ℕ => (i : ℝ) * p i) 1) {v : ℝ} (hv : 0 < v)
    (hvar : HasSum (fun i : ℕ => (i : ℝ) ^ 2 * p i) (v + 1))
    (hvarlim : Tendsto (fun n => (d n).sum (fun i m => (i : ℝ) ^ 2 * ((m : ℝ) / N n)) - 1)
      atTop (𝓝 v))
    (hwalk : ConvergesInLaw (fun n => (uniformOn (prescribedDegrees (d n) (N n))).map
      (fun θ => stepPath (treeShape θ).increments (√((N n : ℝ) * v / 2)))) atTop
      (levyExcLaw 2 : Measure (D 1 ℝ))) :
    ConvergesInLaw
      (fun n => (uniformOn (prescribedDegrees (d n) (N n))).map noncrossingTreeCompacts)
      atTop (uniformTriangulationLaw 2) := by
  have hpos := prescribed_size_pos htree
  let P := prescribedLaw d N hsize htree
  have hB (n : ℕ) : 0 < √((N n : ℝ) * v / 2) :=
    Real.sqrt_pos.2 (div_pos (mul_pos (Nat.cast_pos.mpr (hpos n)) hv) (by norm_num))
  have hW : Tendsto (fun n => (P n).map (fun θ =>
      stepPath (shape (hpos n) θ).increments (√((N n : ℝ) * v / 2)))) atTop
      (𝓝 (levyExcLaw 2)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    change Tendsto (fun n => ∫ x, f x ∂((uniformOn (prescribedDegrees (d n) (N n))).map
      (fun θ => stepPath (shape (hpos n) θ).increments (√((N n : ℝ) * v / 2))))) atTop _
    simpa only [treeShape] using hwalk f
  obtain ⟨C, hC⟩ := prescribed_secondMoment_bound d N hpos hvarlim
  have hp₀ := prescribed_p_zero_pos hp hsum hmean hv hvar
  have hH (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n =>
      (P n : Measure (NoncrossingTree (N n))).real
        {θ | ε < ((shape (hpos n) θ).treeHeight : ℝ) / N n}) atTop (𝓝 0) :=
    hheight d N hsize htree hN hp₀ (hp 0) hC hε
  have hlim := brownian_of_walk_height hpos P _ hB hW hH
  rw [show uniformTriangulationLaw 2 = (brownianTriangulationLaw :
    Measure (NonemptyCompacts ClosedDisk)) by simp [uniformTriangulationLaw]]
  intro f
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f

private theorem prescribed_normalizer_atTop {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {v : ℝ} (hv : 0 < v) :
    Tendsto (fun n => √((N n : ℝ) * v)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN).atTop_mul_const hv)

private theorem prescribed_normalized_bound {d : ℕ → ℕ →₀ ℕ} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop)
    (hmax : Tendsto (fun n => (((d n).support.sup id : ℕ) : ℝ) / √(N n)) atTop (𝓝 0))
    {v : ℝ} :
    Tendsto (fun n => ((((d n).support.sup id : ℕ) : ℝ) + 1) / √((N n : ℝ) * v)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => (√(N n) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN))
  have h := (hmax.add hinv).div_const (√v)
  simpa only [zero_add, zero_div, Real.sqrt_mul (Nat.cast_nonneg _), add_div, div_mul_eq_div_div,
    one_div] using h

private theorem sum_map_div {α : Type*} (l : List α) (f : α → ℝ) (b : ℝ) :
    (l.map (fun x => f x / b)).sum = (l.map f).sum / b := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

private theorem prescribed_increments_cons (t : PlaneTree) :
    t.increments = ((t.rootDegree : ℤ) - 1) :: t.increments.tail := by
  cases t with
  | node ts => simp

/-- Deleting the root of any sequence of trees with the prescribed degree counts gives vectors
that satisfy the permutation bridge hypotheses. The root degrees may vary with the index. -/
private theorem tendsto_permutedPathLaw_forest
    (hbridge : {m : ℕ → ℕ} → (hm : Tendsto m atTop atTop) →
      (a : (n : ℕ) → Fin (m n) → ℝ) →
      (hsum : Tendsto (fun n => ∑ i, a n i) atTop (𝓝 0)) →
      (hsq : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 1)) →
      (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε) →
      ConvergesInLaw (fun n => permutedPathLaw (a n)) atTop
        (BGW.ContinuumTrees.BrownianD.bridgeD 1 : Measure (D 1 ℝ)))
    {d : ℕ → ℕ →₀ ℕ} {N : ℕ → ℕ} (t : ℕ → PlaneTree) (ht : ∀ n, (t n).size = N n)
    (hd : ∀ n i, (t n).degrees.count i = d n i) (hN : Tendsto N atTop atTop)
    (hmax : Tendsto (fun n => (((d n).support.sup id : ℕ) : ℝ) / √(N n)) atTop (𝓝 0))
    {v : ℝ} (hv : 0 < v)
    (hvarlim : Tendsto (fun n => (d n).sum (fun i m => (i : ℝ) ^ 2 * ((m : ℝ) / N n)) - 1)
      atTop (𝓝 v)) :
    ConvergesInLaw (fun n => permutedPathLaw (fun i : Fin (t n).increments.tail.length =>
      ((t n).increments.tail.get i : ℝ) / √((N n : ℝ) * v))) atTop
      (BGW.ContinuumTrees.BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
  let m n := (t n).increments.tail.length
  let B n := √((N n : ℝ) * v)
  let r (n : ℕ) : ℤ := ((t n).rootDegree : ℤ) - 1
  let a (n : ℕ) (i : Fin (m n)) := ((t n).increments.tail.get i : ℝ) / B n
  have hcons n : (t n).increments = r n :: (t n).increments.tail :=
    prescribed_increments_cons (t n)
  have hpos n : 0 < B n := Real.sqrt_pos.2 (mul_pos
    (Nat.cast_pos.mpr (ht n ▸ (t n).size_pos)) hv)
  have hB := prescribed_normalizer_atTop hN hv
  have hrecip : Tendsto (fun n => (B n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hB
  have hbound := prescribed_normalized_bound (v := v) hN hmax
  have hstep {n : ℕ} {z : ℤ} (hz : z ∈ (t n).increments) :
      |(z : ℝ) / B n| ≤ ((((d n).support.sup id : ℕ) : ℝ) + 1) / B n := by
    rw [abs_div, abs_of_pos (hpos n)]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast PrescribedDegrees.abs_increment_le (hd n) hz) (hpos n).le
  have hr : Tendsto (fun n => (r n : ℝ) / B n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero (fun n => abs_nonneg _) (fun n => hstep (by rw [hcons n]; simp)) hbound
  refine hbridge (m := m) ?_ a ?_ ?_ ?_
  · apply tendsto_atTop.2
    intro k
    filter_upwards [hN.eventually_ge_atTop (k + 1)] with n hn
    have hl := congrArg List.length (hcons n)
    simp only [PlaneTree.length_increments, ht, List.length_cons] at hl
    have : m n + 1 = N n := hl.symm
    omega
  · have hs n : (∑ i, a n i) = -(B n)⁻¹ - (r n : ℝ) / B n := by
      have hh := PlaneTree.sum_increments (t n)
      conv at hh => lhs; rw [hcons n, List.sum_cons]
      rw [← List.sum_ofFn]
      change (List.ofFn ((fun z : ℤ => (z : ℝ) / B n) ∘ (t n).increments.tail.get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get, sum_map_div, ← Int.cast_list_sum]
      have hreal : ((r n : ℝ) + ((t n).increments.tail.sum : ℝ)) = -1 := by exact_mod_cast hh
      rw [show ((t n).increments.tail.sum : ℝ) = -1 - (r n : ℝ) by linarith,
        sub_div, neg_div, one_div]
    simpa only [hs, neg_zero, sub_zero] using hrecip.neg.sub hr
  · have hNinv : Tendsto (fun n => (2 : ℝ) / N n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)).const_mul 2
    have htotal : Tendsto (fun n =>
        ((t n).increments.map (fun x : ℤ => (x : ℝ) ^ 2)).sum / N n / v) atTop (𝓝 1) := by
      have h := (hvarlim.add hNinv).div_const v
      apply (show Tendsto _ atTop (𝓝 (1 : ℝ)) by
        simpa only [add_zero, div_self hv.ne'] using h).congr'
      filter_upwards with n
      rw [← ht n, PrescribedDegrees.sum_sq_increments_div_size (t n) (hd n), ht n]
    have he n : (∑ i, a n i ^ 2) =
        ((t n).increments.map (fun x : ℤ => (x : ℝ) ^ 2)).sum / N n / v -
          ((r n : ℝ) / B n) ^ 2 := by
      rw [← List.sum_ofFn]
      change (List.ofFn ((fun z : ℤ => ((z : ℝ) / B n) ^ 2) ∘ (t n).increments.tail.get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get]
      simp only [div_pow]
      rw [sum_map_div]
      have hsq : B n ^ 2 = (N n : ℝ) * v :=
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hv.le)
      conv_rhs => rw [hcons n, List.map_cons, List.sum_cons]
      rw [hsq, ← div_mul_eq_div_div, add_div, add_sub_cancel_left]
    simpa only [he, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using htotal.sub (hr.pow 2)
  · intro ε hε
    filter_upwards [hbound.eventually_lt_const hε] with n hn i
    exact (hstep (List.mem_of_mem_tail (List.get_mem _ i))).trans hn.le

private theorem sum_take_insert (x : List ℤ) (r : ℤ) {i : ℕ} (hi : i ≤ x.length) (j : ℕ) :
    ((x.insertIdx i r).take j).sum =
      if j ≤ i then (x.take j).sum else r + (x.take (j - 1)).sum := by
  induction i generalizing x j with
  | zero =>
    cases j <;> simp
  | succ i ih =>
    cases x with
    | nil => simp at hi
    | cons a xs =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hi
        simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.sum_cons,
          Nat.succ_le_succ_iff, Nat.add_sub_cancel]
        rw [ih xs hi j]
        split_ifs with hj
        · rfl
        · have hjpos : 0 < j := by omega
          cases j with
          | zero => omega
          | succ j => simp only [Nat.add_sub_cancel, List.take_succ_cons, List.sum_cons]; ring

private theorem abs_sub_sum_take_le {x : List ℤ} {B C : ℝ} {a b : ℕ}
    (hab : a ≤ b) (hba : b ≤ a + 1) (hb : b ≤ x.length) (hC : 0 ≤ C)
    (hx : ∀ z ∈ x, |(z : ℝ) / B| ≤ C) :
    |((x.take b).sum : ℝ) / B - ((x.take a).sum : ℝ) / B| ≤ C := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa using hC
  have he : b = a + 1 := by omega
  subst b
  rw [List.sum_take_succ _ _ (by omega), Int.cast_add, add_div, add_sub_cancel_left]
  exact hx _ (List.getElem_mem _)

private theorem dist_stepPath_insert_le {x : List ℤ} {r : ℤ} {i : ℕ}
    (hi : i ≤ x.length) {B C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ z ∈ x, |(z : ℝ) / B| ≤ C) (hr : |(r : ℝ) / B| ≤ C) :
    dist (stepPath (x.insertIdx i r) B) (stepPath x B) ≤ 2 * C := by
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun t => ?_)
  let a := ⌊(x.length : ℝ) * (t : ℝ)⌋₊
  let b := ⌊((x.length : ℝ) + 1) * (t : ℝ)⌋₊
  have hnonneg : 0 ≤ (x.length : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have hab : a ≤ b := Nat.floor_mono (by nlinarith [t.2.1])
  have hba : b ≤ a + 1 := by
    rw [← Nat.floor_add_one hnonneg]
    exact Nat.floor_mono (by nlinarith [t.2.2])
  have ha : a ≤ x.length := Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2)
  change |(((x.insertIdx i r).take
    ⌊((x.insertIdx i r).length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) / B -
      ((x.take a).sum : ℝ) / B| ≤ 2 * C
  rw [List.length_insertIdx_of_le_length hi, Nat.cast_add, Nat.cast_one]
  change |(((x.insertIdx i r).take b).sum : ℝ) / B - ((x.take a).sum : ℝ) / B| ≤ 2 * C
  rw [sum_take_insert x r hi]
  split_ifs with hib
  · exact (abs_sub_sum_take_le hab hba (hib.trans hi) hC hx).trans (by linarith)
  · rw [Int.cast_add, add_div, add_sub_assoc]
    have hdiff : |((x.take (b - 1)).sum : ℝ) / B - ((x.take a).sum : ℝ) / B| ≤ C := by
      rw [abs_sub_comm]
      exact abs_sub_sum_take_le (by omega) (by omega) ha hC hx
    exact (abs_add_le ..).trans (by linarith)

private theorem insertIdx_eq_split (x : List ℤ) (r : ℤ) {i : ℕ} (hi : i ≤ x.length) :
    x.insertIdx i r = x.take i ++ r :: x.drop i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    cases x with
    | nil => simp at hi
    | cons a xs => simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append, List.cons.injEq, true_and]; exact ih xs (by simpa using hi)

/-- Inserting the root increment at a good forest index recovers the rooted excursion under
the ordinary Vervaat map. -/
theorem vervaatD_insert_root {x : List ℤ} {k i : ℕ} (hi : i ≤ x.length)
    (hk : 1 ≤ k) (hrot : IsForestCode k (x.rotate i)) {B : ℝ} (hB : 0 < B) :
    vervaatD (stepPath (x.insertIdx i ((k : ℤ) - 1)) B) =
      stepPath (((k : ℤ) - 1) :: x.rotate i) B := by
  let r : ℤ := (k : ℤ) - 1
  let y := x.insertIdx i r
  have hy : y.rotate i = r :: x.rotate i := by
    have hlen : (x.take i).length = i := by simp [Nat.min_eq_left hi]
    rw [show y = x.take i ++ r :: x.drop i from insertIdx_eq_split x r hi,
      List.rotate_eq_drop_append_take hi]
    simpa only [hlen, List.cons_append] using
      List.rotate_append_length_eq (x.take i) (r :: x.drop i)
  have he := (isForestCode_iff_isTreeExcursion_cons hk _).mp hrot
  have hex : IsTreeExcursion (y.rotate i) := hy ▸ he
  have hsum : y.sum = -1 := ((List.rotate_perm y i).sum_eq.symm.trans hex.2.1)
  have hyb : y ∈ bridgeWords y.length :=
    ⟨rfl, fun a ha => hex.1 a (List.mem_rotate.mpr ha), hsum⟩
  have hlen : 0 < y.length := by simp [y, List.length_insertIdx_of_le_length hi]
  have hil : i < y.length := by simpa [y, List.length_insertIdx_of_le_length hi] using hi
  rw [vervaatD_stepPath ⟨y.length, hlen, le_rfl, by rw [List.take_length, hsum]; norm_num⟩ hB]
  have heq : vervaatIndex y % y.length = i := by
    apply (exists_unique_rotate_isTreeExcursion hyb).unique
    · exact ⟨Nat.mod_lt _ hlen, by simpa only [List.rotate_mod] using
        isTreeExcursion_rotate_vervaatIndex hyb⟩
    · exact ⟨hil, hex⟩
  rw [← List.rotate_mod y (vervaatIndex y), heq, hy]

private def scalePath (c : ℝ) (f : D 1 ℝ) : D 1 ℝ :=
  ⟨fun t => c * f t, (isCadlag f).continuous_comp (continuous_const.mul continuous_id)⟩

private theorem scalePath_apply (c : ℝ) (f : D 1 ℝ) (t : unitInterval) :
    scalePath c f t = c * f t := rfl

private theorem continuous_scalePath (c : ℝ) : Continuous (scalePath c) := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  obtain ⟨σ, hσ, he⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id (x := 𝓝 f))
  apply tendsto_iff_exists_timeChange.mpr
  refine ⟨σ, hσ, ?_⟩
  have h := he.const_mul |c|
  simp only [mul_zero] at h
  refine squeeze_zero (fun g => ?_) (fun g => ?_) h
  · exact le_ciSup_of_le (bddAbove_comp_dist zero_le_one _ _ (σ g)) 0 dist_nonneg
  · apply ciSup_le
    intro t
    rw [scalePath_apply, scalePath_apply, Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_comp_dist zero_le_one g f (σ g)) t) (abs_nonneg _)

private theorem map_scalePath_bridge :
    (BGW.ContinuumTrees.BrownianD.bridgeD 1).map (scalePath (√2)) =
      BGW.StableTrees.stableBridgeLaw 2 := by
  rw [BGW.StableTrees.BrownianIdentification.stableBridgeLaw_two]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (scalePath (√2)) (Measure.map
    (fun g : C(unitInterval, ℝ) => ofContinuous (T := 1) (((1 : ℝ≥0) : ℝ) • g)) _) =
    Measure.map (fun g : C(unitInterval, ℝ) =>
      ofContinuous (T := 1) ((NNReal.sqrt 2 : ℝ≥0) • g)) _
  have hm : Measurable (fun g : C(unitInterval, ℝ) =>
      ofContinuous (T := 1) (((1 : ℝ≥0) : ℝ) • g)) :=
    BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
      (continuous_id.const_smul (((1 : ℝ≥0) : ℝ))).measurable
  rw [Measure.map_map (continuous_scalePath _).measurable hm]
  congr 1
  funext g
  apply BGW.Skorokhod.ext
  intro t
  change √2 * ((((1 : ℝ≥0) : ℝ)) * g t) = ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * g t
  simp [Real.coe_sqrt]

/-- A coupling of forest permutations with their good indices transfers the bridge limit to
the excursion limit of the rooted walks. -/
private theorem tendsto_rootedStepPath_of_forest_coupling
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)]
    (P : (n : ℕ) → ProbabilityMeasure (Ω n)) (x : (n : ℕ) → Ω n → List ℤ)
    (i : (n : ℕ) → Ω n → ℕ) (k : ℕ → ℕ) (B C : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (hC : ∀ n, 0 ≤ C n) (hC0 : Tendsto C atTop (𝓝 0))
    (hk : ∀ n, 1 ≤ k n) (hi : ∀ n ω, i n ω ≤ (x n ω).length)
    (hrot : ∀ n ω, IsForestCode (k n) ((x n ω).rotate (i n ω)))
    (hx : ∀ n ω z, z ∈ x n ω → |(z : ℝ) / B n| ≤ C n)
    (hr : ∀ n, |((k n : ℝ) - 1) / B n| ≤ C n)
    (hbridge : Tendsto (fun n => (P n).map (fun ω => stepPath (x n ω) (B n))) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1))) :
    Tendsto (fun n => (P n).map (fun ω =>
      stepPath (((k n : ℤ) - 1) :: (x n ω).rotate (i n ω)) (B n / √2))) atTop
      (𝓝 (levyExcLaw 2)) := by
  let X n (ω : Ω n) := stepPath (x n ω) (B n)
  let Y n (ω : Ω n) := stepPath ((x n ω).insertIdx (i n ω) ((k n : ℤ) - 1)) (B n)
  have hY : Tendsto (fun n => (P n).map (Y n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
    refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P
      (fun _ => Measurable.of_discrete) (fun _ => Measurable.of_discrete) ?_ hbridge
    intro ε hε
    have hc : Tendsto (fun n => 2 * C n) atTop (𝓝 0) := by simpa using hC0.const_mul 2
    apply tendsto_const_nhds.congr'
    filter_upwards [hc.eventually_lt_const hε] with n hn
    have hempty : {ω | ε < dist (Y n ω) (X n ω)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω how
      have h := dist_stepPath_insert_le (hi n ω) (hC n) (hx n ω)
        (show |((((k n : ℤ) - 1 : ℤ) : ℝ)) / B n| ≤ C n by exact_mod_cast hr n)
      exact (not_lt_of_ge (h.trans hn.le)) how
    rw [hempty, measureReal_empty]
  let S := scalePath (√2)
  have hS : Continuous S := continuous_scalePath _
  have hscaled : Tendsto (fun n => ((P n).map (Y n)).map S) atTop
      (𝓝 (stableBridgeLaw 2)) := by
    rw [← map_scalePath_bridge]
    exact ((ProbabilityMeasure.continuous_map hS).tendsto _).comp hY
  have htwo : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hlim := BGW.Probability.tendsto_map_of_ae_continuousAt hscaled
    (fun _ => measurable_vervaatD.aemeasurable)
    (BGW.StableTrees.stableBridgeLaw_ae_continuousAt_vervaatD htwo)
  change Tendsto _ atTop (𝓝 (BGW.StableTrees.VervaatIto.vervaatImage 2)) at hlim
  rw [BGW.StableTrees.VervaatIto.vervaatImage_eq_levyExcLaw htwo] at hlim
  apply hlim.congr'
  filter_upwards with n
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map vervaatD (Measure.map S (Measure.map (Y n) (P n : Measure (Ω n)))) = _
  rw [Measure.map_map hS.measurable (show Measurable (Y n) from Measurable.of_discrete),
    Measure.map_map measurable_vervaatD (hS.measurable.comp Measurable.of_discrete)]
  congr 1
  funext ω
  simp only [Function.comp_apply]
  have hscale : S (Y n ω) = stepPath ((x n ω).insertIdx (i n ω) ((k n : ℤ) - 1))
      (B n / √2) := by
    apply BGW.Skorokhod.ext
    intro t
    rw [scalePath_apply]
    change √2 * (_ / B n) = _ / (B n / √2)
    rw [div_div_eq_mul_div, mul_comm (√2), div_mul_eq_mul_div]
  rw [hscale, vervaatD_insert_root (hi n ω) (hk n) (hrot n ω)
    (div_pos (hB n) (Real.sqrt_pos.2 (by norm_num)))]

private def uniformFinite (A : Type*) [Finite A] [Nonempty A] [MeasurableSpace A] :
    ProbabilityMeasure A :=
  ⟨uniformOn univ, inferInstance⟩

private theorem map_uniformFinite {A T : Type*} [Finite A] [Nonempty A] [Finite T] [Nonempty T]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace T]
    [MeasurableSingletonClass T] (f : A → T) (c : ℕ)
    (hc : ∀ t : T, Nat.card {a // f a = t} = c) :
    (uniformFinite A).map f = uniformFinite T := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite T
  have hcpos : c ≠ 0 := by
    obtain ⟨a⟩ := ‹Nonempty A›
    rw [← hc (f a)]
    let : Nonempty {a' // f a' = f a} := ⟨⟨a, rfl⟩⟩
    exact Nat.card_pos.ne'
  have hcard : Fintype.card A = Fintype.card T * c := by
    calc
      Fintype.card A = Nat.card (Σ t : T, {a // f a = t}) := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
      _ = Fintype.card T * c := by
        rw [Nat.card_sigma]
        simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro t
  change Measure.map f (uniformOn (univ : Set A)) {t} = uniformOn (univ : Set T) {t}
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), uniformOn_univ,
    uniformOn_univ, Measure.count_singleton, Measure.count_apply_finite _ (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card]
  change ((Nat.card {a // f a = t} : ℕ) : ℝ≥0∞) / Fintype.card A =
    (1 : ℝ≥0∞) / Fintype.card T
  rw [hc, hcard, Nat.cast_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hcpos) (ENNReal.natCast_ne_top _),
    mul_one, one_div]

private def permutedWord {α : Type*} (x : List α) (σ : Equiv.Perm (Fin x.length)) :
    {y : List α // y.Perm x} :=
  ⟨List.ofFn (x.get ∘ σ), by simpa only [List.ofFn_get] using σ.ofFn_comp_perm x.get⟩

private theorem permutedWord_surjective {α : Type*} (x : List α) :
    Function.Surjective (permutedWord x) := by
  intro y
  have hx : List.map x.get (List.finRange x.length) = x := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hp : (y.val : List α).Perm (List.map x.get (List.finRange x.length)) := hx.symm ▸ y.2
  obtain ⟨l, hmap, hl⟩ := congrFun (congrFun (List.eq_map_comp_perm x.get).symm y.val)
    (List.finRange x.length) ▸ hp
  have hlen : l.length = x.length := hl.length_eq.trans List.length_finRange
  let f : Fin x.length → Fin x.length := fun j => l.get (Fin.cast hlen.symm j)
  have hf : Function.Injective f :=
    (hl.nodup_iff.mpr (List.nodup_finRange _)).injective_get.comp (Fin.cast_injective _)
  let σ : Equiv.Perm (Fin x.length) :=
    Equiv.ofBijective f ⟨hf, (Finite.injective_iff_surjective).mp hf⟩
  refine ⟨σ, Subtype.ext ?_⟩
  change List.ofFn (x.get ∘ f) = y.val
  rw [← List.map_ofFn, hmap]
  have hf' : List.ofFn f = l := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hj'
      simp only [List.getElem_ofFn]
      rfl
  rw [hf']

private def permutedWordFiberEquiv {α : Type*} (x : List α)
    (y z : {w : List α // w.Perm x}) :
    {σ // permutedWord x σ = y} ≃ {σ // permutedWord x σ = z} := by
  classical
  let σy := (permutedWord_surjective x y).choose
  let σz := (permutedWord_surjective x z).choose
  have hy : permutedWord x σy = y := (permutedWord_surjective x y).choose_spec
  have hz : permutedWord x σz = z := (permutedWord_surjective x z).choose_spec
  let ρ := σz.trans σy.symm
  have hr (σ : Equiv.Perm (Fin x.length)) (hσ : permutedWord x σ = y) :
      permutedWord x (ρ.trans σ) = z := by
    apply Subtype.ext
    have he : x.get ∘ σ = x.get ∘ σy := List.ofFn_injective
      (congrArg Subtype.val (hσ.trans hy.symm))
    rw [← hz]
    change List.ofFn (x.get ∘ σ ∘ ρ) = List.ofFn (x.get ∘ σz)
    rw [← Function.comp_assoc, he]
    congr 1
    funext j
    simp [ρ]
  have hs (σ : Equiv.Perm (Fin x.length)) (hσ : permutedWord x σ = z) :
      permutedWord x (ρ.symm.trans σ) = y := by
    apply Subtype.ext
    have he : x.get ∘ σ = x.get ∘ σz := List.ofFn_injective
      (congrArg Subtype.val (hσ.trans hz.symm))
    rw [← hy]
    change List.ofFn (x.get ∘ σ ∘ ρ.symm) = List.ofFn (x.get ∘ σy)
    rw [← Function.comp_assoc, he]
    congr 1
    funext j
    simp [ρ]
  exact ⟨fun σ => ⟨ρ.trans σ, hr σ σ.2⟩, fun σ => ⟨ρ.symm.trans σ, hs σ σ.2⟩,
    fun σ => Subtype.ext (by ext j; simp), fun σ => Subtype.ext (by ext j; simp)⟩

private abbrev BridgeWordsOf (x : List ℤ) := {y : List ℤ // y.Perm x}
private abbrev ForestWordsOf (x : List ℤ) (k : ℕ) :=
  {y : List ℤ // y.Perm x ∧ IsForestCode k y}
private abbrev GoodRotations (x : List ℤ) (k : ℕ) :=
  {q : BridgeWordsOf x × Fin x.length // IsForestCode k (q.1.1.rotate q.2)}

local instance : MeasurableSpace (List ℤ) := ⊤
local instance : DiscreteMeasurableSpace (List ℤ) := ⟨fun _ => trivial⟩
local instance (m : ℕ) : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤
local instance (m : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin m)) := ⟨fun _ => trivial⟩
local instance (m : ℕ) : MeasurableSpace (Fin m) := ⊤
local instance (m : ℕ) : DiscreteMeasurableSpace (Fin m) := ⟨fun _ => trivial⟩

private instance bridgeWordsOf_finite (x : List ℤ) : Finite (BridgeWordsOf x) :=
  Finite.of_surjective _ (permutedWord_surjective x)

private instance bridgeWordsOf_nonempty (x : List ℤ) : Nonempty (BridgeWordsOf x) :=
  ⟨⟨x, List.Perm.refl _⟩⟩

private instance forestWordsOf_finite (x : List ℤ) (k : ℕ) : Finite (ForestWordsOf x k) :=
  Finite.of_injective (fun y => (⟨y.val, y.2.1⟩ : BridgeWordsOf x))
    (fun _ _ h => Subtype.ext (congrArg (fun y : BridgeWordsOf x => y.val) h))

private theorem uniformFinite_permutedWord (x : List ℤ) :
    (uniformFinite (Equiv.Perm (Fin x.length))).map (permutedWord x) =
      uniformFinite (BridgeWordsOf x) := by
  apply map_uniformFinite _ (Nat.card {σ // permutedWord x σ = ⟨x, List.Perm.refl _⟩})
  exact fun y => Nat.card_congr (permutedWordFiberEquiv x y _)

private def goodRotationFiberEquiv {x : List ℤ} {k : ℕ} (y : BridgeWordsOf x) :
    {w : GoodRotations x k // w.val.1 = y} ≃
      {j : ℕ // j < y.val.length ∧ IsForestCode k (y.val.rotate j)} where
  toFun w := ⟨w.val.val.2, by
    have he := congrArg Subtype.val w.2
    exact ⟨y.2.length_eq.symm ▸ w.val.val.2.isLt, he ▸ w.val.2⟩⟩
  invFun j := ⟨⟨(y, ⟨j.val, y.2.length_eq ▸ j.2.1⟩), j.2.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨z, j⟩, hj⟩, hz⟩
    change z = y at hz
    subst z
    rfl
  right_inv _ := rfl

private theorem map_goodRotation_bridge {x : List ℤ} {k : ℕ} [Nonempty (GoodRotations x k)]
    (hk : 1 ≤ k) (hge : ∀ a ∈ x, -1 ≤ a) (hs : x.sum = -(k : ℤ)) :
    (uniformFinite (GoodRotations x k)).map (fun q => q.val.1) =
      uniformFinite (BridgeWordsOf x) := by
  apply map_uniformFinite _ k
  intro y
  rw [Nat.card_congr (goodRotationFiberEquiv y)]
  exact ncard_rotate_isForestCode (fun a ha => hge a (y.2.subset ha)) hk (y.2.sum_eq.trans hs)

private def fstFiberEquiv {A T U : Type*} (e : A ≃ T × U) (t : T) :
    {a : A // (e a).1 = t} ≃ U where
  toFun a := (e a.val).2
  invFun u := ⟨e.symm (t, u), by simp⟩
  left_inv a := by
    apply Subtype.ext
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext a.2.symm rfl
  right_inv u := by simp

-- The forward map is needed pointwise to identify the sampled excursion.
private def goodRotationEquiv (x : List ℤ) (k : ℕ) :
    {q : {y : List ℤ // y.Perm x} × Fin x.length // IsForestCode k (q.1.1.rotate q.2)} ≃
      {y : List ℤ // y.Perm x ∧ IsForestCode k y} × Fin x.length where
  toFun q := (⟨q.1.1.1.rotate q.1.2, (List.rotate_perm _ _).trans q.1.1.2, q.2⟩, q.1.2)
  invFun q := by
    let j := x.length - q.2.val
    refine ⟨(⟨q.1.1.rotate j, (List.rotate_perm _ _).trans q.1.2.1⟩, q.2), ?_⟩
    have he : j + q.2.val = q.1.1.length := by
      rw [q.1.2.1.length_eq, Nat.sub_add_cancel q.2.isLt.le]
    change IsForestCode k ((q.1.1.rotate j).rotate q.2)
    rw [List.rotate_rotate, he, List.rotate_length]
    exact q.1.2.2
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (q.1.1.1.rotate q.1.2).rotate (x.length - q.1.2.val) = q.1.1.1
      rw [List.rotate_rotate, Nat.add_sub_cancel' q.1.2.isLt.le]
      exact (congrArg (q.1.1.1.rotate) q.1.1.2.length_eq.symm).trans
        (List.rotate_length _)
    · rfl
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change (q.1.1.rotate (x.length - q.2.val)).rotate q.2 = q.1.1
      rw [List.rotate_rotate, Nat.sub_add_cancel q.2.isLt.le]
      exact (congrArg (q.1.1.rotate) q.1.2.1.length_eq.symm).trans
        (List.rotate_length _)
    · rfl

private theorem map_goodRotation_forest {x : List ℤ} {k : ℕ} [Nonempty (GoodRotations x k)]
    [Nonempty (ForestWordsOf x k)] :
    (uniformFinite (GoodRotations x k)).map (fun q =>
      (goodRotationEquiv x k q).1) =
      uniformFinite (ForestWordsOf x k) :=
  map_uniformFinite _ _ (fun y => Nat.card_congr
    (fstFiberEquiv (goodRotationEquiv x k) y))

private theorem sum_take_ofFn_filter {n : ℕ} (a : Fin n → ℝ) (j : ℕ) :
    ((List.ofFn a).take j).sum = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), a i := by
  classical
  rw [Finset.sum_filter]
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      conv_lhs => rw [← Fin.cons_self_tail a, List.ofFn_cons, List.take_succ_cons, List.sum_cons]
      rw [ih, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.val_succ, Nat.add_lt_add_iff_right,
        Fin.tail]

private theorem finStepPath_permutedWord {x : List ℤ} (B : ℝ)
    (σ : Equiv.Perm (Fin x.length)) :
    BGW.Probability.OneLargeJump.finStepPath x.length 1
        ((fun i => (x.get i : ℝ) / B) ∘ σ) =
      stepPath (permutedWord x σ).val B := by
  apply BGW.Skorokhod.ext
  intro t
  rw [BGW.Probability.OneLargeJump.finStepPath_apply, div_one, ← sum_take_ofFn_filter]
  change ((List.ofFn ((fun z : ℤ => (z : ℝ) / B) ∘ (x.get ∘ σ))).take _).sum =
    (((List.ofFn (x.get ∘ σ)).take _).sum : ℝ) / B
  rw [← List.map_ofFn, ← List.map_take, sum_map_div, ← Int.cast_list_sum,
    (permutedWord x σ).2.length_eq]

private theorem uniformFinite_toMeasure {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] :
    (uniformFinite A : Measure A) = (Fintype.card A : ℝ≥0∞)⁻¹ • ∑ a : A, Measure.dirac a := by
  conv_lhs => rw [← Measure.sum_smul_dirac (uniformFinite A : Measure A),
    Measure.sum_fintype]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change uniformOn univ {a} • Measure.dirac a = _
  rw [uniformOn_univ, Measure.count_singleton, one_div]

private theorem map_bridgeWords_stepPath (x : List ℤ) (B : ℝ) :
    ((uniformFinite (BridgeWordsOf x)).map fun y => stepPath y.val B : Measure (D 1 ℝ)) =
      permutedPathLaw (fun i => (x.get i : ℝ) / B) := by
  rw [← uniformFinite_permutedWord]
  change Measure.map (fun y : BridgeWordsOf x => stepPath y.val B)
    (Measure.map (permutedWord x) ((uniformFinite (Equiv.Perm (Fin x.length)) : ProbabilityMeasure _) : Measure _)) = _
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, uniformFinite_toMeasure]
  rw [Measure.map_smul ((Fintype.card (Equiv.Perm (Fin x.length)) : ℝ≥0∞)⁻¹)
      Measurable.of_discrete.aemeasurable,
    Measure.map_finset_sum Measurable.of_discrete.aemeasurable]
  unfold permutedPathLaw
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [Measure.map_dirac' Measurable.of_discrete, Function.comp_apply,
    finStepPath_permutedWord]

private theorem tail_code (t : PlaneTree) (hk : 1 ≤ t.rootDegree) :
    IsForestCode t.rootDegree t.increments.tail := by
  apply (isForestCode_iff_isTreeExcursion_cons hk _).mpr
  rw [← prescribed_increments_cons]
  exact t.isTreeExcursion_increments

private abbrev RootShapes (t : PlaneTree) :=
  {u : PlaneTree // u.increments.tail.Perm t.increments.tail ∧ u.rootDegree = t.rootDegree}

private theorem rootShapes_increments_perm {t : PlaneTree} (u : RootShapes t) :
    u.val.increments.Perm t.increments := by
  conv_lhs => rw [prescribed_increments_cons u.val]
  conv_rhs => rw [prescribed_increments_cons t]
  rw [u.2.2]
  exact u.2.1.cons _

private theorem rootShapes_size {t : PlaneTree} (u : RootShapes t) :
    u.val.size = t.size := by
  simpa only [PlaneTree.length_increments] using (rootShapes_increments_perm u).length_eq

private theorem rootShapes_counts {t : PlaneTree} (u : RootShapes t) (j : ℕ) :
    u.val.degrees.count j = t.degrees.count j := by
  have h : wordDegreeCount u.val.increments j = wordDegreeCount t.increments j :=
    (rootShapes_increments_perm u).count_eq ((j : ℤ) - 1)
  simpa only [PlaneTree.wordDegreeCount_increments, PlaneTree.degreeCount] using h

private def rootShapesToForest {t : PlaneTree} (hk : 1 ≤ t.rootDegree) (u : RootShapes t) :
    ForestWordsOf t.increments.tail t.rootDegree :=
  ⟨u.val.increments.tail, u.2.1, by
    have h := tail_code u.val (u.2.2.symm ▸ hk)
    rwa [u.2.2] at h⟩

private theorem rootShapesToForest_bijective {t : PlaneTree} (hk : 1 ≤ t.rootDegree) :
    Function.Bijective (rootShapesToForest hk) := by
  constructor
  · intro u v huv
    apply Subtype.ext
    apply PlaneTree.increments_injective
    conv_lhs => rw [prescribed_increments_cons u.val]
    conv_rhs => rw [prescribed_increments_cons v.val]
    rw [u.2.2, v.2.2]
    exact congrArg (List.cons _) (congrArg Subtype.val huv)
  · intro y
    obtain ⟨u, hu⟩ := PlaneTree.exists_ofIncrements?_eq_some _
      ((isForestCode_iff_isTreeExcursion_cons hk y.val).mp y.2.2)
    have hinc := PlaneTree.increments_ofIncrements? hu
    have hc : u.increments.tail = y.val := by rw [hinc]; rfl
    have hroot : u.rootDegree = t.rootDegree := by
      nth_rw 1 [prescribed_increments_cons u] at hinc
      have hh := (List.cons.inj hinc).1
      omega
    exact ⟨⟨u, hc ▸ y.2.1, hroot⟩, Subtype.ext hc⟩

private def rootShapesEquiv {t : PlaneTree} (hk : 1 ≤ t.rootDegree) :
    RootShapes t ≃ ForestWordsOf t.increments.tail t.rootDegree :=
  Equiv.ofBijective _ (rootShapesToForest_bijective hk)

private theorem map_uniformFinite_equiv {A T : Type*} [Finite A] [Nonempty A] [Finite T]
    [Nonempty T] [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace T]
    [MeasurableSingletonClass T] (e : A ≃ T) :
    (uniformFinite A).map e = uniformFinite T := by
  apply map_uniformFinite _ 1
  intro t
  let e' : {a : A // e a = t} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨e.symm t, e.apply_symm_apply t⟩,
      fun a => Subtype.ext (by apply e.injective; simpa using a.2.symm),
      fun u => by cases u; rfl⟩
  rw [Nat.card_congr e']; simp [Nat.card_eq_fintype_card]

private theorem rootShape_finite {t : PlaneTree} (hk : 1 ≤ t.rootDegree) :
    Finite (RootShapes t) :=
  Finite.of_injective _ (rootShapesEquiv hk).injective

private instance rootShape_nonempty (t : PlaneTree) : Nonempty (RootShapes t) :=
  ⟨⟨t, List.Perm.refl _, rfl⟩⟩

private theorem forest_nonempty {t : PlaneTree} (hk : 1 ≤ t.rootDegree) :
    Nonempty (ForestWordsOf t.increments.tail t.rootDegree) :=
  ⟨⟨_, List.Perm.refl _, tail_code t hk⟩⟩

private theorem forestLength_pos {x : List ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hx : IsForestCode k x) : 0 < x.length := by
  by_contra! h
  have he : x = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
  have := hx.2.1
  simp [he] at this
  omega

private theorem goodRotation_nonempty {t : PlaneTree} (hk : 1 ≤ t.rootDegree) :
    Nonempty (GoodRotations t.increments.tail t.rootDegree) :=
  ⟨⟨(⟨_, List.Perm.refl _⟩, ⟨0, forestLength_pos hk (tail_code t hk)⟩),
    by simpa only [List.rotate_zero] using tail_code t hk⟩⟩

private theorem rootShapesToForest_increments {t : PlaneTree} (hk : 1 ≤ t.rootDegree)
    (y : ForestWordsOf t.increments.tail t.rootDegree) :
    ((rootShapesEquiv hk).symm y).val.increments = ((t.rootDegree : ℤ) - 1) :: y.val := by
  let u := (rootShapesEquiv hk).symm y
  have he : rootShapesToForest hk u = y := (rootShapesEquiv hk).apply_symm_apply y
  change u.val.increments = _
  nth_rw 1 [prescribed_increments_cons u.val]
  rw [u.2.2]
  exact congrArg (List.cons _) (congrArg Subtype.val he)

private theorem tendsto_rootShapes_walk
    {d : ℕ → ℕ →₀ ℕ} {N : ℕ → ℕ} (t : ℕ → PlaneTree) (ht : ∀ n, (t n).size = N n)
    (hd : ∀ n j, (t n).degrees.count j = d n j) (hk : ∀ n, 1 ≤ (t n).rootDegree)
    (hN : Tendsto N atTop atTop)
    (hmax : Tendsto (fun n => (((d n).support.sup id : ℕ) : ℝ) / √(N n)) atTop (𝓝 0))
    {v : ℝ} (hv : 0 < v)
    (hbridge : ConvergesInLaw (fun n => permutedPathLaw (fun i : Fin (t n).increments.tail.length =>
      ((t n).increments.tail.get i : ℝ) / √((N n : ℝ) * v))) atTop
      (BGW.ContinuumTrees.BrownianD.bridgeD 1 : Measure (D 1 ℝ))) :
    let _ (n : ℕ) : Finite (RootShapes (t n)) := rootShape_finite (hk n)
    Tendsto (fun n => (uniformFinite (RootShapes (t n))).map (fun u =>
      stepPath u.val.increments (√((N n : ℝ) * v / 2)))) atTop (𝓝 (levyExcLaw 2)) := by
  let _ (n : ℕ) : Finite (RootShapes (t n)) := rootShape_finite (hk n)
  let x n := (t n).increments.tail
  let k n := (t n).rootDegree
  let G n := GoodRotations (x n) (k n)
  let F n := ForestWordsOf (x n) (k n)
  let _ (n : ℕ) : Nonempty (G n) := goodRotation_nonempty (hk n)
  let _ (n : ℕ) : Nonempty (F n) := forest_nonempty (hk n)
  let P (n : ℕ) := uniformFinite (G n)
  let B n := √((N n : ℝ) * v)
  let C n := ((((d n).support.sup id : ℕ) : ℝ) + 1) / B n
  let w (n : ℕ) (g : G n) := g.val.1.val
  let i (n : ℕ) (g : G n) : ℕ := g.val.2
  have hB n : 0 < B n := Real.sqrt_pos.2 (mul_pos
    (Nat.cast_pos.mpr (ht n ▸ (t n).size_pos)) hv)
  have hC n : 0 ≤ C n := by dsimp [C]; positivity
  have hmax' n z (hz : z ∈ (t n).increments) : |(z : ℝ) / B n| ≤ C n := by
    rw [abs_div, abs_of_pos (hB n)]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast PrescribedDegrees.abs_increment_le (hd n) hz) (hB n).le
  have hperm n (g : G n) : (w n g).Perm (x n) := g.val.1.2
  have hrot n (g : G n) : IsForestCode (k n) ((w n g).rotate (i n g)) := g.2
  have hbridge' : Tendsto (fun n => (P n).map (fun g => stepPath (w n g) (B n))) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    apply (hbridge f).congr'
    filter_upwards with n
    have hc := tail_code (t n) (hk n)
    have hmap := map_goodRotation_bridge (x := x n) (hk n) hc.1 hc.2.1
    have hcomp : ((P n).map (fun g => stepPath (w n g) (B n)) : Measure (D 1 ℝ)) =
        permutedPathLaw (fun j => (((x n).get j : ℤ) : ℝ) / B n) := by
      rw [← map_bridgeWords_stepPath, ← hmap]
      let f (z : BridgeWordsOf (x n)) := stepPath z.val (B n)
      let b (g : G n) := g.val.1
      change Measure.map (f ∘ b) (P n : Measure (G n)) =
        Measure.map f (Measure.map b (P n : Measure (G n)))
      exact (Measure.map_map (show Measurable f from Measurable.of_discrete)
        (show Measurable b from Measurable.of_discrete)).symm
    rw [hcomp]
  have hroot n : |((k n : ℝ) - 1) / B n| ≤ C n := by
    have hm : (k n : ℤ) - 1 ∈ (t n).increments := by
      rw [prescribed_increments_cons (t n)]
      exact List.mem_cons_self
    exact_mod_cast hmax' n _ hm
  have hlim := tendsto_rootedStepPath_of_forest_coupling P w i k B C hB hC
    (prescribed_normalized_bound (v := v) hN hmax) hk
    (fun n g => (g.val.2.isLt.le).trans_eq (hperm n g).length_eq.symm)
    hrot (fun n g z hz => hmax' n z (List.mem_of_mem_tail ((hperm n g).subset hz)))
    hroot hbridge'
  apply hlim.congr'
  filter_upwards with n
  have hscale : B n / √2 = √((N n : ℝ) * v / 2) := by
    exact (Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hv.le) _).symm
  let e : RootShapes (t n) ≃ F n := rootShapesEquiv (hk n)
  let f (u : RootShapes (t n)) := stepPath u.val.increments (√((N n : ℝ) * v / 2))
  have hf : (uniformFinite (F n)).map e.symm = uniformFinite (RootShapes (t n)) :=
    map_uniformFinite_equiv e.symm
  have hg := map_goodRotation_forest (x := x n) (k := k n)
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (P n : Measure (G n)) = Measure.map f ((uniformFinite (RootShapes (t n)) : ProbabilityMeasure _) : Measure _)
  rw [← hf, ← hg]
  let R (g : G n) : F n := (goodRotationEquiv (x n) (k n) g).1
  change _ = Measure.map f (Measure.map e.symm (Measure.map R (P n : Measure (G n))))
  rw [Measure.map_map (show Measurable f from Measurable.of_discrete)
    (show Measurable e.symm from Measurable.of_discrete),
    Measure.map_map (show Measurable (f ∘ e.symm) from Measurable.of_discrete)
      (show Measurable R from Measurable.of_discrete)]
  congr 1
  funext g
  simp only [Function.comp_apply, f, e, hscale]
  rw [rootShapesToForest_increments (hk n) (R g)]
  rfl

private abbrev PrescribedCell (d : ℕ →₀ ℕ) (n : ℕ) := prescribedDegrees d n

private def cellRoot {d : ℕ →₀ ℕ} {n : ℕ} (a : PrescribedCell d n) : ℕ :=
  (treeShape a.val).rootDegree

private abbrev RootCell {d : ℕ →₀ ℕ} {n : ℕ} (a : PrescribedCell d n) :=
  {b : PrescribedCell d n // cellRoot b = cellRoot a}

private theorem treeShape_size {n : ℕ} (θ : NoncrossingTree n) : (treeShape θ).size = n := by
  simp [treeShape]

private theorem rootDegree_pos_of_one_lt_size {t : PlaneTree} (ht : 1 < t.size) :
    1 ≤ t.rootDegree := by
  by_contra! h
  cases t with
  | node ts =>
    have he : ts = [] := by simpa using h
    simp [he, PlaneTree.size_node] at ht

private def rootCellShape {d : ℕ →₀ ℕ} {n : ℕ} {a : PrescribedCell d n}
    (b : RootCell a) : RootShapes (treeShape a.val) := by
  refine ⟨treeShape b.val.val, ?_, b.2⟩
  apply (List.perm_cons (((treeShape a.val).rootDegree : ℤ) - 1)).mp
  have he : (treeShape b.val.val).rootDegree = (treeShape a.val).rootDegree := b.2
  rw [← he, ← prescribed_increments_cons (treeShape b.val.val), he,
    ← prescribed_increments_cons (treeShape a.val)]
  apply List.Perm.map
  exact List.perm_iff_count.mpr (fun j => (b.val.2 j).trans (a.2 j).symm)

private def rootCellShapeFiberEquiv {d : ℕ →₀ ℕ} {n : ℕ} {a : PrescribedCell d n}
    (u : RootShapes (treeShape a.val)) :
    {b : RootCell a // rootCellShape b = u} ≃
      {θ : NoncrossingTree n // treeShape θ = u.val} where
  toFun b := ⟨b.val.val.val, congrArg Subtype.val b.2⟩
  invFun θ := by
    have hc : θ.val ∈ prescribedDegrees d n := by
      intro j
      rw [θ.2, rootShapes_counts u j]
      exact a.2 j
    refine ⟨⟨⟨θ.val, hc⟩, ?_⟩, Subtype.ext θ.2⟩
    change (treeShape θ.val).rootDegree = (treeShape a.val).rootDegree
    rw [θ.2, u.2.2]
  left_inv b := by cases b; rfl
  right_inv θ := by cases θ; rfl

private instance rootCell_nonempty {d : ℕ →₀ ℕ} {n : ℕ} (a : PrescribedCell d n) :
    Nonempty (RootCell a) := ⟨⟨a, rfl⟩⟩

private theorem map_rootCellShape {d : ℕ →₀ ℕ} {n : ℕ} (a : PrescribedCell d n)
    [Finite (RootShapes (treeShape a.val))] :
    (uniformFinite (RootCell a)).map rootCellShape =
      uniformFinite (RootShapes (treeShape a.val)) := by
  apply map_uniformFinite _ (Nat.card {θ : NoncrossingTree n // treeShape θ = treeShape a.val})
  intro u
  rw [Nat.card_congr (rootCellShapeFiberEquiv u)]
  have hu : ∀ j, u.val.degrees.count j = d j := fun j => (rootShapes_counts u j).trans (a.2 j)
  have he := PrescribedDegrees.card_shapeFiber_mul_root
    ((rootShapes_size u).trans (treeShape_size a.val)) hu
  rw [u.2.2, ← PrescribedDegrees.card_shapeFiber_mul_root (treeShape_size a.val) a.2] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) he

private theorem uniformFinite_subtype {A : Type*} [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (s : Set A) [Nonempty s] :
    Measure.map (Subtype.val : s → A) (uniformFinite s : ProbabilityMeasure s) = uniformOn s := by
  classical
  let := Fintype.ofFinite s
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
  change uniformOn univ (Subtype.val ⁻¹' {a}) = _
  rw [uniformOn_univ, uniformOn, cond_apply MeasurableSet.of_discrete,
    Measure.count_apply_finite s (Set.toFinite s), ← Set.ncard_eq_toFinset_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  by_cases ha : a ∈ s
  · have hpre : (Subtype.val : s → A) ⁻¹' {a} = {⟨a, ha⟩} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    rw [hpre, Measure.count_singleton, Set.inter_eq_right.mpr (singleton_subset_iff.mpr ha),
      Measure.count_singleton, mul_one, one_div]
  · have hpre : (Subtype.val : s → A) ⁻¹' {a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro b hb
      exact ha ((Set.mem_singleton_iff.mp hb) ▸ b.2)
    have hdis : s ∩ {a} = ∅ := (Set.disjoint_singleton_right.2 ha).inter_eq
    rw [hpre, measure_empty, ENNReal.zero_div, hdis, measure_empty, mul_zero]

private theorem integral_uniformFinite {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (g : A → ℝ) :
    (∫ a, g a ∂(uniformFinite A : ProbabilityMeasure A)) = (∑ a, g a) / Fintype.card A := by
  rw [uniformFinite_toMeasure, integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, smul_eq_mul, div_eq_inv_mul]
  · intro a _
    exact integrable_dirac (by simp)

private theorem finiteSum_fibers {A : Type*} [Fintype A] (r : A → ℕ) (g : A → ℝ)
    [Fintype (Set.range r)] [∀ k : Set.range r, Fintype {a // r a = k.val}] :
    (∑ a : A, g a) = ∑ k : Set.range r, ∑ a : {a // r a = k.val}, g a.val := by
  let r' (a : A) : Set.range r := ⟨r a, mem_range_self a⟩
  let e : (Σ k : Set.range r, {a // r a = k.val}) ≃ A :=
    (Equiv.sigmaCongrRight fun k => Equiv.subtypeEquivRight
      (p := fun a => r a = k.val) (q := fun a => r' a = k)
      (fun a => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)).trans
        (Equiv.sigmaFiberEquiv r')
  calc
    (∑ a, g a) = ∑ z : (Σ k : Set.range r, {a // r a = k.val}), g (e z) :=
      (e.sum_comp g).symm
    _ = _ := Fintype.sum_sigma _

private theorem uniformFinite_integral_le_of_fibers {A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (r : A → ℕ) (g : A → ℝ) (L : ℝ)
    (h : ∀ a : A, let _ : Nonempty {b // r b = r a} := ⟨⟨a, rfl⟩⟩
      (∫ b : {b // r b = r a}, g b.val ∂((uniformFinite {b // r b = r a} : ProbabilityMeasure _) : Measure _)) ≤ L) :
    (∫ a, g a ∂(uniformFinite A : ProbabilityMeasure A)) ≤ L := by
  classical
  let := Fintype.ofFinite A
  let := (Set.finite_range r).fintype
  let (k : ℕ) : Fintype {a // r a = k} := Fintype.ofFinite _
  rw [integral_uniformFinite, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
    finiteSum_fibers r g]
  have hcard : (Fintype.card A : ℝ) =
      ∑ k : Set.range r, (Fintype.card {a // r a = k.val} : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] using finiteSum_fibers r (fun _ => 1)
  rw [hcard, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  obtain ⟨a, ha⟩ := k.2
  let : Nonempty {b // r b = r a} := ⟨⟨a, rfl⟩⟩
  have hh := h a
  change (∫ b : {b // r b = r a}, g b.val
    ∂((uniformFinite {b // r b = r a} : ProbabilityMeasure _) : Measure _)) ≤ L at hh
  rw [integral_uniformFinite] at hh
  have hpos : (0 : ℝ) < Fintype.card {b // r b = r a} := Nat.cast_pos.mpr Fintype.card_pos
  rw [← ha]
  exact (div_le_iff₀ hpos).mp hh

private theorem uniformFinite_integral_abs_le_of_fibers {A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (r : A → ℕ) (g : A → ℝ) (L δ : ℝ)
    (h : ∀ a : A, let _ : Nonempty {b // r b = r a} := ⟨⟨a, rfl⟩⟩
      |(∫ b : {b // r b = r a}, g b.val ∂((uniformFinite {b // r b = r a} : ProbabilityMeasure _) : Measure _)) - L| ≤ δ) :
    |(∫ a, g a ∂(uniformFinite A : ProbabilityMeasure A)) - L| ≤ δ := by
  apply abs_le.mpr
  constructor
  · have hb := uniformFinite_integral_le_of_fibers r (fun a => -g a) (δ - L) (fun a => by
      let : Nonempty {b // r b = r a} := ⟨⟨a, rfl⟩⟩
      change (∫ b : {b // r b = r a}, -g b.val
        ∂((uniformFinite {b // r b = r a} : ProbabilityMeasure _) : Measure _)) ≤ δ - L
      have hh := (abs_le.mp (h a)).1
      rw [integral_neg]
      linarith)
    rw [integral_neg] at hb
    linarith
  · have hb := uniformFinite_integral_le_of_fibers r g (L + δ) (fun a => by
      have hh := (abs_le.mp (h a)).2
      linarith)
    linarith

private theorem eventually_all_of_forall_choice {A : ℕ → Type*} [∀ n, Nonempty (A n)]
    {p : (n : ℕ) → A n → Prop}
    (h : ∀ a : (n : ℕ) → A n, ∀ᶠ n in atTop, p n (a n)) :
    ∀ᶠ n in atTop, ∀ a, p n a := by
  classical
  let a (n : ℕ) : A n := if h : ∃ a : A n, ¬ p n a then h.choose else Classical.choice inferInstance
  filter_upwards [h a] with n hn b
  by_contra hb
  have he : ∃ a : A n, ¬ p n a := ⟨b, hb⟩
  exact he.choose_spec (by simpa only [a, dite_eq_left he] using hn)

/-- Corollary 4.3 from the permutation bridge limit and the prescribed-degree height estimate. -/
theorem corollary4_3_of
    (hbridge : {m : ℕ → ℕ} → (hm : Tendsto m atTop atTop) →
      (a : (n : ℕ) → Fin (m n) → ℝ) →
      (hsum : Tendsto (fun n => ∑ i, a n i) atTop (𝓝 0)) →
      (hsq : Tendsto (fun n => ∑ i, a n i ^ 2) atTop (𝓝 1)) →
      (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε) →
      ConvergesInLaw (fun n => permutedPathLaw (a n)) atTop
        (BGW.ContinuumTrees.BrownianD.bridgeD 1 : Measure (D 1 ℝ)))
    (hheight : (d : ℕ → ℕ →₀ ℕ) → (N : ℕ → ℕ) →
      (hsize : ∀ n, N n = (d n).sum fun _ m => m) →
      (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m) → (hN : Tendsto N atTop atTop) →
      {p₀ : ℝ} → (hp₀ : 0 < p₀) → (hp : Tendsto (fun n => (d n 0 : ℝ) / N n) atTop (𝓝 p₀)) →
      {C : ℝ} → (hC : ∀ n, (d n).sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C * N n) →
      {ε : ℝ} → (hε : 0 < ε) →
      Tendsto (fun n => (uniformOn (prescribedDegrees (d n) (N n))).real
        {θ | ε < ((treeShape θ).treeHeight : ℝ) / N n}) atTop (𝓝 0))
    (d : ℕ → ℕ →₀ ℕ) (N : ℕ → ℕ) (hsize : ∀ n, N n = (d n).sum fun _ m => m)
    (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m) (hN : Tendsto N atTop atTop)
    (hmax : Tendsto (fun n => (((d n).support.sup id : ℕ) : ℝ) / √(N n)) atTop (𝓝 0))
    {p : ℕ → ℝ} (hp : ∀ i, Tendsto (fun n => (d n i : ℝ) / N n) atTop (𝓝 (p i)))
    (hsum : HasSum p 1) (hmean : HasSum (fun i : ℕ => (i : ℝ) * p i) 1) {v : ℝ} (hv : 0 < v)
    (hvar : HasSum (fun i : ℕ => (i : ℝ) ^ 2 * p i) (v + 1))
    (hvarlim : Tendsto (fun n => (d n).sum (fun i m => (i : ℝ) ^ 2 * ((m : ℝ) / N n)) - 1)
      atTop (𝓝 v)) :
    ConvergesInLaw
      (fun n => (uniformOn (prescribedDegrees (d n) (N n))).map noncrossingTreeCompacts)
      atTop (uniformTriangulationLaw 2) := by
  classical
  apply corollary4_3_of_walk hheight d N hsize htree hN hp hsum hmean hv hvar hvarlim
  intro f
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hN.eventually_ge_atTop 2)
  let q (j : ℕ) := j + m
  have hq : Tendsto q atTop atTop := (tendsto_add_atTop_iff_nat m).mpr tendsto_id
  apply (tendsto_add_atTop_iff_nat m).mp
  let A (j : ℕ) := PrescribedCell (d (q j)) (N (q j))
  let _ (j : ℕ) : Nonempty (A j) :=
    (PrescribedDegrees.prescribedDegrees_nonempty _ _ (hsize (q j)) (htree (q j))).to_subtype
  let W (j : ℕ) (a : A j) :=
    stepPath (treeShape a.val).increments (√((N (q j) : ℝ) * v / 2))
  let L : ℝ := ∫ z, f z ∂(levyExcLaw 2 : Measure (D 1 ℝ))
  have hcond (a : (j : ℕ) → A j) :
      Tendsto (fun j => ∫ b : RootCell (a j), f (W j b.val)
        ∂((uniformFinite (RootCell (a j)) : ProbabilityMeasure _) : Measure _)) atTop (𝓝 L) := by
    let t (j : ℕ) := treeShape (a j).val
    have ht (j : ℕ) : (t j).size = N (q j) := treeShape_size (a j).val
    have hd (j i : ℕ) : (t j).degrees.count i = d (q j) i := (a j).2 i
    have hk (j : ℕ) : 1 ≤ (t j).rootDegree :=
      rootDegree_pos_of_one_lt_size (by rw [ht]; exact hm (q j) (Nat.le_add_left _ _))
    let _ (j : ℕ) : Finite (RootShapes (t j)) := rootShape_finite (hk j)
    have hperm := tendsto_permutedPathLaw_forest hbridge t ht hd (hN.comp hq) (hmax.comp hq)
      hv (hvarlim.comp hq)
    have hlim := tendsto_rootShapes_walk t ht hd hk (hN.comp hq) (hmax.comp hq) hv hperm
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f).congr'
    filter_upwards with j
    let w (u : RootShapes (t j)) := stepPath u.val.increments (√((N (q j) : ℝ) * v / 2))
    have hmap := map_rootCellShape (a j)
    change (∫ z, f z ∂(Measure.map w
      ((uniformFinite (RootShapes (t j)) : ProbabilityMeasure _) : Measure _))) = _
    rw [← hmap]
    let r : RootCell (a j) → RootShapes (t j) := rootCellShape
    change (∫ z, f z ∂(Measure.map w (Measure.map r
      ((uniformFinite (RootCell (a j)) : ProbabilityMeasure _) : Measure _)))) = _
    rw [Measure.map_map (show Measurable w from Measurable.of_discrete)
      (show Measurable r from Measurable.of_discrete),
      integral_map (show Measurable (w ∘ r) from Measurable.of_discrete).aemeasurable
        f.continuous.aestronglyMeasurable]
    rfl
  have hfull : Tendsto (fun j => ∫ a, f (W j a)
      ∂((uniformFinite (A j) : ProbabilityMeasure _) : Measure _)) atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hevent : ∀ᶠ j in atTop, ∀ a : A j,
        |(∫ b : RootCell a, f (W j b.val)
          ∂((uniformFinite (RootCell a) : ProbabilityMeasure _) : Measure _)) - L| ≤ ε / 2 := by
      apply eventually_all_of_forall_choice
      intro a
      filter_upwards [Metric.tendsto_nhds.mp (hcond a) (ε / 2) (half_pos hε)] with j hj
      exact (show |(_ : ℝ) - L| < ε / 2 from hj).le
    filter_upwards [hevent] with j hj
    exact (uniformFinite_integral_abs_le_of_fibers cellRoot (fun a => f (W j a))
      L (ε / 2) hj).trans_lt (half_lt_self hε)
  apply hfull.congr'
  filter_upwards with j
  let w (θ : NoncrossingTree (N (q j))) :=
    stepPath (treeShape θ).increments (√((N (q j) : ℝ) * v / 2))
  change _ = ∫ z, f z ∂(Measure.map w (uniformOn (prescribedDegrees (d (q j)) (N (q j)))))
  rw [← uniformFinite_subtype (prescribedDegrees (d (q j)) (N (q j))),
    Measure.map_map (show Measurable w from Measurable.of_discrete) measurable_subtype_coe,
    integral_map (show Measurable (w ∘ Subtype.val : A j → D 1 ℝ)
      from Measurable.of_discrete).aemeasurable f.continuous.aestronglyMeasurable]
  rfl

/-- Corollary 4.3: uniform noncrossing trees with prescribed degree sequences converge in law to the
Brownian triangulation. The `n`-th tree has `N n` vertices, of which `d n i` have `i` children. -/
theorem corollary4_3 (d : ℕ → ℕ →₀ ℕ) (N : ℕ → ℕ) (hsize : ∀ n, N n = (d n).sum fun _ m => m)
    (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m) (hN : Tendsto N atTop atTop)
    (hmax : Tendsto (fun n => (((d n).support.sup id : ℕ) : ℝ) / √(N n)) atTop (𝓝 0))
    {p : ℕ → ℝ} (hp : ∀ i, Tendsto (fun n => (d n i : ℝ) / N n) atTop (𝓝 (p i)))
    (hsum : HasSum p 1) (hmean : HasSum (fun i : ℕ => (i : ℝ) * p i) 1) {v : ℝ} (hv : 0 < v)
    (hvar : HasSum (fun i : ℕ => (i : ℝ) ^ 2 * p i) (v + 1))
    (hvarlim : Tendsto (fun n => (d n).sum (fun i m => (i : ℝ) ^ 2 * ((m : ℝ) / N n)) - 1)
      atTop (𝓝 v)) :
    ConvergesInLaw
      (fun n => (uniformOn (prescribedDegrees (d n) (N n))).map noncrossingTreeCompacts)
      atTop (uniformTriangulationLaw 2) := by
  exact corollary4_3_of (fun hm a hsum hsq hmax => tendsto_permutedPathLaw hm a hsum hsq hmax)
    (fun d N hsize htree hN {_} hp₀ hp {_} hC {_} hε =>
      tendsto_height_prescribedDegrees d N hsize htree hN hp₀ hp hC hε)
    d N hsize htree hN hmax hp hsum hmean hv hvar hvarlim

end

end TriangulatingStableLaminations.Proofs
