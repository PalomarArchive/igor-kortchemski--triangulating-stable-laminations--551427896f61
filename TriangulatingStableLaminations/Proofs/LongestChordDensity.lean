/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.LongestChord
import BGW.Laminations.ConditionedDissection
import BGW.StableTrees.LeafConditioning.GeneralA.Asymptotic
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.Spine.GenerationSizeBias
import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proofs: The longest chord of the Brownian triangulation
-/

public section

namespace TriangulatingStableLaminations.Proofs

open Set MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open scoped ENNReal BGW.Laminations

set_option autoImplicit false

/-! ## Normalization and the integral over the shorter arcs -/

private theorem longestChordDensity_nonneg (x : ℝ) : 0 ≤ longestChordDensity x := by
  by_cases hx : x ∈ Icc (1 / 3 : ℝ) (1 / 2)
  · rw [longestChordDensity, indicator_of_mem hx]
    have h : 0 ≤ 3 * x - 1 := by linarith [hx.1]
    positivity
  · rw [longestChordDensity, indicator_of_notMem hx]

private noncomputable def densityPrimitiveInSqrt (u : ℝ) : ℝ :=
  (2 * u * (1 - 3 * u ^ 2) / (1 - u ^ 4) + 6 * Real.arctan u) / Real.pi

private theorem hasDerivAt_densityPrimitiveInSqrt {u : ℝ} (hu : 1 - u ^ 4 ≠ 0) :
    HasDerivAt densityPrimitiveInSqrt
      (8 * (1 - 3 * u ^ 2) / (Real.pi * (1 - u ^ 4) ^ 2)) u := by
  have h := hasDerivAt_id u
  have hnum := (h.const_mul 2).mul ((h.pow 2).const_mul 3 |>.const_sub 1)
  have hden := (h.pow 4).const_sub 1
  have hderiv := ((hnum.div hden hu).add ((Real.hasDerivAt_arctan u).const_mul 6)).div_const
    Real.pi
  change HasDerivAt densityPrimitiveInSqrt _ u at hderiv
  convert hderiv using 1
  simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hu, Real.pi_ne_zero, show 1 + u ^ 2 ≠ 0 by positivity]
  ring

private noncomputable def densityPrimitive (x : ℝ) : ℝ :=
  -densityPrimitiveInSqrt (Real.sqrt (1 - 2 * x))

private theorem continuousOn_densityPrimitive :
    ContinuousOn densityPrimitive (Icc (1 / 3 : ℝ) (1 / 2)) := by
  have hsqrt : Continuous (fun x : ℝ => Real.sqrt (1 - 2 * x)) := by fun_prop
  unfold densityPrimitive densityPrimitiveInSqrt
  apply ContinuousOn.neg
  apply ContinuousOn.div_const
  apply ContinuousOn.add
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have hu := Real.sq_sqrt (show 0 ≤ 1 - 2 * x by linarith [hx.2])
    rw [show (√(1 - 2 * x)) ^ 4 = (1 - 2 * x) ^ 2 by calc
      _ = ((√(1 - 2 * x)) ^ 2) ^ 2 := by ring
      _ = _ := congrArg (· ^ 2) hu]
    have hxlo : 0 ≤ 1 - 2 * x := by linarith [hx.2]
    have hxhi : 1 - 2 * x < 1 := by linarith [hx.1]
    nlinarith
  · exact (continuous_const.mul (Real.continuous_arctan.comp hsqrt)).continuousOn

private theorem hasDerivAt_densityPrimitive {x : ℝ} (hx : x ∈ Ioo (1 / 3 : ℝ) (1 / 2)) :
    HasDerivAt densityPrimitive (longestChordDensity x) x := by
  let u := √(1 - 2 * x)
  have ht : 0 < 1 - 2 * x := by linarith [hx.2]
  have hu : 0 < u := Real.sqrt_pos.2 ht
  have hu2 : u ^ 2 = 1 - 2 * x := Real.sq_sqrt ht.le
  have hden : 1 - u ^ 4 = 4 * x * (1 - x) := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]
    ring
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hne : 1 - u ^ 4 ≠ 0 := by rw [hden]; positivity
  have hs := ((hasDerivAt_id x).const_mul 2 |>.const_sub 1).sqrt ht.ne'
  have h := ((hasDerivAt_densityPrimitiveInSqrt hne).comp x hs).neg
  change HasDerivAt densityPrimitive _ x at h
  convert h using 1
  have hx' : x ∈ Icc (1 / 3 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2.le⟩
  rw [longestChordDensity, indicator_of_mem hx']
  change 1 / Real.pi * ((3 * x - 1) / (x ^ 2 * (1 - x) ^ 2 * u)) =
      -(8 * (1 - 3 * u ^ 2) / (Real.pi * (1 - u ^ 4) ^ 2) * (- (2 * 1) / (2 * u)))
  rw [hden, hu2]
  field_simp
  ring

/-- The density in (1.3) has total mass one. -/
private theorem longestChordLaw_univ : longestChordLaw univ = 1 := by
  have hab : (1 / 3 : ℝ) ≤ 1 / 2 := by norm_num
  have hInt : IntervalIntegrable longestChordDensity volume (1 / 3) (1 / 2) :=
    (intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (uIcc_of_le hab ▸ continuousOn_densityPrimitive)
      (by simpa only [min_eq_left hab, max_eq_right hab] using
        fun x hx => @hasDerivAt_densityPrimitive x hx)
      (fun x _ => longestChordDensity_nonneg x))
  have hend : densityPrimitive (1 / 2) - densityPrimitive (1 / 3) = 1 := by
    have hs : √(1 - 2 * (1 / 3 : ℝ)) = (√3)⁻¹ := by
      norm_num [Real.sqrt_div]
    have hu : ((√3 : ℝ)⁻¹) ^ 2 = 1 / 3 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    unfold densityPrimitive densityPrimitiveInSqrt
    rw [hs, Real.arctan_inv_sqrt_three, show 1 - 3 * ((√3 : ℝ)⁻¹) ^ 2 = 0 by rw [hu]; norm_num]
    rw [show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num]
    simp
    field_simp [Real.pi_ne_zero]
  have hvalue : (∫ x in (1 / 3 : ℝ)..(1 / 2), longestChordDensity x) = 1 :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab continuousOn_densityPrimitive
      (fun _ hx => hasDerivAt_densityPrimitive hx) hInt).trans hend
  have hrestrict : ∫⁻ x, ENNReal.ofReal (longestChordDensity x) =
      ∫⁻ x in Ioc (1 / 3 : ℝ) (1 / 2), ENNReal.ofReal (longestChordDensity x) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    congr 1
    ext x
    by_cases hx : x ∈ Ioc (1 / 3 : ℝ) (1 / 2)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      by_cases hx' : x ∈ Icc (1 / 3 : ℝ) (1 / 2)
      · have : x = 1 / 3 := le_antisymm (le_of_not_gt fun h => hx ⟨h, hx'.2⟩) hx'.1
        subst x
        have hleft : (1 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) (1 / 2) := ⟨le_rfl, hab⟩
        rw [longestChordDensity, indicator_of_mem hleft]
        norm_num
      · rw [longestChordDensity, indicator_of_notMem hx', ENNReal.ofReal_zero]
  rw [longestChordLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hrestrict,
    ← ofReal_integral_eq_lintegral_ofReal hInt.1 (Eventually.of_forall longestChordDensity_nonneg),
    ← intervalIntegral.integral_of_le hab, hvalue, ENNReal.ofReal_one]


private noncomputable def splitPrimitive (s y : ℝ) : ℝ :=
  2 * (2 * y - s) / (s ^ 2 * √(y * (s - y)))

private theorem hasDerivAt_splitPrimitive {s y : ℝ} (hy : 0 < y) (hs : y < s) :
    HasDerivAt (splitPrimitive s) ((y * (s - y) * √(y * (s - y)))⁻¹) y := by
  have hp : 0 < y * (s - y) := mul_pos hy (sub_pos.mpr hs)
  have hs0 : 0 < s := hy.trans hs
  have hr : 0 < √(y * (s - y)) := Real.sqrt_pos.2 hp
  have h := hasDerivAt_id y
  have hnum := (h.const_mul 2 |>.sub_const s).const_mul 2
  have hden := ((h.mul (h.const_sub s)).sqrt hp.ne').const_mul (s ^ 2)
  have hderiv := hnum.div hden (show s ^ 2 * √(y * (s - y)) ≠ 0 by positivity)
  change HasDerivAt (splitPrimitive s) _ y at hderiv
  convert hderiv using 1
  simp only [id_eq, Pi.mul_apply]
  have hsq := Real.sq_sqrt hp.le
  field_simp
  linear_combination (s ^ 2 - 4 * y * (s - y)) * hsq

private noncomputable def splitDensity (x y : ℝ) : ℝ :=
  (4 * Real.pi * x * √x)⁻¹ * (y * (1 - x - y) * √(y * (1 - x - y)))⁻¹

private theorem integral_splitDensity {x : ℝ} (hx : x ∈ Ioo (1 / 3 : ℝ) (1 / 2)) :
    (∫ y in (1 - 2 * x)..x, splitDensity x y) = longestChordDensity x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hlow : 0 < 1 - 2 * x := by linarith [hx.2]
  have hab : 1 - 2 * x ≤ x := by linarith [hx.1]
  have hderiv (y : ℝ) (hy : y ∈ uIcc (1 - 2 * x) x) :
      HasDerivAt (splitPrimitive (1 - x))
        ((y * (1 - x - y) * √(y * (1 - x - y)))⁻¹) y := by
    rw [uIcc_of_le hab] at hy
    exact hasDerivAt_splitPrimitive (hlow.trans_le hy.1) (by linarith [hy.2])
  have hcont : ContinuousOn
      (fun y : ℝ => (y * (1 - x - y) * √(y * (1 - x - y)))⁻¹) (uIcc (1 - 2 * x) x) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro y hy
    rw [uIcc_of_le hab] at hy
    have hy0 := hlow.trans_le hy.1
    have hy1 : 0 < 1 - x - y := by linarith [hy.2]
    positivity
  simp only [splitDensity, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hx' : x ∈ Icc (1 / 3 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2.le⟩
  rw [longestChordDensity, indicator_of_mem hx']
  simp only [splitPrimitive]
  rw [show (1 - 2 * x) * (1 - x - (1 - 2 * x)) = x * (1 - 2 * x) by ring,
    show x * (1 - x - x) = x * (1 - 2 * x) by ring, Real.sqrt_mul hx0.le]
  have hsx := Real.sq_sqrt hx0.le
  have hrootx := Real.sqrt_pos.2 hx0
  have hrootlow := Real.sqrt_pos.2 hlow
  field_simp [Real.pi_ne_zero, hrootx.ne', hrootlow.ne', hx0.ne', hx1.ne']
  rw [hsx]
  ring


/-! ## The longest chord from a triangle in the finite dissection -/

private theorem coe_excursionLeafTime_lt_one (w : List ℤ) (i : ℕ) :
    (excursionLeafTime w i : ℝ) < 1 := by
  rw [coe_excursionLeafTime, div_lt_one (by positivity)]
  have h : excursionLeafCount w i ≤ w.count (-1) :=
    (List.take_sublist i w).count_le (-1)
  have hreal : (excursionLeafCount w i : ℝ) ≤ w.count (-1) := by exact_mod_cast h
  linarith

private theorem chordLength_le_of_triangle {a b c s t : unitInterval}
    (hab : a < b) (hc : (c : ℝ) < 1)
    (ht : (t : ℝ) < 1) (hst : s ≤ t)
    (h₁ : NonCrossingPair (a, b) (s, t)) (h₂ : NonCrossingPair (b, c) (s, t))
    (h₃ : NonCrossingPair (a, c) (s, t)) :
    chordLength s t ≤ max ((b : ℝ) - a) (max ((c : ℝ) - b) (1 - ((c : ℝ) - a))) := by
  have hn {p q r u : unitInterval} (hpq : p < q) (hqr : q < r) (hru : r < u)
      (hu : (u : ℝ) < 1) : ¬ NonCrossingPair (p, r) (q, u) :=
    BrownianAux.not_nonCrossingPair_of_alternating hpq hqr hru (by linarith [p.2.1])
  have hs₀ : ¬ (a < s ∧ s < b ∧ b < t) := fun ⟨h, h', h''⟩ => hn h h' h'' ht h₁
  have hs₂ : ¬ (a < s ∧ s < c ∧ c < t) := fun ⟨h, h', h''⟩ => hn h h' h'' ht h₃
  have ht₁ : ¬ (s < b ∧ b < t ∧ t < c) :=
    fun ⟨h, h', h''⟩ => hn h h' h'' hc (BrownianAux.nonCrossingPair_comm h₂)
  have ht₂ : ¬ (s < a ∧ a < t ∧ t < c) :=
    fun ⟨h, h', h''⟩ => hn h h' h'' hc (BrownianAux.nonCrossingPair_comm h₃)
  have hmin : chordLength s t = min ((t : ℝ) - s) (1 - ((t : ℝ) - s)) := by
    rw [chordLength, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
  have hmax₁ : (b : ℝ) - a ≤ max ((b : ℝ) - a) (max ((c : ℝ) - b) (1 - ((c : ℝ) - a))) :=
    le_max_left _ _
  have hmax₂ : (c : ℝ) - b ≤ max ((b : ℝ) - a) (max ((c : ℝ) - b) (1 - ((c : ℝ) - a))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hmax₃ : 1 - ((c : ℝ) - a) ≤
      max ((b : ℝ) - a) (max ((c : ℝ) - b) (1 - ((c : ℝ) - a))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [hmin]
  have hcase : (a ≤ s ∧ t ≤ b) ∨ (b ≤ s ∧ t ≤ c) ∨
      t ≤ a ∨ c ≤ s ∨ (s ≤ a ∧ c ≤ t) := by
    rcases lt_trichotomy s a with hsa | hsa | hsa
    · by_cases hta : t ≤ a
      · exact Or.inr (Or.inr (Or.inl hta))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hsa.le, le_of_not_gt fun h => ht₂ ⟨hsa, lt_of_not_ge hta, h⟩⟩)))
    · subst s
      rcases le_or_gt t b with htb | htb
      · exact Or.inl ⟨le_rfl, htb⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨le_rfl, le_of_not_gt fun h => ht₁ ⟨hab, htb, h⟩⟩)))
    · rcases lt_or_ge s b with hsb | hsb
      · exact Or.inl ⟨hsa.le, le_of_not_gt fun h => hs₀ ⟨hsa, hsb, h⟩⟩
      · rcases lt_or_ge s c with hsc | hsc
        · exact Or.inr (Or.inl ⟨hsb, le_of_not_gt fun h => hs₂ ⟨hsa, hsc, h⟩⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hsc)))
  rcases hcase with ⟨hsa, htb⟩ | ⟨hsb, htc⟩ | hta | hsc | ⟨hsa, htc⟩
  · exact (min_le_left _ _).trans ((sub_le_sub (show (t : ℝ) ≤ b from htb) (show (a : ℝ) ≤ s from hsa)).trans hmax₁)
  · exact (min_le_left _ _).trans ((sub_le_sub (show (t : ℝ) ≤ c from htc) (show (b : ℝ) ≤ s from hsb)).trans hmax₂)
  · exact (min_le_left _ _).trans (le_trans (by linarith [show (t : ℝ) ≤ a from hta, s.2.1]) hmax₃)
  · exact (min_le_left _ _).trans (le_trans (by linarith [show (c : ℝ) ≤ s from hsc, t.2.2, a.2.1]) hmax₃)
  · exact (min_le_right _ _).trans ((sub_le_sub_left (sub_le_sub (show (c : ℝ) ≤ t from htc) (show (s : ℝ) ≤ a from hsa)) 1).trans hmax₃)


private theorem longestChord_walkCompacts_of_triangle {w : List ℤ} (hw : IsTreeExcursion w)
    {a b c : unitInterval} (hab : a < b) (hbc : b < c) (hc : (c : ℝ) < 1)
    (h₁ : (a, b) ∈ walkChordRelation w) (h₂ : (b, c) ∈ walkChordRelation w)
    (h₃ : (a, c) ∈ walkChordRelation w)
    (hg₁ : (b : ℝ) - a ≤ 1 / 2) (hg₂ : (c : ℝ) - b ≤ 1 / 2)
    (hg₃ : 1 - ((c : ℝ) - a) ≤ 1 / 2) :
    longestChord (walkCompacts w) =
      max ((b : ℝ) - a) (max ((c : ℝ) - b) (1 - ((c : ℝ) - a))) := by
  let L := walkCompacts w
  let A : Set ℝ := {x | ∃ s t : unitInterval, chord s t ⊆ (L : Set ClosedDisk) ∧
    x = chordLength s t}
  let M := max ((b : ℝ) - a) (max ((c : ℝ) - b) (1 - ((c : ℝ) - a)))
  have hsub {s t : unitInterval} (hp : (s, t) ∈ walkChordRelation w) :
      chord s t ⊆ (L : Set ClosedDisk) := by
    rw [coe_walkCompacts]
    exact fun _ hz => Or.inr (mem_iUnion₂.mpr ⟨(s, t), hp, hz⟩)
  have length_eq {s t : unitInterval} (hst : s ≤ t) :
      chordLength s t = min ((t : ℝ) - s) (1 - ((t : ℝ) - s)) := by
    rw [chordLength, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
  have hA₁ : (b : ℝ) - a ∈ A :=
    ⟨a, b, hsub h₁, by rw [length_eq hab.le, min_eq_left (by linarith)]⟩
  have hA₂ : (c : ℝ) - b ∈ A :=
    ⟨b, c, hsub h₂, by rw [length_eq hbc.le, min_eq_left (by linarith)]⟩
  have hA₃ : 1 - ((c : ℝ) - a) ∈ A :=
    ⟨a, c, hsub h₃, by rw [length_eq (hab.trans hbc).le, min_eq_right (by linarith)]⟩
  have hA (x : ℝ) (hx : x ∈ A) : x ≤ M := by
    obtain ⟨s, t, hst, rfl⟩ := hx
    by_cases h : boundaryPoint s = boundaryPoint t
    · rw [chordLength_eq_zero_of_boundaryPoint_eq h]
      exact (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab.le)).trans (le_max_left _ _)
    · obtain ⟨p, hp, heq⟩ :=
        ConditionedDissection.exists_chord_eq_of_subset_codedCompactsOfRelation
          (finite_walkChordRelation w) h hst
      rw [chordLength_eq_of_chord_eq h heq]
      have hnc := nonCrossingFamily_walkChordRelation hw
      have hbound {i j : ℕ} (hij : i ≤ j)
          (hq : (excursionLeafTime w i, excursionLeafTime w j) ∈ walkChordRelation w) :
          chordLength (excursionLeafTime w i) (excursionLeafTime w j) ≤ M :=
        chordLength_le_of_triangle hab hc (coe_excursionLeafTime_lt_one w j)
          (excursionLeafTime_mono w hij) (hnc _ h₁ _ hq) (hnc _ h₂ _ hq) (hnc _ h₃ _ hq)
      obtain ⟨i, j, hij, hj, hsucc, rfl | rfl⟩ := hp
      · exact hbound hij.le ⟨i, j, hij, hj, hsucc, Or.inl rfl⟩
      · rw [chordLength_comm]
        exact hbound hij.le ⟨i, j, hij, hj, hsucc, Or.inl rfl⟩
  change sSup A = M
  refine le_antisymm (csSup_le ⟨_, hA₁⟩ hA) ?_
  have hbdd : BddAbove A := ⟨M, fun _ hx => hA _ hx⟩
  exact max_le (le_csSup hbdd hA₁) (max_le (le_csSup hbdd hA₂) (le_csSup hbdd hA₃))

private theorem fringe_mem_walkChordRelation (u v : List ℤ) (s : PlaneTree) :
    let w := u ++ s.increments ++ v
    (excursionLeafTime w u.length, excursionLeafTime w (u.length + s.increments.length)) ∈
      walkChordRelation w := by
  let w := u ++ s.increments ++ v
  have htake (r : ℕ) (hr : r ≤ s.increments.length) :
      w.take (u.length + r) = u ++ s.increments.take r := by
    rw [show w = u ++ (s.increments ++ v) by simp [w], List.take_append]
    simp [List.take_append_of_le_length hr]
  have hi : w.take u.length = u := by simpa using htake 0 (by omega)
  have hj : w.take (u.length + s.increments.length) = u ++ s.increments := by
    simpa only [List.take_length] using htake _ le_rfl
  change (_, _) ∈ walkChordRelation w
  refine ⟨u.length, u.length + s.increments.length, ?_, by simp [w],
    ⟨by omega, ?_, ?_⟩, Or.inl rfl⟩
  · have hs := s.size_pos
    simpa using hs
  · rw [hi, hj, List.sum_append, s.sum_increments]
    omega
  · intro j hij hjl
    have hlt : j - u.length < s.increments.length := by omega
    rw [hi, show j = u.length + (j - u.length) by omega, htake _ hlt.le, List.sum_append]
    have hn := s.sum_take_increments_nonneg hlt
    omega


private theorem count_increments_eq_leafCount (t : PlaneTree) :
    t.increments.count (-1) = t.degreeCount 0 := by
  have h := List.count_map_of_injective t.degrees (fun d : ℕ => (d : ℤ) - 1)
    (by intro x y hxy; dsimp at hxy; omega) 0
  simpa [PlaneTree.degreeCount, PlaneTree.increments] using h

private theorem coe_excursionLeafTime_append (p q : List ℤ) :
    (excursionLeafTime (p ++ q) p.length : ℝ) =
      (p.count (-1) : ℝ) / (((p ++ q).count (-1) : ℝ) + 1) := by
  rw [coe_excursionLeafTime, excursionLeafCount, List.take_append_length]

/-- A binary fringe with all three complementary arcs of length at most a half
determines the longest chord of the tree dissection. -/
private theorem longestChord_treeDissection_of_binary_fringe {t l r : PlaneTree}
    {u v : List ℤ} (hw : t.increments = u ++ (PlaneTree.node [l, r]).increments ++ v)
    (hl : 2 * l.degreeCount 0 ≤ t.degreeCount 0 + 1)
    (hr : 2 * r.degreeCount 0 ≤ t.degreeCount 0 + 1)
    (hp : t.degreeCount 0 + 1 ≤ 2 * (l.degreeCount 0 + r.degreeCount 0)) :
    longestChord (treeDissection t) =
      max (l.degreeCount 0) (max (r.degreeCount 0)
        (t.degreeCount 0 + 1 - (l.degreeCount 0 + r.degreeCount 0))) /
          ((t.degreeCount 0 : ℝ) + 1) := by
  let w := t.increments
  let q := u ++ [1]
  let a := excursionLeafTime w u.length
  let b := excursionLeafTime w (q ++ l.increments).length
  let c := excursionLeafTime w (q ++ l.increments ++ r.increments).length
  have hw' : w = q ++ l.increments ++ r.increments ++ v := by
    dsimp only [w]
    rw [hw]
    norm_num [q, List.append_assoc]
  have hw_a : w = u ++ ((PlaneTree.node [l, r]).increments ++ v) := by
    exact hw.trans (List.append_assoc _ _ _)
  have h₁ : (a, b) ∈ walkChordRelation w := by
    have e : w = q ++ l.increments ++ (r.increments ++ v) := by
      rw [hw', List.append_assoc]
    have ha : a = excursionLeafTime w q.length := by
      apply Subtype.ext
      change (excursionLeafTime w u.length : ℝ) = (excursionLeafTime w q.length : ℝ)
      have hleft := coe_excursionLeafTime_append u ((PlaneTree.node [l,r]).increments ++ v)
      rw [← hw_a] at hleft
      have hright := coe_excursionLeafTime_append q (l.increments ++ r.increments ++ v)
      rw [← List.append_assoc, ← List.append_assoc, ← hw'] at hright
      rw [hleft, hright]
      simp [q]
    rw [ha]
    simpa only [← e, List.length_append, b] using
      fringe_mem_walkChordRelation q (r.increments ++ v) l
  have h₂ : (b, c) ∈ walkChordRelation w := by
    simpa only [← hw', List.length_append, b, c] using
      fringe_mem_walkChordRelation (q ++ l.increments) v r
  have h₃ : (a, c) ∈ walkChordRelation w := by
    have e : u.length + (PlaneTree.node [l,r]).increments.length =
        (q ++ l.increments ++ r.increments).length := by simp [q]
    simpa only [← hw, e, a, c] using fringe_mem_walkChordRelation u v (PlaneTree.node [l,r])
  let N := (t.degreeCount 0 : ℝ) + 1
  let i := (l.degreeCount 0 : ℝ)
  let j := (r.degreeCount 0 : ℝ)
  let z := (u.count (-1) : ℝ)
  have ha : (a : ℝ) = z / N := by
    have h := coe_excursionLeafTime_append u ((PlaneTree.node [l,r]).increments ++ v)
    rwa [← hw_a, count_increments_eq_leafCount] at h
  have hb : (b : ℝ) = (z + i) / N := by
    have e : w = (q ++ l.increments) ++ (r.increments ++ v) := by
      rw [hw', List.append_assoc]
    have h := coe_excursionLeafTime_append (q ++ l.increments) (r.increments ++ v)
    rw [← e] at h
    simpa [q, z, N, i, b, w, List.count_append, count_increments_eq_leafCount] using h
  have hc : (c : ℝ) = (z + i + j) / N := by
    have h := coe_excursionLeafTime_append (q ++ l.increments ++ r.increments) v
    rw [← hw'] at h
    simpa [q, z, N, i, j, c, w, List.count_append, count_increments_eq_leafCount, add_assoc] using h
  have hn : 0 < N := by dsimp [N]; positivity
  have hi : 0 < i := by
    have hcount := ConditionedDissection.interval_bounds (w := l.increments)
      (p := (0, l.increments.count (-1))) (by
        exact ⟨[], l, [], by simp, by simp⟩)
    have hpos : 0 < l.degreeCount 0 := count_increments_eq_leafCount l ▸ hcount.1
    change (0 : ℝ) < (l.degreeCount 0 : ℝ)
    exact_mod_cast hpos
  have hj : 0 < j := by
    have hcount := ConditionedDissection.interval_bounds (w := r.increments)
      (p := (0, r.increments.count (-1))) (by
        exact ⟨[], r, [], by simp, by simp⟩)
    have hpos : 0 < r.degreeCount 0 := count_increments_eq_leafCount r ▸ hcount.1
    change (0 : ℝ) < (r.degreeCount 0 : ℝ)
    exact_mod_cast hpos
  have hgap₁ : (b : ℝ) - a = i / N := by rw [ha, hb, ← sub_div]; congr 1; ring
  have hgap₂ : (c : ℝ) - b = j / N := by rw [hb, hc, ← sub_div]; congr 1; ring
  have hgap₃ : 1 - ((c : ℝ) - a) = (N - (i + j)) / N := by
    rw [ha, hc, ← sub_div, ← div_self hn.ne', ← sub_div]
    congr 1
    ring
  have hab : a < b := show (a : ℝ) < b from sub_pos.mp (hgap₁ ▸ div_pos hi hn)
  have hbc : b < c := show (b : ℝ) < c from sub_pos.mp (hgap₂ ▸ div_pos hj hn)
  have hl' : 2 * i ≤ N := by dsimp [i, N]; exact_mod_cast hl
  have hr' : 2 * j ≤ N := by dsimp [j, N]; exact_mod_cast hr
  have hp' : N ≤ 2 * (i + j) := by dsimp [i, j, N]; exact_mod_cast hp
  have hgs (k : ℝ) (hk : 2 * k ≤ N) : k / N ≤ 1 / 2 :=
    (div_le_iff₀ hn).2 (by linarith)
  rw [← walkCompacts_eq_treeDissection,
    longestChord_walkCompacts_of_triangle t.isTreeExcursion_increments hab hbc
      (coe_excursionLeafTime_lt_one _ _) h₁ h₂ h₃
      (hgap₁.symm ▸ hgs i hl') (hgap₂.symm ▸ hgs j hr')
      (hgap₃.symm ▸ hgs (N - (i + j)) (by linarith)),
    hgap₁, hgap₂, hgap₃]
  have hsum : l.degreeCount 0 + r.degreeCount 0 ≤ t.degreeCount 0 := by
    have h := congrArg (List.count (-1)) hw'
    simp [q, w, List.count_append, count_increments_eq_leafCount] at h
    omega
  push_cast [Nat.cast_sub (by omega : l.degreeCount 0 + r.degreeCount 0 ≤ t.degreeCount 0 + 1)]
  simp [i, j, N, max_div_div_right, hn.le]

/-! ## Weak convergence for fair binary offspring -/

private theorem brownian_longestChord_map_eq :
    (uniformTriangulationLaw 2).map longestChord =
      (brownianTriangulationLaw.map longestChordContinuousMap).toMeasure := by
  rw [← Measure.map_congr (ae_isGeodesicLamination_uniformTriangulationLaw (α := 2)
    (by norm_num) |>.mono (fun _ h => longestChordContinuousMap_eq h))]
  simp only [uniformTriangulationLaw, ite_eq_right (lt_irrefl _), ProbabilityMeasure.toMeasure_map]


/-- The fair binary offspring law supported on zero and two. -/
private noncomputable def binaryOffspring : PMF ℕ :=
  PMF.ofFinset (fun k => if k = 0 ∨ k = 2 then 2⁻¹ else 0) {0, 2}
    (by
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton, true_or, or_true, ite_true]
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]) (by simp)

private theorem binaryOffspring_apply (k : ℕ) :
    binaryOffspring k = if k = 0 ∨ k = 2 then 2⁻¹ else 0 := rfl

private theorem binaryOffspring_one : binaryOffspring 1 = 0 := by
  simp [binaryOffspring_apply]

private theorem isCritical_binaryOffspring : IsCritical binaryOffspring := by
  unfold IsCritical
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [binaryOffspring_apply]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp [binaryOffspring_apply, hk]

private theorem binaryOffspring_toMeasure :
    binaryOffspring.toMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 2) := by
  ext s hs
  rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, PMF.toMeasure_apply_eq_tsum _ _,
    tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton]
    by_cases h0 : (0 : ℕ) ∈ s <;> by_cases h2 : (2 : ℕ) ∈ s <;>
      simp [Set.indicator, h0, h2, mul_add, binaryOffspring_apply]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp [Set.indicator, binaryOffspring_apply, hk]

private theorem stepLaw_binaryOffspring :
    stepLaw binaryOffspring = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1) := by
  have hm : Measurable (fun k : ℕ => (k : ℤ) - 1) := Measurable.of_discrete
  rw [stepLaw, binaryOffspring_toMeasure, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm]
  simp [Measure.map_dirac' hm]

private theorem integrable_sq_stepLaw_binaryOffspring :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw binaryOffspring) := by
  rw [stepLaw_binaryOffspring]
  exact (integrable_add_measure.mpr ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩).smul_measure
    (by simp)

private theorem variance_stepLaw_binaryOffspring :
    BGW.Probability.RandomWalk.variance (stepLaw binaryOffspring) = 1 := by
  rw [BGW.Probability.RandomWalk.variance, mean_stepLaw isCritical_binaryOffspring,
    stepLaw_binaryOffspring, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))]
  norm_num [ENNReal.toReal_inv]

private theorem binary_leafProb_limit :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
      leafProb binaryOffspring (n + 1)) atTop (𝓝 (1 / (2 * √Real.pi))) := by
  have hne : binaryOffspring 1 ≠ 1 := binaryOffspring_one.trans_ne zero_ne_one
  have hg : arithFactor binaryOffspring {0} = 1 := by
    rw [LeafMass.Arithmetic.arithFactor_zero_eq_setGcd isCritical_binaryOffspring hne]
    exact Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem (show 1 ∈ {i : ℕ |
      binaryOffspring (i + 1) ≠ 0} by norm_num [binaryOffspring_apply]))
  have h := (GeneralA.Asymptotic.thm81_finiteVariance_leaves isCritical_binaryOffspring
    hne integrable_sq_stepLaw_binaryOffspring).2
  simpa [hg, variance_stepLaw_binaryOffspring, binaryOffspring_apply, ENNReal.toReal_inv] using h

private theorem brownian_longestChord_limit :
    ∃ k : ℕ, Tendsto (fun n : ℕ => (leafConditionedDissectionLaw binaryOffspring (n + k)).map
      longestChordContinuousMap)
      atTop (𝓝 (brownianTriangulationLaw.map longestChordContinuousMap)) := by
  have hpos : 0 < 1 / (2 * √Real.pi) := by positivity
  obtain ⟨k, hk⟩ := eventually_atTop.mp (binary_leafProb_limit.eventually (lt_mem_nhds hpos))
  have hadm (n : ℕ) : LeafAdmissible binaryOffspring (n + k + 1) := by
    have hp := hk (n + k) (by omega)
    intro hz
    rw [leafProb, measureReal_def, hz, ENNReal.toReal_zero, mul_zero] at hp
    exact (lt_irrefl _ hp)
  have hB := (stableDomain_norming_finiteVariance isCritical_binaryOffspring
    (binaryOffspring_one.trans_ne zero_ne_one)
    (memLp_offspring_of_integrable_sq integrable_sq_stepLaw_binaryOffspring)).isRealStableAttracted
  have ht := tendsto_leafConditionedDissectionLaw_brownian isCritical_binaryOffspring
    binaryOffspring_one hB (q := fun n => n + (k + 1)) (tendsto_add_atTop_nat _) (by
      simpa only [← Nat.add_assoc] using hadm)
  exact ⟨k + 1, (ProbabilityMeasure.continuous_map
    longestChordContinuousMap.continuous).tendsto _ |>.comp ht⟩



/-! ## Counting central triangles by grafting at a marked leaf -/

private theorem degreeCount_zero_node_pair (l r : PlaneTree) :
    (PlaneTree.node [l, r]).degreeCount 0 = l.degreeCount 0 + r.degreeCount 0 := by
  simp [PlaneTree.degreeCount, List.count_append]

private theorem increments_eq_append_of_fringe {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) : ∃ p q, t.increments = p ++ s.increments ++ q := by
  have hm := (t.mem_vertices_iff u).2 ⟨s, hu⟩
  let i := t.vertices.idxOf u
  have hi : t.vertices[i]? = some u := List.getElem?_idxOf hm
  obtain ⟨q, hq⟩ := PlaneTree.increments_fringe_prefix hi hu
  refine ⟨t.increments.take i, q, ?_⟩
  rw [List.append_assoc, hq, List.take_append_drop]

private theorem leafCount_le_of_fringe {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) : s.degreeCount 0 ≤ t.degreeCount 0 := by
  obtain ⟨p, q, h⟩ := increments_eq_append_of_fringe hu
  have hc := congrArg (List.count (-1)) h
  simp only [count_increments_eq_leafCount, List.count_append] at hc
  omega

private def IsCentralFringe (N : ℕ) (t : PlaneTree) (u : List ℕ) : Prop :=
  ∃ l r, t.fringe? u = some (PlaneTree.node [l, r]) ∧
    2 * l.degreeCount 0 < N ∧ 2 * r.degreeCount 0 < N ∧
    N < 2 * (l.degreeCount 0 + r.degreeCount 0)

private theorem wide_of_isCentralFringe {N : ℕ} {t : PlaneTree} {u : List ℕ}
    (h : IsCentralFringe N t u) : N < 2 * t.degreeCount 0 := by
  obtain ⟨l, r, hfringe, _, _, hwide⟩ := h
  have h := leafCount_le_of_fringe hfringe
  rw [degreeCount_zero_node_pair] at h
  omega

private theorem binary_children {ts : List PlaneTree}
    (ht : (PlaneTree.node ts).weight binaryOffspring ≠ 0) :
    ts = [] ∨ ∃ l r, ts = [l,r] ∧ l.weight binaryOffspring ≠ 0 ∧ r.weight binaryOffspring ≠ 0 := by
  rw [PlaneTree.weight_node, mul_ne_zero_iff, binaryOffspring_apply, ite_ne_right_iff] at ht
  rcases ht.1.1 with hnil | hpair
  · exact Or.inl (List.length_eq_zero_iff.mp hnil)
  · right
    cases ts with
    | nil => simp at hpair
    | cons l ts =>
      cases ts with
      | nil => simp at hpair
      | cons r ts =>
        have hz : ts = [] := List.length_eq_zero_iff.mp (by simpa using hpair)
        subst ts
        refine ⟨l, r, rfl, ?_⟩
        simpa [mul_ne_zero_iff] using ht.2

private theorem size_succ_eq_two_mul_leafCount_of_binary {t : PlaneTree}
    (ht : t.weight binaryOffspring ≠ 0) : t.size + 1 = 2 * t.degreeCount 0 := by
  induction t with
  | node ts ih =>
    rcases binary_children ht with rfl | ⟨l, r, rfl, hl, hr⟩
    · simp [PlaneTree.degreeCount]
    · have hleft := ih l (by simp) hl
      have hright := ih r (by simp) hr
      rw [degreeCount_zero_node_pair, PlaneTree.size_node]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

private theorem eq_of_isCentralFringe {N : ℕ} {t : PlaneTree}
    (hN : t.degreeCount 0 ≤ N) (ht : t.weight binaryOffspring ≠ 0)
    {u v : List ℕ} (hu : IsCentralFringe N t u) (hv : IsCentralFringe N t v) : u = v := by
  induction t generalizing u v with
  | node ts ih =>
    rcases binary_children ht with rfl | ⟨l, r, rfl, hwl, hwr⟩
    · rcases u with _ | ⟨i,u⟩ <;> simp [IsCentralFringe] at hu
    · rw [degreeCount_zero_node_pair] at hN
      have hchild {i : ℕ} {a : List ℕ} (h : IsCentralFringe N (.node [l,r]) (i :: a)) :
          (i = 0 ∧ IsCentralFringe N l a) ∨ (i = 1 ∧ IsCentralFringe N r a) := by
        rcases i with _ | (_ | i) <;> simp_all [IsCentralFringe]
      have hroot (h : IsCentralFringe N (.node [l,r]) []) :
          2 * l.degreeCount 0 < N ∧ 2 * r.degreeCount 0 < N := by
        obtain ⟨p, q, hfr, hp, hq, _⟩ := h
        simp at hfr
        simpa [hfr.1, hfr.2] using And.intro hp hq
      cases u with
      | nil =>
        cases v with
        | nil => rfl
        | cons j v =>
          rcases hchild hv with ⟨_, h⟩ | ⟨_, h⟩
          · exact (not_lt_of_ge (hroot hu).1.le (wide_of_isCentralFringe h)).elim
          · exact (not_lt_of_ge (hroot hu).2.le (wide_of_isCentralFringe h)).elim
      | cons i u =>
        cases v with
        | nil =>
          rcases hchild hu with ⟨_, h⟩ | ⟨_, h⟩
          · exact (not_lt_of_ge (hroot hv).1.le (wide_of_isCentralFringe h)).elim
          · exact (not_lt_of_ge (hroot hv).2.le (wide_of_isCentralFringe h)).elim
        | cons j v =>
          rcases hchild hu with ⟨rfl, hlu⟩ | ⟨rfl, hru⟩ <;>
            rcases hchild hv with ⟨rfl, hlv⟩ | ⟨rfl, hrv⟩
          · rw [ih l (by simp) (by omega) hwl hlu hlv]
          · have := wide_of_isCentralFringe hlu
            have := wide_of_isCentralFringe hrv
            omega
          · have := wide_of_isCentralFringe hru
            have := wide_of_isCentralFringe hlv
            omega
          · rw [ih r (by simp) (by omega) hwr hru hrv]


private theorem weight_binary_graft_pair {t l r : PlaneTree} {u : List ℕ} (hu : t.IsLeaf u) :
    (t.graft u (.node [l,r])).weight binaryOffspring =
      t.weight binaryOffspring * l.weight binaryOffspring * r.weight binaryOffspring := by
  have ht := BGW.Spine.weight_graft_eq (s := PlaneTree.leaf) binaryOffspring hu
  rw [PlaneTree.graft_fringe hu, PlaneTree.weight_leaf] at ht
  rw [BGW.Spine.weight_graft_eq binaryOffspring hu, ht, PlaneTree.weight_node]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  rw [show binaryOffspring (0 + 1 + 1) = binaryOffspring 0 by norm_num [binaryOffspring_apply]]
  ac_rfl

private theorem leafCount_binary_graft_pair {t l r : PlaneTree} {u : List ℕ} (hu : t.IsLeaf u)
    (ht : t.weight binaryOffspring ≠ 0) (hl : l.weight binaryOffspring ≠ 0)
    (hr : r.weight binaryOffspring ≠ 0) :
    (t.graft u (.node [l,r])).degreeCount 0 + 1 =
      t.degreeCount 0 + l.degreeCount 0 + r.degreeCount 0 := by
  have hsize := PlaneTree.size_graft_of_isLeaf hu (PlaneTree.node [l,r])
  have hweight : (t.graft u (.node [l,r])).weight binaryOffspring ≠ 0 := by
    rw [weight_binary_graft_pair hu]
    exact mul_ne_zero (mul_ne_zero ht hl) hr
  have hwhole := size_succ_eq_two_mul_leafCount_of_binary hweight
  have hstem := size_succ_eq_two_mul_leafCount_of_binary ht
  have hleft := size_succ_eq_two_mul_leafCount_of_binary hl
  have hright := size_succ_eq_two_mul_leafCount_of_binary hr
  simp [PlaneTree.size_node] at hsize
  omega


private noncomputable def binaryLeafMass (n : ℕ) : ℝ≥0∞ :=
  BGW.LocallyFinite.bienaymeLaw binaryOffspring.toMeasure (leafCountEvent n)

private noncomputable def binaryLongestChordLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  (leafConditionedDissectionLaw binaryOffspring n).map longestChordContinuousMap

private theorem finiteTreeEvent_binary_mass (P : PlaneTree → Prop) :
    BGW.LocallyFinite.bienaymeLaw binaryOffspring.toMeasure (finiteTreeEvent P) =
      ∑' t : {t : PlaneTree // P t}, t.1.weight binaryOffspring := by
  have heq : finiteTreeEvent P =
      ⋃ t : {t : PlaneTree // P t}, {t.1.toLocallyFinite} := by
    ext x
    simp only [mem_iUnion, mem_singleton_iff, finiteTreeEvent, mem_ofPred_eq]
    exact ⟨fun ⟨t, ht, hp⟩ => ⟨⟨t, hp⟩, ht.symm⟩,
      fun ⟨t, ht⟩ => ⟨t.1, ht.symm, t.2⟩⟩
  rw [heq, measure_iUnion _ (fun _ => measurableSet_singleton _)]
  · exact tsum_congr fun t => by
      rw [BGW.LocallyFinite.bienaymeLaw_toLocallyFinite]
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · intro t u htu
    exact disjoint_singleton.mpr (fun h => htu (Subtype.ext (PlaneTree.toLocallyFinite_injective h)))

private abbrev BinaryTreesWithLeaves (n : ℕ) :=
  {t : PlaneTree // t.degreeCount 0 = n ∧ t.weight binaryOffspring ≠ 0}

private theorem tsum_binaryTreesWithLeaves (n : ℕ) :
    ∑' t : BinaryTreesWithLeaves n, t.1.weight binaryOffspring = binaryLeafMass n := by
  change _ = BGW.LocallyFinite.bienaymeLaw binaryOffspring.toMeasure
    (finiteTreeEvent (fun t => t.degreeCount 0 = n))
  rw [finiteTreeEvent_binary_mass]
  apply le_antisymm
  · let f (t : BinaryTreesWithLeaves n) : {t : PlaneTree // t.degreeCount 0 = n} := ⟨t.1,t.2.1⟩
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := f)
      (fun _ _ h => Subtype.ext (congrArg (fun t : {t : PlaneTree // t.degreeCount 0 = n} => t.1) h))
      (fun t => t.1.weight binaryOffspring)
  · let U : Set {t : PlaneTree // t.degreeCount 0 = n} := {t | t.1.weight binaryOffspring ≠ 0}
    let e : U ≃ BinaryTreesWithLeaves n :=
      ⟨fun t => ⟨t.1.1,t.1.2,t.2⟩, fun t => ⟨⟨t.1,t.2.1⟩,t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← e.tsum_eq]
    exact (tsum_subtype_eq_of_support_subset (fun _ hx => hx)).ge

private theorem binaryLongestChordLaw_apply {n : ℕ} (hn : LeafAdmissible binaryOffspring n)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (binaryLongestChordLaw n).toMeasure S =
      (∑' t : {t : PlaneTree // t.degreeCount 0 = n ∧
        longestChordContinuousMap (treeDissection t) ∈ S}, t.1.weight binaryOffspring) /
        binaryLeafMass n := by
  rw [binaryLongestChordLaw, ProbabilityMeasure.map_apply' _
    longestChordContinuousMap.continuous.measurable.aemeasurable hS,
    leafConditionedDissectionLaw, ProbabilityMeasure.map_apply' (f := treeDissection ∘ toPlaneTree) _
      measurable_treeDissection_comp_toPlaneTree.aemeasurable
      (longestChordContinuousMap.continuous.measurable hS), coe_leafTreeLaw hn]
  have hleaf : MeasurableSet (leafCountEvent n) :=
    measurableSet_finiteTreeEvent (fun t => t.degreeCount 0 = n)
  have heq : leafCountEvent n ∩ (treeDissection ∘ toPlaneTree) ⁻¹'
      (longestChordContinuousMap ⁻¹' S) =
      finiteTreeEvent (fun t => t.degreeCount 0 = n ∧
        longestChordContinuousMap (treeDissection t) ∈ S) := by
    ext T
    constructor
    · rintro ⟨⟨t, rfl, ht⟩, hs⟩
      exact ⟨t, rfl, ht, by simpa [toPlaneTree_toLocallyFinite] using hs⟩
    · rintro ⟨t, rfl, ht, hs⟩
      exact ⟨⟨t, rfl, ht⟩, by simpa [toPlaneTree_toLocallyFinite] using hs⟩
  rw [ProbabilityTheory.cond_apply hleaf, heq, finiteTreeEvent_binary_mass, binaryLeafMass,
    div_eq_mul_inv, mul_comm]

private noncomputable def leafAddresses (t : PlaneTree) : Finset (List ℕ) := by
  classical
  exact t.vertices.toFinset.filter fun u => t.fringe? u = some PlaneTree.leaf

private theorem mem_leafAddresses {t : PlaneTree} {u : List ℕ} :
    u ∈ leafAddresses t ↔ t.IsLeaf u := by
  classical
  rw [leafAddresses, Finset.mem_filter, List.mem_toFinset, PlaneTree.mem_vertices_iff]
  exact ⟨And.right, fun h => ⟨PlaneTree.IsLeaf.isVertex h, h⟩⟩

private theorem card_leafAddresses (t : PlaneTree) : (leafAddresses t).card = t.degreeCount 0 := by
  classical
  have hmap := congrArg (List.count (some 0)) (PlaneTree.map_fringe?_vertices_rootDegree t)
  rw [List.count_eq_countP, List.countP_map] at hmap
  rw [List.count_map_of_injective t.degrees Option.some (Option.some_injective ℕ)] at hmap
  unfold PlaneTree.degreeCount
  rw [← hmap]
  have hpred : (fun a : List ℕ => decide (t.fringe? a = some PlaneTree.leaf)) =
      (fun x : Option ℕ => x == some 0) ∘ (fun u => (t.fringe? u).map PlaneTree.rootDegree) := by
    funext a
    cases hfr : t.fringe? a with
    | none => simp [hfr]
    | some s =>
      cases s with
      | node cs =>
        cases cs <;> simp [hfr, PlaneTree.leaf]
  rw [← hpred, List.countP_eq_length_filter]
  have he : leafAddresses t =
      (t.vertices.filter (fun u => decide (t.fringe? u = some PlaneTree.leaf))).toFinset := by
    ext u
    simp [leafAddresses]
  rw [he]
  exact List.toFinset_card_of_nodup ((PlaneTree.nodup_vertices t).filter _)


private noncomputable def splitLongest (n i j k : ℕ) : ℝ :=
  (max i (max j k) : ℕ) / ((n : ℝ) + 1)

private abbrev GoodSplits (n : ℕ) (S : Set ℝ) :=
  {p : ℕ × ℕ × ℕ // p.1 + p.2.1 + p.2.2 = n + 1 ∧
    2 * p.1 < n + 1 ∧ 2 * p.2.1 < n + 1 ∧ 2 * p.2.2 < n + 1 ∧
    splitLongest n p.1 p.2.1 p.2.2 ∈ S}

private abbrev GraftArgs {n : ℕ} {S : Set ℝ} (p : GoodSplits n S) :=
  (Σ t : BinaryTreesWithLeaves p.1.2.2, ↥(leafAddresses t.1)) ×
    BinaryTreesWithLeaves p.1.1 × BinaryTreesWithLeaves p.1.2.1

private def assembleTree {n : ℕ} {S : Set ℝ} {p : GoodSplits n S} (q : GraftArgs p) : PlaneTree :=
  q.1.1.1.graft q.1.2.1 (.node [q.2.1.1, q.2.2.1])

private theorem assembleTree_fringe {n : ℕ} {S : Set ℝ} {p : GoodSplits n S} (q : GraftArgs p) :
    (assembleTree q).fringe? q.1.2.1 = some (.node [q.2.1.1, q.2.2.1]) :=
  PlaneTree.fringe?_graft (PlaneTree.IsLeaf.isVertex (mem_leafAddresses.mp q.1.2.2)) _

private theorem assembleTree_count {n : ℕ} {S : Set ℝ} {p : GoodSplits n S} (q : GraftArgs p) :
    (assembleTree q).degreeCount 0 = n := by
  have hc := leafCount_binary_graft_pair (mem_leafAddresses.mp q.1.2.2)
    q.1.1.2.2 q.2.1.2.2 q.2.2.2.2
  rw [q.1.1.2.1, q.2.1.2.1, q.2.2.2.1] at hc
  change (assembleTree q).degreeCount 0 + 1 = _ at hc
  have hp := p.2.1
  omega

private theorem assembleTree_central {n : ℕ} {S : Set ℝ} {p : GoodSplits n S} (q : GraftArgs p) :
    IsCentralFringe (n + 1) (assembleTree q) q.1.2.1 := by
  refine ⟨_, _, assembleTree_fringe q, q.2.1.2.1.symm ▸ p.2.2.1,
    q.2.2.2.1.symm ▸ p.2.2.2.1, ?_⟩
  rw [q.2.1.2.1, q.2.2.2.1]
  have h := p.2.1
  have hk := p.2.2.2.2.1
  omega

private theorem assembleTree_cut {n : ℕ} {S : Set ℝ} {p : GoodSplits n S} (q : GraftArgs p) :
    (assembleTree q).cut q.1.2.1 = q.1.1.1 := by
  rw [PlaneTree.cut, assembleTree, PlaneTree.graft_graft,
    PlaneTree.graft_fringe (mem_leafAddresses.mp q.1.2.2)]

private theorem assembleTree_injective (n : ℕ) (S : Set ℝ) :
    Function.Injective (fun a : Σ p : GoodSplits n S, GraftArgs p => assembleTree a.2) := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ (he : assembleTree q = assembleTree q')
  have hw : (assembleTree q).weight binaryOffspring ≠ 0 := by
    rw [assembleTree, weight_binary_graft_pair (mem_leafAddresses.mp q.1.2.2)]
    exact mul_ne_zero (mul_ne_zero q.1.1.2.2 q.2.1.2.2) q.2.2.2.2
  have hu : q.1.2.1 = q'.1.2.1 :=
    eq_of_isCentralFringe (by rw [assembleTree_count]; omega) hw
      (assembleTree_central q) (he ▸ assembleTree_central q')
  have hfr := assembleTree_fringe q
  rw [he, hu, assembleTree_fringe] at hfr
  have hlr : q'.2.1.1 = q.2.1.1 ∧ q'.2.2.1 = q.2.2.1 := by simpa using hfr
  have ht := assembleTree_cut q
  rw [he, hu, assembleTree_cut] at ht
  have hp : p = p' := by
    apply Subtype.ext
    apply Prod.ext
    · rw [← q.2.1.2.1, ← q'.2.1.2.1, hlr.1]
    apply Prod.ext
    · rw [← q.2.2.2.1, ← q'.2.2.2.1, hlr.2]
    · rw [← q.1.1.2.1, ← q'.1.1.2.1, ht]
  subst p'
  have hg : q = q' := by
    apply Prod.ext
    · revert ht hu
      generalize q.1 = t
      generalize q'.1 = t'
      rcases t with ⟨t, u⟩
      rcases t' with ⟨t', u'⟩
      intro hu ht
      have ht' : t' = t := Subtype.ext ht
      subst t'
      exact congrArg (Sigma.mk t) (Subtype.ext hu)
    · exact Prod.ext (Subtype.ext hlr.1.symm) (Subtype.ext hlr.2.symm)
  rw [hg]

private theorem assembleTree_chord {n : ℕ} {S : Set ℝ} {p : GoodSplits n S} (q : GraftArgs p) :
    longestChordContinuousMap (treeDissection (assembleTree q)) ∈ S := by
  have hg : IsGeodesicLamination (treeDissection (assembleTree q)) := by
    rw [← walkCompacts_eq_treeDissection]
    exact isGeodesicLamination_codedCompactsOfRelation
      (nonCrossingFamily_walkChordRelation (assembleTree q).isTreeExcursion_increments)
  rw [longestChordContinuousMap_eq hg]
  obtain ⟨u, v, huv⟩ := increments_eq_append_of_fringe (assembleTree_fringe q)
  have hc := assembleTree_count q
  have hi := q.2.1.2.1
  have hj := q.2.2.2.1
  have hs := p.2.1
  have h₁ : 2 * q.2.1.1.degreeCount 0 ≤ (assembleTree q).degreeCount 0 + 1 := by
    rw [hc, hi]; exact p.2.2.1.le
  have h₂ : 2 * q.2.2.1.degreeCount 0 ≤ (assembleTree q).degreeCount 0 + 1 := by
    rw [hc, hj]; exact p.2.2.2.1.le
  have h₃ : (assembleTree q).degreeCount 0 + 1 ≤
      2 * (q.2.1.1.degreeCount 0 + q.2.2.1.degreeCount 0) := by
    have hk := p.2.2.2.2.1
    omega
  rw [longestChord_treeDissection_of_binary_fringe huv h₁ h₂ h₃, hc, hi, hj,
    show n + 1 - (p.1.1 + p.1.2.1) = p.1.2.2 by omega]
  exact p.2.2.2.2.2

private theorem tsum_assembleTree {n : ℕ} {S : Set ℝ} (p : GoodSplits n S) :
    ∑' q : GraftArgs p, (assembleTree q).weight binaryOffspring =
      (p.1.2.2 : ℝ≥0∞) * binaryLeafMass p.1.2.2 * binaryLeafMass p.1.1 * binaryLeafMass p.1.2.1 := by
  simp only [assembleTree, weight_binary_graft_pair (mem_leafAddresses.mp (Subtype.property _))]
  rw [ENNReal.tsum_prod']
  have hinner (c : ℝ≥0∞) :
      ∑' a : BinaryTreesWithLeaves p.1.1 × BinaryTreesWithLeaves p.1.2.1,
        c * a.1.1.weight binaryOffspring * a.2.1.weight binaryOffspring =
          c * binaryLeafMass p.1.1 * binaryLeafMass p.1.2.1 := by
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, tsum_binaryTreesWithLeaves]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_binaryTreesWithLeaves]
  simp_rw [hinner, ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_sigma' (fun a : Σ t : BinaryTreesWithLeaves p.1.2.2, ↥(leafAddresses t.1) =>
    a.1.1.weight binaryOffspring)]
  have hmark (t : BinaryTreesWithLeaves p.1.2.2) :
      ∑' _ : ↥(leafAddresses t.1), t.1.weight binaryOffspring =
        (p.1.2.2 : ℝ≥0∞) * t.1.weight binaryOffspring := by
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
      card_leafAddresses, t.2.1]
  simp_rw [hmark]
  rw [ENNReal.tsum_mul_left, tsum_binaryTreesWithLeaves]

private theorem binaryLongestChordLaw_lower_sum {n : ℕ} (hn : LeafAdmissible binaryOffspring n)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∑' p : GoodSplits n S,
      (p.1.2.2 : ℝ≥0∞) * binaryLeafMass p.1.2.2 * binaryLeafMass p.1.1 *
        binaryLeafMass p.1.2.1) / binaryLeafMass n ≤ (binaryLongestChordLaw n).toMeasure S := by
  rw [binaryLongestChordLaw_apply hn hS]
  apply ENNReal.div_le_div_right
  simp only [← tsum_assembleTree]
  rw [← ENNReal.tsum_sigma (fun _ q => (assembleTree q).weight binaryOffspring)]
  let f (p : Σ p : GoodSplits n S, GraftArgs p) :
      {t : PlaneTree // t.degreeCount 0 = n ∧ longestChordContinuousMap (treeDissection t) ∈ S} :=
    ⟨assembleTree p.2, assembleTree_count p.2, assembleTree_chord p.2⟩
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := f)
    (fun _ _ h => assembleTree_injective n S (congrArg Subtype.val h))
    (fun t => t.1.weight binaryOffspring)


private abbrev StrictSplits (n : ℕ) (S : Set ℝ) :=
  {p : GoodSplits n S // p.1.2.1 < p.1.1 ∧ p.1.2.2 < p.1.1}

private def rotateSplit {n : ℕ} {S : Set ℝ} (p : GoodSplits n S) : GoodSplits n S :=
  ⟨(p.1.2.1, p.1.2.2, p.1.1), by
    obtain ⟨he, h₁, h₂, h₃, hm⟩ := p.2
    refine ⟨?_, h₂, h₃, h₁, ?_⟩
    · change p.1.2.1 + p.1.2.2 + p.1.1 = n + 1
      omega
    · simpa [splitLongest, max_comm, max_left_comm, max_assoc] using hm⟩

private def cycleSplit {n : ℕ} {S : Set ℝ} (p : StrictSplits n S × Fin 3) : GoodSplits n S :=
  if p.2 = 0 then p.1.1 else if p.2 = 1 then rotateSplit p.1.1 else rotateSplit (rotateSplit p.1.1)

private theorem cycleSplit_injective {n : ℕ} {S : Set ℝ} :
    Function.Injective (cycleSplit (n := n) (S := S)) := by
  rintro ⟨p, v⟩ ⟨q, w⟩ h
  have hp₁ := p.2.1
  have hp₂ := p.2.2
  have hq₁ := q.2.1
  have hq₂ := q.2.2
  have hval := congrArg Subtype.val h
  have h₁ := congrArg Prod.fst hval
  have h₂ := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hval
  have h₃ := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hval
  fin_cases v <;> fin_cases w <;> norm_num [cycleSplit, rotateSplit, Prod.mk.injEq] at h₁ h₂ h₃ ⊢
  all_goals first
    | exact Subtype.ext (Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃)))
    | exact Subtype.ext (Subtype.ext (Prod.ext h₃ (Prod.ext h₁ h₂)))
    | exact Subtype.ext (Subtype.ext (Prod.ext h₂ (Prod.ext h₃ h₁)))
    | omega

private noncomputable def splitMass (n i j k : ℕ) : ℝ≥0∞ :=
  ((n + 1 : ℕ) : ℝ≥0∞) * binaryLeafMass i * binaryLeafMass j *
    binaryLeafMass k / binaryLeafMass n

private theorem binaryLongestChordLaw_lower_strict_sum {n : ℕ} (hn : LeafAdmissible binaryOffspring n)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∑' p : StrictSplits n S, splitMass n p.1.1.1 p.1.1.2.1 p.1.1.2.2) ≤
      (binaryLongestChordLaw n).toMeasure S := by
  let m (p : GoodSplits n S) : ℝ≥0∞ :=
    (p.1.2.2 : ℝ≥0∞) * binaryLeafMass p.1.2.2 * binaryLeafMass p.1.1 *
      binaryLeafMass p.1.2.1
  have hm : (∑' p : StrictSplits n S, splitMass n p.1.1.1 p.1.1.2.1 p.1.1.2.2) =
      (∑' q : StrictSplits n S × Fin 3, m (cycleSplit q)) / binaryLeafMass n := by
    rw [ENNReal.tsum_prod']
    simp only [splitMass, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro p
    have hsum : (p.1.1.1 : ℝ≥0∞) + p.1.1.2.1 + p.1.1.2.2 = ((n + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast p.1.2.1
    rw [tsum_fintype, Fin.sum_univ_three, ← hsum]
    norm_num [cycleSplit, rotateSplit, m, add_mul]
    ac_rfl
  rw [hm]
  exact (ENNReal.div_le_div_right
    (ENNReal.tsum_comp_le_tsum_of_injective cycleSplit_injective m) _).trans
      (binaryLongestChordLaw_lower_sum hn hS)


/-! ## The lower bound from the grid densities -/

private noncomputable def gridMass (n i j k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n : ℝ) + 1) ^ 2) * splitMass n i j k

private noncomputable def gridCell (n i : ℕ) : Set ℝ :=
  Ico ((i : ℝ) / ((n : ℝ) + 1)) (((i : ℝ) + 1) / ((n : ℝ) + 1))

private noncomputable def gridDensity (n : ℕ) (S : Set ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ∑' p : StrictSplits n S,
    (gridCell n p.1.1.1 ×ˢ gridCell n p.1.1.2.1).indicator
      (fun _ => gridMass n p.1.1.1 p.1.1.2.1 p.1.1.2.2) q

private theorem measurable_gridDensity (n : ℕ) (S : Set ℝ) :
    Measurable (gridDensity n S) :=
  Measurable.tsum (fun _ => measurable_const.indicator
    (measurableSet_Ico.prod measurableSet_Ico))

private theorem lintegral_gridDensity {n : ℕ} (hn : LeafAdmissible binaryOffspring n)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ q, gridDensity n S q ∂(volume.prod volume)) ≤ (binaryLongestChordLaw n).toMeasure S := by
  unfold gridDensity
  have hmeas (p : StrictSplits n S) : MeasurableSet
      (gridCell n p.1.1.1 ×ˢ gridCell n p.1.1.2.1) :=
    measurableSet_Ico.prod measurableSet_Ico
  rw [lintegral_tsum (fun p => (measurable_const.indicator (hmeas p)).aemeasurable)]
  refine le_trans (le_of_eq (tsum_congr fun p => ?_)) (binaryLongestChordLaw_lower_strict_sum hn hS)
  rw [lintegral_indicator_const (hmeas p), Measure.prod_prod]
  have hcell (i : ℕ) : volume (gridCell n i) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [gridCell, Real.volume_Ico, ← sub_div]
    congr 2
    ring
  rw [hcell, hcell, gridMass, mul_right_comm]
  have he : ENNReal.ofReal (((n : ℝ) + 1) ^ 2) *
      (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal (1 / ((n : ℝ) + 1))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [show ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))) = 1 by field_simp]
    exact ENNReal.ofReal_one
  rw [he, one_mul]

private noncomputable def scaledLeafProb (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((3 : ℝ) / 2) * leafProb binaryOffspring n

private theorem tendsto_scaledLeafProb :
    Tendsto scaledLeafProb atTop (𝓝 (1 / (2 * √Real.pi))) :=
  (tendsto_add_atTop_iff_nat 1).1 binary_leafProb_limit

private theorem eventually_binaryLeafMass_ne_zero :
    ∀ᶠ n in atTop, binaryLeafMass n ≠ 0 := by
  filter_upwards [tendsto_scaledLeafProb.eventually (lt_mem_nhds (by positivity :
    0 < 1 / (2 * √Real.pi)))] with n h hn
  change 0 < scaledLeafProb n at h
  change 0 < (n : ℝ) ^ ((3 : ℝ) / 2) * (binaryLeafMass n).toReal at h
  simp [hn] at h

private theorem gridMass_eq_ofReal {n i j k : ℕ} (hn : binaryLeafMass n ≠ 0) :
    gridMass n i j k =
      ENNReal.ofReal (((n : ℝ) + 1) ^ 3 * leafProb binaryOffspring i *
        leafProb binaryOffspring j * leafProb binaryOffspring k / leafProb binaryOffspring n) := by
  have hfin (d : ℕ) : binaryLeafMass d ≠ ∞ := measure_ne_top _ _
  have htop : gridMass n i j k ≠ ∞ := by
    unfold gridMass splitMass
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.div_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (hfin i)) (hfin j)) (hfin k)) hn)
  rw [← ENNReal.ofReal_toReal htop, gridMass, splitMass]
  congr 1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 2),
    ENNReal.toReal_div, Nat.cast_add, Nat.cast_one]
  change ((n : ℝ) + 1)^2 * (((n : ℝ) + 1) * leafProb binaryOffspring i *
    leafProb binaryOffspring j * leafProb binaryOffspring k / leafProb binaryOffspring n) = _
  ring

private theorem tendsto_atTop_of_pos_scaled {f : ℕ → ℕ} {x : ℝ} (hx : 0 < x)
    (h : Tendsto (fun n => (f n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 x)) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop]
  intro a
  have h1 := h.eventually (lt_mem_nhds (show x / 2 < x by linarith))
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (a : ℝ) / x)
  filter_upwards [h1, h2] with n hn hna
  have ht := (lt_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hn
  have hh := (div_le_iff₀ hx).mp hna
  exact_mod_cast (show (a : ℝ) ≤ f n by nlinarith)

private theorem tendsto_gridMass {i j k : ℕ → ℕ} {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hi : Tendsto (fun n => (i n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 x))
    (hj : Tendsto (fun n => (j n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 y))
    (hk : Tendsto (fun n => (k n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 z)) :
    Tendsto (fun n => gridMass n (i n) (j n) (k n)) atTop
      (𝓝 (ENNReal.ofReal (1 / (4 * Real.pi * (x * y * z) ^ ((3 : ℝ) / 2))))) := by
  let c := 1 / (2 * √Real.pi)
  let d : ℝ := 3 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hpow (a : ℝ) : ContinuousAt (fun t : ℝ => t ^ d) a :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num [d]))
  have hnn : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hi' := tendsto_atTop_of_pos_scaled hx hi
  have hj' := tendsto_atTop_of_pos_scaled hy hj
  have hk' := tendsto_atTop_of_pos_scaled hz hk
  let f (n : ℕ) : ℝ :=
    ((n : ℝ) / ((n : ℝ) + 1)) ^ d *
      (scaledLeafProb (i n) * scaledLeafProb (j n) * scaledLeafProb (k n)) /
      (scaledLeafProb n * ((i n : ℝ) / ((n : ℝ) + 1)) ^ d *
        ((j n : ℝ) / ((n : ℝ) + 1)) ^ d * ((k n : ℝ) / ((n : ℝ) + 1)) ^ d)
  have hf : Tendsto f atTop (𝓝
    ((1 : ℝ) ^ d * (c * c * c) / (c * x ^ d * y ^ d * z ^ d))) :=
    (((hpow 1).tendsto.comp hnn).mul
      (((tendsto_scaledLeafProb.comp hi').mul (tendsto_scaledLeafProb.comp hj')).mul
        (tendsto_scaledLeafProb.comp hk'))).div
      (((tendsto_scaledLeafProb.mul ((hpow x).tendsto.comp hi)).mul
        ((hpow y).tendsto.comp hj)).mul ((hpow z).tendsto.comp hk)) (by positivity)
  have hlimit : (1 : ℝ) ^ d * (c * c * c) / (c * x ^ d * y ^ d * z ^ d) =
      1 / (4 * Real.pi * (x * y * z) ^ d) := by
    rw [Real.one_rpow, one_mul, Real.mul_rpow (mul_nonneg hx.le hy.le) hz.le,
      Real.mul_rpow hx.le hy.le]
    have hs := Real.sq_sqrt Real.pi_pos.le
    have hc2 : c ^ 2 = (4 * Real.pi)⁻¹ := by
      dsimp [c]
      field_simp [Real.pi_ne_zero, show √Real.pi ≠ 0 by positivity]
      nlinarith
    rw [show c * c * c = c * c ^ 2 by ring, hc2]
    field_simp [hc.ne', Real.pi_ne_zero, show x ^ d ≠ 0 by positivity,
      show y ^ d ≠ 0 by positivity, show z ^ d ≠ 0 by positivity]
  rw [hlimit] at hf
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf).congr'
  filter_upwards [eventually_binaryLeafMass_ne_zero, eventually_ge_atTop 1,
    hi'.eventually_ge_atTop 1, hj'.eventually_ge_atTop 1, hk'.eventually_ge_atTop 1]
    with n hn hn' hi hj hk
  change ENNReal.ofReal (f n) = gridMass n (i n) (j n) (k n)
  rw [gridMass_eq_ofReal hn]
  apply congrArg ENNReal.ofReal
  have hnp : (0 : ℝ) < n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn' |> Nat.pos_of_ne_zero)
  have hip : (0 : ℝ) < i n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hi |> Nat.pos_of_ne_zero)
  have hjp : (0 : ℝ) < j n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hj |> Nat.pos_of_ne_zero)
  have hkp : (0 : ℝ) < k n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk |> Nat.pos_of_ne_zero)
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hNpow : (((n : ℝ) + 1) ^ d) ^ 2 = ((n : ℝ) + 1) ^ 3 := by
    rw [sq, ← Real.rpow_add hN, show d + d = (3 : ℕ) by norm_num [d], Real.rpow_natCast]
  change f n = _
  unfold f scaledLeafProb
  rw [Real.div_rpow hnp.le hN.le, Real.div_rpow hip.le hN.le,
    Real.div_rpow hjp.le hN.le, Real.div_rpow hkp.le hN.le, ← hNpow]
  have hprob : leafProb binaryOffspring n ≠ 0 :=
    (ENNReal.toReal_pos hn (measure_ne_top _ _)).ne'
  field_simp [hprob]
  ring


private def splitRegion (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo (1 - 2 * p.1) p.1}

private noncomputable def splitRegionDensity (a b : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  (splitRegion a b).indicator (fun p => ENNReal.ofReal (splitDensity p.1 p.2))

private theorem measurable_splitRegionDensity (a b : ℝ) :
    Measurable (splitRegionDensity a b) := by
  apply Measurable.indicator
  · unfold splitDensity
    fun_prop
  · exact (measurable_fst measurableSet_Ioo).inter
      ((measurableSet_lt (by fun_prop) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))

private theorem lintegral_splitRegionDensity {a b : ℝ}
    (ha : 1 / 3 < a) (hb : b < 1 / 2) :
    (∫⁻ p, splitRegionDensity a b p ∂(volume.prod volume)) = longestChordLaw (Icc a b) := by
  rw [lintegral_prod _ (measurable_splitRegionDensity a b).aemeasurable, longestChordLaw,
    withDensity_apply _ measurableSet_Icc,
    ← Measure.restrict_congr_set (show Ioo a b =ᵐ[volume] Icc a b from Ioo_ae_eq_Icc),
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ioo a b
  · rw [indicator_of_mem hx]
    have hxab : a < x ∧ x < b := hx
    have hx' : x ∈ Ioo (1 / 3 : ℝ) (1 / 2) := ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hsec : (fun y => splitRegionDensity a b (x, y)) =
        (Ioo (1 - 2 * x) x).indicator (fun y => ENNReal.ofReal (splitDensity x y)) := by
      ext y
      simp [splitRegionDensity, splitRegion, indicator, hxab]
    rw [hsec, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_congr_set (show Ioo (1 - 2 * x) x =ᵐ[volume] Ioc (1 - 2 * x) x
        from Ioo_ae_eq_Ioc)]
    have habx : 1 - 2 * x ≤ x := by linarith [hx'.1]
    have hx0 : 0 < x := by linarith [hx'.1]
    have hlow : 0 < 1 - 2 * x := by linarith [hx'.2]
    have hcont : ContinuousOn (splitDensity x) (uIcc (1 - 2 * x) x) := by
      unfold splitDensity
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ (by fun_prop)
      intro y hy
      rw [uIcc_of_le habx] at hy
      have hy0 := hlow.trans_le hy.1
      have hy1 : 0 < 1 - x - y := by linarith [hy.2]
      positivity
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (1 - 2 * x) x)] splitDensity x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 := hlow.trans hy.1
      have hy1 : 0 < 1 - x - y := by linarith [hy.2]
      unfold splitDensity
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.intervalIntegrable.1 hnonneg,
      ← intervalIntegral.integral_of_le habx, integral_splitDensity hx']
  · rw [indicator_of_notMem hx]
    have hxab : ¬ (a < x ∧ x < b) := hx
    simp [splitRegionDensity, splitRegion, indicator, hxab]

private theorem splitDensity_eq_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) :
    splitDensity x y = 1 / (4 * Real.pi * (x * y * (1 - x - y)) ^ ((3 : ℝ) / 2)) := by
  unfold splitDensity
  rw [Real.mul_rpow (mul_nonneg hx.le hy.le) hz.le, Real.mul_rpow hx.le hy.le,
    Real.sqrt_mul hy.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hx' : x * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    norm_num
  have hy' : y * y ^ (1 / 2 : ℝ) = y ^ (3 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one y]
    rw [← Real.rpow_add hy]
    norm_num
  have hz' : (1 - x - y) * (1 - x - y) ^ (1 / 2 : ℝ) =
      (1 - x - y) ^ (3 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (1 - x - y)]
    rw [← Real.rpow_add hz]
    norm_num
  rw [show 4 * Real.pi * x * x ^ (1 / 2 : ℝ) = 4 * Real.pi * (x * x ^ (1 / 2 : ℝ)) by ring,
    hx', show y * (1 - x - y) * (y ^ (1 / 2 : ℝ) * (1 - x - y) ^ (1 / 2 : ℝ)) =
      (y * y ^ (1 / 2 : ℝ)) * ((1 - x - y) * (1 - x - y) ^ (1 / 2 : ℝ)) by ring,
    hy', hz', ← mul_inv]
  simp only [one_div]
  congr 1
  ring

private theorem floor_mem_gridCell {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ∈ gridCell n ⌊x * ((n : ℝ) + 1)⌋₊ := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  exact ⟨(div_le_iff₀ hn).2 (Nat.floor_le (mul_nonneg hx hn.le)),
    (lt_div_iff₀ hn).2 (Nat.lt_floor_add_one _)⟩

private theorem tendsto_floor_grid {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (⌊x * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 x) := by
  have ht := (tendsto_nat_floor_mul_div_atTop hx).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using ht

private theorem splitRegionDensity_le_liminf_gridDensity {a b : ℝ}
    (ha : 1 / 3 < a) (hb : b < 1 / 2) (shift : ℕ) (p : ℝ × ℝ) :
    splitRegionDensity a b p ≤
      atTop.liminf (fun n : ℕ => gridDensity (n + shift) (Icc a b) p) := by
  obtain ⟨x, y⟩ := p
  by_cases hp : (x,y) ∈ splitRegion a b
  · rcases hp with ⟨hx, hy⟩
    have hx0 : 0 < x := by linarith [hx.1]
    have hy0 : 0 < y := by linarith [hy.1, hx.2]
    have hz0 : 0 < 1 - x - y := by linarith [hy.2, hx.2]
    have hzx : 1 - x - y < x := by linarith [hy.1]
    let i (n : ℕ) := ⌊x * ((n : ℝ) + 1)⌋₊
    let j (n : ℕ) := ⌊y * ((n : ℝ) + 1)⌋₊
    let k (n : ℕ) := n + 1 - (i n + j n)
    have hi := tendsto_floor_grid hx0.le
    have hj := tendsto_floor_grid hy0.le
    have hsum : ∀ᶠ n : ℕ in atTop, i n + j n ≤ n + 1 := by
      filter_upwards [(hi.add hj).eventually (gt_mem_nhds (show x + y < 1 by linarith))]
        with n hn
      have hN : 0 < (n : ℝ) + 1 := by positivity
      have hh : (i n : ℝ) + j n < (n : ℝ) + 1 := by
        apply (div_lt_one hN).mp
        rw [add_div]
        exact hn
      exact_mod_cast hh.le
    have hk : Tendsto (fun n : ℕ => (k n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 - x - y)) := by
      apply ((tendsto_const_nhds.sub hi).sub hj).congr'
      filter_upwards [hsum] with n hn
      have hN : 0 < (n : ℝ) + 1 := by positivity
      change 1 - (i n : ℝ) / ((n : ℝ) + 1) - (j n : ℝ) / ((n : ℝ) + 1) = _
      rw [show (k n : ℝ) = (n : ℝ) + 1 - ((i n : ℝ) + j n) by
        dsimp only [k]; push_cast [Nat.cast_sub hn]; rfl]
      field_simp
      ring
    have hlt : ∀ᶠ n : ℕ in atTop, j n < i n ∧ k n < i n ∧
        2 * i n < n + 1 ∧ (i n : ℝ) / ((n : ℝ) + 1) ∈ Icc a b := by
      filter_upwards [hj.eventually_lt hi hy.2, hk.eventually_lt hi hzx,
        hi.eventually (gt_mem_nhds (hx.2.trans hb)), hi.eventually (lt_mem_nhds hx.1),
        hi.eventually (gt_mem_nhds hx.2)] with n hjn hkn hin hia hib
      have hN : 0 < (n : ℝ) + 1 := by positivity
      have hs : (2 : ℝ) * (i n : ℝ) < (n : ℝ) + 1 := by
        have h := (div_lt_iff₀ hN).mp hin
        linarith
      exact ⟨by exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hN).mp hjn),
        by exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hN).mp hkn),
        by exact_mod_cast hs, hia.le, hib.le⟩
    have hgrid : ∀ᶠ n in atTop,
        gridMass n (i n) (j n) (k n) ≤ gridDensity n (Icc a b) (x,y) := by
      filter_upwards [hsum, hlt] with n hsum ⟨hj, hk, hi, him⟩
      let hp : GoodSplits n (Icc a b) :=
        ⟨(i n, j n, k n), by
          refine ⟨?_, hi, ?_, ?_, ?_⟩
          · change i n + j n + (n + 1 - (i n + j n)) = n + 1
            omega
          · change 2 * j n < n + 1
            omega
          · change 2 * k n < n + 1
            omega
          · simpa [splitLongest, max_eq_left (max_le hj.le hk.le)] using him⟩
      let q : StrictSplits n (Icc a b) := ⟨hp, hj, hk⟩
      have hm : (x,y) ∈ gridCell n (i n) ×ˢ gridCell n (j n) :=
        ⟨floor_mem_gridCell hx0.le n, floor_mem_gridCell hy0.le n⟩
      have hh := ENNReal.le_tsum (f := fun q : StrictSplits n (Icc a b) =>
        (gridCell n q.1.1.1 ×ˢ gridCell n q.1.1.2.1).indicator
          (fun _ => gridMass n q.1.1.1 q.1.1.2.1 q.1.1.2.2) (x,y)) q
      simpa only [gridDensity, q, hp, indicator_of_mem hm] using hh
    rw [splitRegionDensity, indicator_of_mem (show (x,y) ∈ splitRegion a b from ⟨hx,hy⟩),
      splitDensity_eq_rpow hx0 hy0 hz0,
      ← ((tendsto_gridMass hx0 hy0 hz0 hi hj hk).comp (tendsto_add_atTop_nat shift)).liminf_eq]
    exact Filter.liminf_le_liminf ((tendsto_add_atTop_nat shift).eventually hgrid)
  · rw [splitRegionDensity, indicator_of_notMem hp]
    exact zero_le

private theorem liminf_binaryLongestChordLaw_Icc (shift : ℕ) {a b : ℝ}
    (ha : 1 / 3 < a) (hb : b < 1 / 2) :
    longestChordLaw (Icc a b) ≤ atTop.liminf (fun n : ℕ =>
      (binaryLongestChordLaw (n + shift)).toMeasure (Icc a b)) := by
  rw [← lintegral_splitRegionDensity ha hb]
  calc
    _ ≤ ∫⁻ p, atTop.liminf (fun n : ℕ => gridDensity (n + shift) (Icc a b) p)
          ∂(volume.prod volume) :=
      lintegral_mono (splitRegionDensity_le_liminf_gridDensity ha hb shift)
    _ ≤ atTop.liminf (fun n : ℕ => ∫⁻ p, gridDensity (n + shift) (Icc a b) p
          ∂(volume.prod volume)) :=
      lintegral_liminf_le (fun n => measurable_gridDensity (n + shift) (Icc a b))
    _ ≤ _ := Filter.liminf_le_liminf (by
      filter_upwards [(tendsto_add_atTop_nat shift).eventually eventually_binaryLeafMass_ne_zero]
        with n hn
      exact lintegral_gridDensity hn measurableSet_Icc)

/-! ## Identification of the limit law -/

private theorem ae_longestChordLaw_mem :
    ∀ᵐ x ∂longestChordLaw, x ∈ Ioo (1 / 3 : ℝ) (1 / 2) := by
  rw [ae_iff]
  change longestChordLaw (Ioo (1 / 3 : ℝ) (1 / 2))ᶜ = 0
  rw [longestChordLaw, withDensity_apply _ measurableSet_Ioo.compl]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with x hx
  by_cases h : x ∈ Icc (1 / 3 : ℝ) (1 / 2)
  · have he : x = 1 / 3 ∨ x = 1 / 2 := by
      by_contra! hne
      exact hx ⟨lt_of_le_of_ne h.1 hne.1.symm, lt_of_le_of_ne h.2 hne.2⟩
    rw [longestChordDensity, indicator_of_mem h]
    rcases he with rfl | rfl <;> norm_num
  · rw [longestChordDensity, indicator_of_notMem h, ENNReal.ofReal_zero]
    rfl

private theorem isProbabilityMeasure_longestChordLaw : IsProbabilityMeasure longestChordLaw :=
  ⟨longestChordLaw_univ⟩

private theorem eq_longestChordLaw_of_Icc_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ a b : ℝ, 1 / 3 < a → a < b → b < 1 / 2 →
      longestChordLaw (Icc a b) ≤ μ (Icc a b)) : μ = longestChordLaw := by
  let := isProbabilityMeasure_longestChordLaw
  let : NullSingletonClass longestChordLaw := by unfold longestChordLaw; infer_instance
  have hIcc (a b : ℝ) (ha : 1 / 3 < a) (hb : b < 1 / 2) :
      longestChordLaw (Icc a b) ≤ μ (Icc a b) := by
    rcases lt_or_ge a b with hab | hab
    · exact h a b ha hab hb
    · rcases eq_or_lt_of_le hab with rfl | hba
      · simp
      · simp [Icc_eq_empty_of_lt hba]
  have hIoo (a b : ℝ) (ha : 1 / 3 ≤ a) (hb : b ≤ 1 / 2) :
      longestChordLaw (Ioo a b) ≤ μ (Ioo a b) := by
    rw [measurableSet_Ioo.measure_eq_iSup_isCompact longestChordLaw]
    refine iSup_le fun K => iSup_le fun hK => iSup_le fun hcomp => ?_
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hmin := hK (hcomp.sInf_mem hne)
      have hmax := hK (hcomp.sSup_mem hne)
      calc
        longestChordLaw K ≤ longestChordLaw (Icc (sInf K) (sSup K)) :=
          measure_mono fun x hx => ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
        _ ≤ μ (Icc (sInf K) (sSup K)) :=
          hIcc _ _ (ha.trans_lt hmin.1) (hmax.2.trans_le hb)
        _ ≤ μ (Ioo a b) := measure_mono fun _ hx =>
          ⟨hmin.1.trans_le hx.1, hx.2.trans_lt hmax.2⟩
  apply Measure.ext_of_Iic
  intro x
  have hlo : longestChordLaw (Iio x) ≤ μ (Iio x) := calc
    _ = longestChordLaw (Ioo (1 / 3) (min x (1 / 2))) := by
      rw [← Measure.measure_inter_eq_of_ae (s := Iio x) ae_longestChordLaw_mem]
      congr 1
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Iio, lt_min_iff]
      tauto
    _ ≤ μ (Ioo (1 / 3) (min x (1 / 2))) := hIoo _ _ le_rfl (min_le_right _ _)
    _ ≤ μ (Iio x) := measure_mono fun _ ht => ht.2.trans_le (min_le_left _ _)
  have hhi : longestChordLaw (Ioi x) ≤ μ (Ioi x) := calc
    _ = longestChordLaw (Ioo (max x (1 / 3)) (1 / 2)) := by
      rw [← Measure.measure_inter_eq_of_ae (s := Ioi x) ae_longestChordLaw_mem]
      congr 1
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi, max_lt_iff]
      tauto
    _ ≤ μ (Ioo (max x (1 / 3)) (1 / 2)) := hIoo _ _ (le_max_right _ _) le_rfl
    _ ≤ μ (Ioi x) := measure_mono fun _ ht => (le_max_left _ _).trans_lt ht.1
  apply le_antisymm
  · rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi]
    exact tsub_le_tsub_left hhi _
  · rw [← measure_congr (Iio_ae_eq_Iic (μ := longestChordLaw) (a := x))]
    exact hlo.trans (measure_mono Iio_subset_Iic_self)

/-- It suffices to obtain the lower bound on closed intervals strictly inside the support
along every fixed shift of the fair-binary dissection sequence. -/
private theorem longestChord_brownianTriangulation_of_liminf_Icc
    (h : ∀ (k : ℕ) (a b : ℝ), 1 / 3 < a → a < b → b < 1 / 2 →
      longestChordLaw (Icc a b) ≤ atTop.liminf (fun n : ℕ =>
        ((leafConditionedDissectionLaw binaryOffspring (n + k)).map
          longestChordContinuousMap).toMeasure (Icc a b))) :
    (uniformTriangulationLaw 2).map longestChord = longestChordLaw := by
  obtain ⟨k, hk⟩ := brownian_longestChord_limit
  rw [brownian_longestChord_map_eq]
  apply eq_longestChordLaw_of_Icc_le
  intro a b ha hab hb
  exact (h k a b ha hab hb).trans ((Filter.liminf_le_limsup).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hk isClosed_Icc))

/-- The Brownian longest chord has the density in (1.3). -/
theorem longestChord_brownianTriangulation :
    (uniformTriangulationLaw 2).map longestChord = longestChordLaw := by
  apply longestChord_brownianTriangulation_of_liminf_Icc
  exact fun k _ _ ha _ hb => liminf_binaryLongestChordLaw_Icc k ha hb

end TriangulatingStableLaminations.Proofs
