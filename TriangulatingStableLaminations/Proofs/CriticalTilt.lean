/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import Mathlib.Analysis.Analytic.RadiusLiminf
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Proofs: Remark 5.2
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TriangulatingStableLaminations.Proofs

/-- The weights of the size-biased series: `(k + 1) w (k + 1) x ^ k`. -/
@[expose] noncomputable def tiltedWeight (w : ℕ → ℝ≥0) (x : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * w (k + 1) * x ^ k

private theorem tiltedWeight_nonneg {w : ℕ → ℝ≥0} {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ tiltedWeight w x k := by
  unfold tiltedWeight
  positivity

/-- The real masses of a probability mass function sum to one. -/
theorem pmf_real_mass (μ : PMF ℕ) : HasSum (fun k : ℕ => (μ k).toReal) 1 := by
  have hs := ENNReal.summable_toReal μ.tsum_coe_ne_top
  convert hs.hasSum using 1
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]

private theorem pmf_real_mean_iff (μ : PMF ℕ) :
    BGW.StableTrees.IsCritical μ ↔ HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1 := by
  constructor
  · intro h
    have htop : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) ≠ ∞ := by rw [h]; exact ENNReal.one_ne_top
    have hs := ENNReal.summable_toReal htop
    have heq : (∑' k : ℕ, ((k : ℝ≥0∞) * μ k).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top
        (ENNReal.natCast_ne_top k) (μ.apply_ne_top k)), h, ENNReal.toReal_one]
    have hs' : HasSum (fun k : ℕ => ((k : ℝ≥0∞) * μ k).toReal) 1 := heq ▸ hs.hasSum
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using hs'
  · intro h
    unfold BGW.StableTrees.IsCritical
    rw [← ENNReal.toReal_eq_one_iff]
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top k) (μ.apply_ne_top k))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, h.tsum_eq]

private theorem tilted_normalization {w : ℕ → ℝ≥0} {b : ℝ} (hb : 0 ≤ b) {μ : PMF ℕ}
    (hμ : IsNodeOffspring w b μ) :
    0 < ∑' k : ℕ, tiltedWeight w b k ∧
      HasSum (tiltedWeight w b) (∑' k : ℕ, tiltedWeight w b k) := by
  let D := ∑' k : ℕ, tiltedWeight w b k
  have hform : (fun k : ℕ => (μ k).toReal) = fun k => tiltedWeight w b k / D := by
    funext k
    exact hμ k
  have hD0 : D ≠ 0 := by
    intro hD
    have hz : (fun k : ℕ => (μ k).toReal) = 0 := by
      rw [hform]
      funext k
      simp [hD]
    have hm := pmf_real_mass μ
    rw [hz] at hm
    simpa using hm.tsum_eq
  have hDnonneg : 0 ≤ D := tsum_nonneg (tiltedWeight_nonneg hb)
  have hdiv : Summable (fun k : ℕ => tiltedWeight w b k / D) := by
    rw [← hform]
    exact (pmf_real_mass μ).summable
  have hs : Summable (tiltedWeight w b) := by
    have := hdiv.mul_left D
    apply this.congr
    intro k
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hD0]
  exact ⟨lt_of_le_of_ne hDnonneg (Ne.symm hD0), hs.hasSum⟩

private theorem critical_of_tilted {w : ℕ → ℝ≥0} {b : ℝ} (hb : 0 ≤ b) {μ : PMF ℕ}
    (hμ : IsNodeOffspring w b μ) :
    BGW.StableTrees.IsCritical μ ↔ CriticalEquation w b := by
  obtain ⟨hD, hsum⟩ := tilted_normalization hb hμ
  let D := ∑' k : ℕ, tiltedWeight w b k
  change 0 < D at hD
  change HasSum (tiltedWeight w b) D at hsum
  rw [pmf_real_mean_iff]
  constructor
  · intro hcrit
    have hmean : HasSum (fun k : ℕ => (k : ℝ) * (tiltedWeight w b k / D)) 1 := by
      apply hcrit.congr_fun
      intro k
      rw [hμ]
      rfl
    have hnum : HasSum (fun k : ℕ => (k : ℝ) * tiltedWeight w b k) D := by
      have := hmean.mul_left D
      convert this using 1
      · funext k
        field_simp
      · exact (mul_one D).symm
    have hsub := hnum.sub hsum
    unfold CriticalEquation
    convert hsub using 1
    · funext k
      unfold tiltedWeight
      ring
    · exact (sub_self D).symm
  · intro hcrit
    have hnum : HasSum (fun k : ℕ => (k : ℝ) * tiltedWeight w b k) D := by
      have hadd := hcrit.add hsum
      convert hadd using 1
      · funext k
        unfold tiltedWeight
        ring
      · exact (zero_add D).symm
    have hmean : HasSum (fun k : ℕ => (k : ℝ) * (tiltedWeight w b k / D)) (D / D) := by
      have := hnum.div_const D
      convert this using 1
      funext k
      ring
    rw [div_self hD.ne'] at hmean
    apply hmean.congr_fun
    intro k
    rw [hμ]
    rfl


/-- The radius of convergence of the weight series is `weightRadius w`. -/
theorem weightSeries_radius (w : ℕ → ℝ≥0) :
    (FormalMultilinearSeries.ofScalars ℝ (fun k => (w k : ℝ))).radius = weightRadius w := by
  apply inv_injective
  rw [FormalMultilinearSeries.radius_inv_eq_limsup]
  unfold weightRadius
  simp only [inv_inv]
  congr 1
  funext k
  have hn : ‖FormalMultilinearSeries.ofScalars ℝ (fun k => (w k : ℝ)) k‖₊ = w k := by
    ext
    change ‖FormalMultilinearSeries.ofScalars ℝ (fun k => (w k : ℝ)) k‖ = (w k : ℝ)
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact Real.norm_of_nonneg (NNReal.coe_nonneg _)
  rw [hn, ENNReal.coe_rpow_of_nonneg _ (by positivity)]

/-- Every moment of the size-biased weights is summable inside the radius of convergence. -/
theorem summable_tiltedWeight_moment (w : ℕ → ℝ≥0) {x : ℝ} (hx : 0 ≤ x)
    (hxρ : ENNReal.ofReal x < weightRadius w) (d : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ d * tiltedWeight w x k) := by
  rw [← weightSeries_radius] at hxρ
  obtain ⟨r, hxr, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hxρ
  have hb := (FormalMultilinearSeries.ofScalars ℝ (fun k => (w k : ℝ))).summable_norm_mul_pow hrρ
  have hb' : Summable (fun k : ℕ => (w k : ℝ) * (r : ℝ) ^ k) := by
    apply hb.congr
    intro k
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  have hsucc : Summable (fun k : ℕ => (w (k + 1) : ℝ) * (r : ℝ) ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 hb'
  rw [ENNReal.ofReal_eq_coe_nnreal hx] at hxr
  have hxr' : x < (r : ℝ) := by exact_mod_cast hxr
  have hr : 0 < (r : ℝ) := hx.trans_lt hxr'
  let q := x / (r : ℝ)
  have hq : 0 ≤ q := div_nonneg hx hr.le
  have hq1 : q < 1 := (div_lt_one hr).2 hxr'
  have hqnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq]; exact hq1
  let C := ∑' k : ℕ, (w (k + 1) : ℝ) * (r : ℝ) ^ (k + 1)
  have hC (k : ℕ) : (w (k + 1) : ℝ) * (r : ℝ) ^ (k + 1) ≤ C := by
    apply le_hasSum hsucc.hasSum k
    intro j _
    positivity
  have hpoly : Summable (fun k : ℕ => (k : ℝ) ^ d * ((k : ℝ) + 1) * q ^ k) := by
    have hadd := (summable_pow_mul_geometric_of_norm_lt_one (d + 1) hqnorm).add
      (summable_pow_mul_geometric_of_norm_lt_one d hqnorm)
    apply hadd.congr
    intro k
    rw [pow_succ]
    ring
  have hmajor := hpoly.mul_left (C / (r : ℝ))
  apply Summable.of_nonneg_of_le (fun k => by unfold tiltedWeight; positivity) (fun k => ?_) hmajor
  have hw : (w (k + 1) : ℝ) * x ^ k ≤ C / (r : ℝ) * q ^ k := by
    calc
      (w (k + 1) : ℝ) * x ^ k =
          ((w (k + 1) : ℝ) * (r : ℝ) ^ (k + 1)) * (x ^ k / (r : ℝ) ^ (k + 1)) := by
            field_simp
      _ ≤ C * (x ^ k / (r : ℝ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right (hC k) (by positivity)
      _ = C / (r : ℝ) * q ^ k := by
        unfold q
        rw [div_pow]
        field_simp
        rw [pow_succ]
        ring
  calc
    (k : ℝ) ^ d * tiltedWeight w x k =
        ((k : ℝ) ^ d * ((k : ℝ) + 1)) * ((w (k + 1) : ℝ) * x ^ k) := by
          unfold tiltedWeight
          ring
    _ ≤ ((k : ℝ) ^ d * ((k : ℝ) + 1)) * (C / (r : ℝ) * q ^ k) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = C / (r : ℝ) * ((k : ℝ) ^ d * ((k : ℝ) + 1) * q ^ k) := by ring


/-- The sum of the size-biased weights at `x`. -/
@[expose] noncomputable def tiltedDen (w : ℕ → ℝ≥0) (x : ℝ) : ℝ :=
  ∑' k : ℕ, tiltedWeight w x k

private noncomputable def tiltedNum (w : ℕ → ℝ≥0) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * tiltedWeight w x k

private theorem summable_tiltedDen (w : ℕ → ℝ≥0) {x : ℝ} (hx : 0 ≤ x)
    (hxρ : ENNReal.ofReal x < weightRadius w) : Summable (tiltedWeight w x) := by
  simpa only [pow_zero, one_mul, tiltedDen] using summable_tiltedWeight_moment w hx hxρ 0

private theorem summable_tiltedNum (w : ℕ → ℝ≥0) {x : ℝ} (hx : 0 ≤ x)
    (hxρ : ENNReal.ofReal x < weightRadius w) :
    Summable (fun k : ℕ => (k : ℝ) * tiltedWeight w x k) := by
  simpa only [pow_one] using summable_tiltedWeight_moment w hx hxρ 1

private theorem psi_eq_num_div_den (w : ℕ → ℝ≥0) (x : ℝ) :
    Psi w x = tiltedNum w x / tiltedDen w x := by
  unfold Psi tiltedNum tiltedDen tiltedWeight
  exact congrArg₂ (· / ·) (tsum_congr fun k => by ring) (tsum_congr fun k => by ring)

/-- Inside the radius of convergence, the sum of the size-biased weights is positive when `w 1 ≠ 0`. -/
theorem tiltedDen_pos (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {x : ℝ} (hx : 0 ≤ x)
    (hxρ : ENNReal.ofReal x < weightRadius w) : 0 < tiltedDen w x := by
  apply (summable_tiltedDen w hx hxρ).tsum_pos (tiltedWeight_nonneg hx) 0
  unfold tiltedWeight
  simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
  positivity

private theorem psi_zero (w : ℕ → ℝ≥0) : Psi w 0 = 0 := by
  rw [psi_eq_num_div_den]
  have hzero : (fun k : ℕ => (k : ℝ) * tiltedWeight w 0 k) = 0 := by
    funext k
    cases k <;> simp [tiltedWeight]
  have hnum : tiltedNum w 0 = 0 := by
    change (∑' k : ℕ, (k : ℝ) * tiltedWeight w 0 k) = 0
    rw [hzero]
    exact tsum_zero
  rw [hnum, zero_div]

private theorem mean_eq_psi_of_tilted {w : ℕ → ℝ≥0} {b m : ℝ} {μ : PMF ℕ}
    (hμ : IsNodeOffspring w b μ) (hm : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) m) :
    Psi w b = m := by
  rw [← hm.tsum_eq, psi_eq_num_div_den]
  unfold tiltedNum tiltedDen
  rw [← tsum_div_const]
  apply tsum_congr
  intro k
  rw [hμ]
  unfold tiltedWeight
  ring

private theorem weightRadius_le_moment_radius (w : ℕ → ℝ≥0) (d : ℕ) :
    weightRadius w ≤ (FormalMultilinearSeries.ofScalars ℝ
      (fun k : ℕ => (k : ℝ) ^ d * ((k : ℝ) + 1) * w (k + 1))).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  apply FormalMultilinearSeries.le_radius_of_summable
  have hs := summable_tiltedWeight_moment w (x := (r : ℝ)) (NNReal.coe_nonneg r) (by simpa) d
  apply hs.congr
  intro k
  rw [FormalMultilinearSeries.ofScalars_norm]
  simp only [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  rw [Real.norm_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity)]
  unfold tiltedWeight
  ring

private theorem continuousOn_tilted_moment (w : ℕ → ℝ≥0) (hρ : 0 < weightRadius w) (d : ℕ) :
    ContinuousOn (fun x : ℝ => ∑' k : ℕ, (k : ℝ) ^ d * tiltedWeight w x k)
      {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} := by
  let c : ℕ → ℝ := fun k => (k : ℝ) ^ d * ((k : ℝ) + 1) * w (k + 1)
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hlow : weightRadius w ≤ p.radius := weightRadius_le_moment_radius w d
  have hp : 0 < p.radius := hρ.trans_le hlow
  have hc := (p.hasFPowerSeriesOnBall hp).continuousOn
  have hc' : ContinuousOn p.sum {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} := by
    apply hc.mono
    intro x hx
    rw [mem_eball_zero_iff, ← ofReal_norm, Real.norm_of_nonneg hx.1]
    exact hx.2.trans_le hlow
  have heq : p.sum = fun x : ℝ => ∑' k : ℕ, (k : ℝ) ^ d * tiltedWeight w x k := by
    funext x
    rw [show p.sum x = FormalMultilinearSeries.ofScalarsSum c x from rfl,
      FormalMultilinearSeries.ofScalars_sum_eq]
    apply tsum_congr
    intro k
    simp only [smul_eq_mul, c]
    unfold tiltedWeight
    ring
  rwa [heq] at hc'

private theorem continuousOn_tiltedDen (w : ℕ → ℝ≥0) (hρ : 0 < weightRadius w) :
    ContinuousOn (tiltedDen w) {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} := by
  change ContinuousOn (fun x : ℝ => ∑' k : ℕ, tiltedWeight w x k) _
  simpa only [pow_zero, one_mul] using continuousOn_tilted_moment w hρ 0

private theorem continuousOn_tiltedNum (w : ℕ → ℝ≥0) (hρ : 0 < weightRadius w) :
    ContinuousOn (tiltedNum w) {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} := by
  change ContinuousOn (fun x : ℝ => ∑' k : ℕ, (k : ℝ) * tiltedWeight w x k) _
  simpa only [pow_one] using continuousOn_tilted_moment w hρ 1

private theorem continuousOn_psi (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) (hρ : 0 < weightRadius w) :
    ContinuousOn (Psi w) {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} := by
  apply ContinuousOn.congr ((continuousOn_tiltedNum w hρ).div (continuousOn_tiltedDen w hρ)
    (fun x hx => (tiltedDen_pos w h1 hx.1 hx.2).ne'))
  intro x hx
  exact psi_eq_num_div_den w x


private theorem crossPower_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (k j : ℕ) :
    0 ≤ ((k : ℝ) - (j : ℝ)) * (y ^ k * x ^ j - x ^ k * y ^ j) := by
  rcases le_total j k with hjk | hkj
  · have hc : 0 ≤ (k : ℝ) - (j : ℝ) := by
      rw [← Nat.cast_sub hjk]
      positivity
    apply mul_nonneg hc
    have hp : x ^ k * y ^ j ≤ y ^ k * x ^ j := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      calc
        x ^ (j + d) * y ^ j = (x ^ j * y ^ j) * x ^ d := by rw [pow_add]; ring
        _ ≤ (x ^ j * y ^ j) * y ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le d)
          (mul_nonneg (pow_nonneg hx _) (pow_nonneg (hx.trans hxy.le) _))
        _ = y ^ (j + d) * x ^ j := by rw [pow_add]; ring
    linarith
  · have hc : (k : ℝ) - (j : ℝ) ≤ 0 := by
      have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
      linarith
    apply mul_nonneg_of_nonpos_of_nonpos hc
    have hp : y ^ k * x ^ j ≤ x ^ k * y ^ j := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      calc
        y ^ k * x ^ (k + d) = (x ^ k * y ^ k) * x ^ d := by rw [pow_add]; ring
        _ ≤ (x ^ k * y ^ k) * y ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le d)
          (mul_nonneg (pow_nonneg hx _) (pow_nonneg (hx.trans hxy.le) _))
        _ = x ^ k * y ^ (k + d) := by rw [pow_add]; ring
    linarith

private theorem crossTerm_nonneg (w : ℕ → ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (k j : ℕ) :
    0 ≤ ((k : ℝ) - (j : ℝ)) *
      (tiltedWeight w y k * tiltedWeight w x j - tiltedWeight w x k * tiltedWeight w y j) := by
  have hc : 0 ≤ (((k : ℝ) + 1) * w (k + 1)) * (((j : ℝ) + 1) * w (j + 1)) := by positivity
  calc
    ((k : ℝ) - (j : ℝ)) *
        (tiltedWeight w y k * tiltedWeight w x j - tiltedWeight w x k * tiltedWeight w y j) =
      ((((k : ℝ) + 1) * w (k + 1)) * (((j : ℝ) + 1) * w (j + 1))) *
        (((k : ℝ) - (j : ℝ)) * (y ^ k * x ^ j - x ^ k * y ^ j)) := by
          unfold tiltedWeight
          ring
    _ ≥ 0 := mul_nonneg hc (crossPower_nonneg hx hxy k j)

private theorem crossPower_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) {k : ℕ} (hk : 0 < k) :
    0 < ((k : ℝ) - (0 : ℕ)) * (y ^ k * x ^ (0 : ℕ) - x ^ k * y ^ (0 : ℕ)) := by
  simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one]
  exact mul_pos (by exact_mod_cast hk) (sub_pos.mpr (pow_lt_pow_left₀ hxy hx hk.ne'))

private theorem crossTerm_pos (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) {k : ℕ} (hk : 0 < k) (hw : w (k + 1) ≠ 0) :
    0 < ((k : ℝ) - (0 : ℕ)) *
      (tiltedWeight w y k * tiltedWeight w x 0 - tiltedWeight w x k * tiltedWeight w y 0) := by
  have hc : 0 < (((k : ℝ) + 1) * w (k + 1)) * (((0 : ℕ) + 1) * w (0 + 1)) := by
    simp only [Nat.cast_zero, zero_add]
    positivity
  calc
    ((k : ℝ) - (0 : ℕ)) *
        (tiltedWeight w y k * tiltedWeight w x 0 - tiltedWeight w x k * tiltedWeight w y 0) =
      ((((k : ℝ) + 1) * w (k + 1)) * (((0 : ℕ) + 1) * w (0 + 1))) *
        (((k : ℝ) - (0 : ℕ)) * (y ^ k * x ^ (0 : ℕ) - x ^ k * y ^ (0 : ℕ))) := by
          unfold tiltedWeight
          ring
    _ > 0 := mul_pos hc (crossPower_pos hx hxy hk)

private theorem strictMonoOn_psi (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0)
    (h2 : ∃ k, 2 ≤ k ∧ w k ≠ 0) :
    StrictMonoOn (Psi w) {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} := by
  intro x hx y hy hxy
  obtain ⟨K, hK, hKw⟩ := h2
  let k := K - 1
  have hk : 0 < k := Nat.sub_pos_of_lt (by omega : 1 < K)
  have hkK : k + 1 = K := Nat.sub_add_cancel (by omega : 1 ≤ K)
  have hkw : w (k + 1) ≠ 0 := by rw [hkK]; exact hKw
  rw [psi_eq_num_div_den, psi_eq_num_div_den]
  apply (div_lt_div_iff₀ (tiltedDen_pos w h1 hx.1 hx.2)
    (tiltedDen_pos w h1 hy.1 hy.2)).2
  have hdx := summable_tiltedDen w hx.1 hx.2
  have hdy := summable_tiltedDen w hy.1 hy.2
  have hnx := summable_tiltedNum w hx.1 hx.2
  have hny := summable_tiltedNum w hy.1 hy.2
  have hPx : HasSum (fun z : ℕ × ℕ =>
      (z.1 : ℝ) * tiltedWeight w y z.1 * tiltedWeight w x z.2)
      (tiltedNum w y * tiltedDen w x) := by
    exact hny.hasSum.mul hdx.hasSum (hny.mul_of_nonneg hdx
      (fun n => mul_nonneg (Nat.cast_nonneg n) (tiltedWeight_nonneg hy.1 n)) (tiltedWeight_nonneg hx.1))
  have hPx' : HasSum (fun z : ℕ × ℕ =>
      (z.2 : ℝ) * tiltedWeight w x z.1 * tiltedWeight w y z.2)
      (tiltedNum w y * tiltedDen w x) := by
    convert hdx.hasSum.mul hny.hasSum (hdx.mul_of_nonneg hny
      (tiltedWeight_nonneg hx.1) (fun n => mul_nonneg (Nat.cast_nonneg n) (tiltedWeight_nonneg hy.1 n))) using 1
    · funext z
      ring
    · change tiltedNum w y * tiltedDen w x = tiltedDen w x * tiltedNum w y
      ring
  have hPy : HasSum (fun z : ℕ × ℕ =>
      (z.1 : ℝ) * tiltedWeight w x z.1 * tiltedWeight w y z.2)
      (tiltedNum w x * tiltedDen w y) := by
    exact hnx.hasSum.mul hdy.hasSum (hnx.mul_of_nonneg hdy
      (fun n => mul_nonneg (Nat.cast_nonneg n) (tiltedWeight_nonneg hx.1 n)) (tiltedWeight_nonneg hy.1))
  have hPy' : HasSum (fun z : ℕ × ℕ =>
      (z.2 : ℝ) * tiltedWeight w y z.1 * tiltedWeight w x z.2)
      (tiltedNum w x * tiltedDen w y) := by
    convert hdy.hasSum.mul hnx.hasSum (hdy.mul_of_nonneg hnx
      (tiltedWeight_nonneg hy.1) (fun n => mul_nonneg (Nat.cast_nonneg n) (tiltedWeight_nonneg hx.1 n))) using 1
    · funext z
      ring
    · change tiltedNum w x * tiltedDen w y = tiltedDen w y * tiltedNum w x
      ring
  have hs : HasSum (fun z : ℕ × ℕ => ((z.1 : ℝ) - (z.2 : ℝ)) *
      (tiltedWeight w y z.1 * tiltedWeight w x z.2 -
        tiltedWeight w x z.1 * tiltedWeight w y z.2))
      (2 * (tiltedNum w y * tiltedDen w x - tiltedNum w x * tiltedDen w y)) := by
    convert ((hPx.sub hPy).sub hPy').add hPx' using 1
    · funext z
      ring
    · ring
  have hpos : 0 < ∑' z : ℕ × ℕ, ((z.1 : ℝ) - (z.2 : ℝ)) *
      (tiltedWeight w y z.1 * tiltedWeight w x z.2 -
        tiltedWeight w x z.1 * tiltedWeight w y z.2) := by
    apply hs.summable.tsum_pos (fun z => crossTerm_nonneg w hx.1 hxy z.1 z.2) (k, 0)
    exact crossTerm_pos w h1 hx.1 hxy hk hkw
  rw [hs.tsum_eq] at hpos
  linarith

/-- Remark 5.2: the function `Ψ` is null at `0`, continuous and increasing on `[0,ρ)`, if `w(1) > 0`
and `w(k) > 0` for some `k ≥ 2`. -/
theorem remark5_2_Psi (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) (h2 : ∃ k, 2 ≤ k ∧ w k ≠ 0) :
    Psi w 0 = 0 ∧ ContinuousOn (Psi w) {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} ∧
      StrictMonoOn (Psi w) {x | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} := by
  refine ⟨psi_zero w, ?_, strictMonoOn_psi w h1 h2⟩
  by_cases hρ : weightRadius w = 0
  · have he : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w} = ∅ := by
      ext x
      simp [hρ]
    rw [he]
    exact continuousOn_empty (f := Psi w)
  · exact continuousOn_psi w h1 (pos_iff_ne_zero.mpr hρ)


private theorem hasSum_mean_tilted {w : ℕ → ℝ≥0} {x : ℝ} (hx : 0 ≤ x)
    (hxρ : ENNReal.ofReal x < weightRadius w) {μ : PMF ℕ} (hμ : IsNodeOffspring w x μ) :
    HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) (Psi w x) := by
  rw [psi_eq_num_div_den]
  change HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal)
    ((∑' k : ℕ, (k : ℝ) * tiltedWeight w x k) / tiltedDen w x)
  have hs := (summable_tiltedNum w hx hxρ).hasSum.div_const (tiltedDen w x)
  apply hs.congr_fun
  intro k
  rw [hμ]
  change (k : ℝ) * (tiltedWeight w x k / tiltedDen w x) =
    (k : ℝ) * tiltedWeight w x k / tiltedDen w x
  ring

private noncomputable def tiltedMass (w : ℕ → ℝ≥0) (x : ℝ) (k : ℕ) : ℝ≥0 :=
  (k + 1) * w (k + 1) * x.toNNReal ^ k

private theorem coe_tiltedMass (w : ℕ → ℝ≥0) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (tiltedMass w x k : ℝ) = tiltedWeight w x k := by
  simp [tiltedMass, tiltedWeight, Real.coe_toNNReal x hx]

private theorem exists_nodeOffspring (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {x : ℝ}
    (hx : 0 ≤ x) (hxρ : ENNReal.ofReal x < weightRadius w) :
    ∃ μ : PMF ℕ, IsNodeOffspring w x μ := by
  let f : ℕ → ℝ≥0 := tiltedMass w x
  let T : ℝ≥0 := ∑' k, f k
  have hfs : Summable f := by
    apply NNReal.summable_coe.mp
    have hs := summable_tiltedDen w hx hxρ
    apply hs.congr
    intro k
    exact (coe_tiltedMass w hx k).symm
  have hT : (T : ℝ) = tiltedDen w x := by
    rw [NNReal.coe_tsum]
    apply tsum_congr
    intro k
    exact coe_tiltedMass w hx k
  have hTpos : 0 < T := by
    rw [← NNReal.coe_pos, hT]
    exact tiltedDen_pos w h1 hx hxρ
  let e : ℕ → ℝ≥0∞ := fun k => (f k : ℝ≥0∞)
  have he : ∑' k, e k = (T : ℝ≥0∞) := by
    rw [ENNReal.coe_tsum hfs]
  have he0 : ∑' k, e k ≠ 0 := by rw [he]; exact ENNReal.coe_ne_zero.mpr hTpos.ne'
  have hetop : ∑' k, e k ≠ ∞ := by rw [he]; exact ENNReal.coe_ne_top
  let μ := PMF.normalize e he0 hetop
  refine ⟨μ, fun k => ?_⟩
  rw [PMF.normalize_apply, he]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal, e]
  rw [coe_tiltedMass w hx, hT]
  rfl

private theorem nonzero_weight_of_pos_num (w : ℕ → ℝ≥0) {x : ℝ} (_hx : 0 < x)
    (hn : 0 < tiltedNum w x) : ∃ k, 2 ≤ k ∧ w k ≠ 0 := by
  by_contra h
  push Not at h
  have hz : tiltedNum w x = 0 := by
    change (∑' k : ℕ, (k : ℝ) * tiltedWeight w x k) = 0
    have he : (fun k : ℕ => (k : ℝ) * tiltedWeight w x k) = 0 := by
      funext k
      cases k with
      | zero => simp
      | succ k =>
        have hw : w (k + 1 + 1) = 0 := h (k + 2) (by omega)
        simp [tiltedWeight, hw]
    rw [he]
    exact tsum_zero
  linarith

private theorem higher_weight_of_psi_pos (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {x m : ℝ}
    (hx : 0 ≤ x) (hxρ : ENNReal.ofReal x < weightRadius w) (hm : 0 < m)
    (hmψ : m < Psi w x) : ∃ k, 2 ≤ k ∧ w k ≠ 0 := by
  have hxpos : 0 < x := by
    apply lt_of_le_of_ne hx
    intro h
    subst x
    rw [psi_zero] at hmψ
    linarith
  have hn : 0 < tiltedNum w x := by
    rw [psi_eq_num_div_den] at hmψ
    have hd := tiltedDen_pos w h1 hx hxρ
    have := (lt_div_iff₀ hd).mp hmψ
    nlinarith
  exact nonzero_weight_of_pos_num w hxpos hn


private noncomputable def criticalTerm (w : ℕ → ℝ≥0) (x : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * ((k : ℝ) - 1) * w (k + 1) * x ^ k

private noncomputable def tailCritical (w : ℕ → ℝ≥0) (x : ℝ) (k : ℕ) : ℝ :=
  criticalTerm w x (k + 2)

private noncomputable def tailSum (w : ℕ → ℝ≥0) (x : ℝ) : ℝ :=
  ∑' k : ℕ, tailCritical w x k

private theorem tailCritical_nonneg {w : ℕ → ℝ≥0} {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ tailCritical w x k := by
  have hk : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) - 1 := by
    push_cast
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  unfold tailCritical criticalTerm
  positivity

private theorem summable_moments_of_tail (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 ≤ b)
    (ht : Summable (tailCritical w b)) :
    Summable (tiltedWeight w b) ∧ Summable (fun k : ℕ => (k : ℝ) * tiltedWeight w b k) := by
  have haTail : Summable (fun k : ℕ => tiltedWeight w b (k + 2)) := by
    apply Summable.of_nonneg_of_le (fun k => tiltedWeight_nonneg hb (k + 2)) (fun k => ?_) ht
    let n := k + 2
    have hn : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      dsimp [n]
      push_cast
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hc : 0 ≤ (((n : ℝ) + 1) * w (n + 1) * b ^ n) := by positivity
    calc
      tiltedWeight w b (k + 2) = (((n : ℝ) + 1) * w (n + 1) * b ^ n) * 1 := by
        unfold tiltedWeight
        dsimp [n]
        ring
      _ ≤ (((n : ℝ) + 1) * w (n + 1) * b ^ n) * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hn hc
      _ = tailCritical w b k := by
        unfold tailCritical criticalTerm
        dsimp [n]
        ring
  have hnTail : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * tiltedWeight w b (k + 2)) := by
    apply Summable.of_nonneg_of_le
      (fun k => mul_nonneg (Nat.cast_nonneg _) (tiltedWeight_nonneg hb _)) (fun k => ?_)
      (ht.mul_left (2 : ℝ))
    let n := k + 2
    have hn : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
      dsimp [n]
      push_cast
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hc : 0 ≤ (((n : ℝ) + 1) * w (n + 1) * b ^ n) := by positivity
    calc
      ((k + 2 : ℕ) : ℝ) * tiltedWeight w b (k + 2) =
          (((n : ℝ) + 1) * w (n + 1) * b ^ n) * (n : ℝ) := by
        unfold tiltedWeight
        dsimp [n]
        ring
      _ ≤ (((n : ℝ) + 1) * w (n + 1) * b ^ n) * (2 * ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hn hc
      _ = 2 * tailCritical w b k := by
        unfold tailCritical criticalTerm
        dsimp [n]
        ring
  refine ⟨(summable_nat_add_iff 2).1 haTail, (summable_nat_add_iff 2).1 ?_⟩
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hnTail

private theorem hasSum_criticalTerm_of_moments {w : ℕ → ℝ≥0} {b : ℝ}
    (hd : Summable (tiltedWeight w b))
    (hn : Summable (fun k : ℕ => (k : ℝ) * tiltedWeight w b k)) :
    HasSum (criticalTerm w b) (tiltedNum w b - tiltedDen w b) := by
  have hs := hn.hasSum.sub hd.hasSum
  unfold tiltedNum tiltedDen
  convert hs using 1
  funext k
  unfold criticalTerm tiltedWeight
  ring

private theorem criticalEquation_iff_num_eq_den {w : ℕ → ℝ≥0} {b : ℝ}
    (hd : Summable (tiltedWeight w b))
    (hn : Summable (fun k : ℕ => (k : ℝ) * tiltedWeight w b k)) :
    CriticalEquation w b ↔ tiltedNum w b = tiltedDen w b := by
  have hs := hasSum_criticalTerm_of_moments hd hn
  constructor
  · intro hc
    have heq := hc.unique hs
    change 0 = tiltedNum w b - tiltedDen w b at heq
    linarith
  · intro heq
    change HasSum (fun k : ℕ => ((k : ℝ) + 1) * ((k : ℝ) - 1) * w (k + 1) * b ^ k) 0
    change HasSum (criticalTerm w b) (tiltedNum w b - tiltedDen w b) at hs
    rw [heq, sub_self] at hs
    exact hs

private theorem psi_eq_one_of_critical (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {b : ℝ} (hb : 0 ≤ b)
    (hc : CriticalEquation w b) : Psi w b = 1 := by
  obtain ⟨hd, hn⟩ := summable_moments_of_tail w hb ((summable_nat_add_iff 2).2 hc.summable)
  have heq := (criticalEquation_iff_num_eq_den hd hn).1 hc
  have hpos : 0 < tiltedDen w b := by
    apply hd.tsum_pos (tiltedWeight_nonneg hb) 0
    unfold tiltedWeight
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    positivity
  rw [psi_eq_num_div_den, heq, div_self hpos.ne']

private theorem critical_of_psi_eq_one (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {b : ℝ}
    (hb : 0 ≤ b) (hbρ : ENNReal.ofReal b < weightRadius w) (hp : Psi w b = 1) :
    CriticalEquation w b := by
  have hd := summable_tiltedDen w hb hbρ
  have hn := summable_tiltedNum w hb hbρ
  apply (criticalEquation_iff_num_eq_den hd hn).2
  have hpos := tiltedDen_pos w h1 hb hbρ
  rw [psi_eq_num_div_den, div_eq_one_iff_eq hpos.ne'] at hp
  exact hp

private theorem num_sub_den_eq_tail (w : ℕ → ℝ≥0) {x : ℝ}
    (hd : Summable (tiltedWeight w x))
    (hn : Summable (fun k : ℕ => (k : ℝ) * tiltedWeight w x k)) :
    tiltedNum w x - tiltedDen w x = tailSum w x - w 1 := by
  have hg := hasSum_criticalTerm_of_moments hd hn
  have ht : Summable (tailCritical w x) := (summable_nat_add_iff 2).2 hg.summable
  have ht' := (hasSum_nat_add_iff 2).1 ht.hasSum
  have he : (∑ i ∈ Finset.range 2, criticalTerm w x i) = -(w 1 : ℝ) := by
    norm_num [Finset.sum_range_succ, criticalTerm]
  rw [he] at ht'
  have heq := hg.unique ht'
  change tiltedNum w x - tiltedDen w x = tailSum w x + -(w 1 : ℝ) at heq
  exact heq.trans (by ring)

private theorem tailSum_le_weight_one (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {x : ℝ}
    (hx : 0 ≤ x) (hxρ : ENNReal.ofReal x < weightRadius w) (hp : Psi w x < 1) :
    tailSum w x ≤ w 1 := by
  have hd := summable_tiltedDen w hx hxρ
  have hn := summable_tiltedNum w hx hxρ
  have hpos := tiltedDen_pos w h1 hx hxρ
  rw [psi_eq_num_div_den, div_lt_one hpos] at hp
  have heq := num_sub_den_eq_tail w hd hn
  change tailSum w x ≤ (w 1 : ℝ)
  linarith

private theorem summable_tiltedDen_mono {w : ℕ → ℝ≥0} {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : Summable (tiltedWeight w y)) : Summable (tiltedWeight w x) := by
  apply Summable.of_nonneg_of_le (tiltedWeight_nonneg hx) (fun k => ?_) hy
  unfold tiltedWeight
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) (by positivity)

private theorem tendsto_psi_left_of_summable (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {b : ℝ}
    (hb : 0 < b) (hd : Summable (tiltedWeight w b))
    (hn : Summable (fun k : ℕ => (k : ℝ) * tiltedWeight w b k)) :
    Tendsto (Psi w) (𝓝[<] b) (𝓝 (Psi w b)) := by
  have hcD : ContinuousOn (tiltedDen w) (Set.Icc 0 b) := by
    change ContinuousOn (fun x : ℝ => ∑' k : ℕ, tiltedWeight w x k) _
    apply continuousOn_tsum (fun k => by unfold tiltedWeight; fun_prop) hd
    intro k x hx
    rw [Real.norm_of_nonneg (tiltedWeight_nonneg hx.1 k)]
    unfold tiltedWeight
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 k) (by positivity)
  have hcN : ContinuousOn (tiltedNum w) (Set.Icc 0 b) := by
    change ContinuousOn (fun x : ℝ => ∑' k : ℕ, (k : ℝ) * tiltedWeight w x k) _
    apply continuousOn_tsum (fun k => by unfold tiltedWeight; fun_prop) hn
    intro k x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (tiltedWeight_nonneg hx.1 k))]
    have hpow := pow_le_pow_left₀ hx.1 hx.2 k
    unfold tiltedWeight
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (Nat.cast_nonneg k)
  have hc : ContinuousOn (Psi w) (Set.Icc 0 b) := by
    apply ContinuousOn.congr (hcN.div hcD (fun x hx => ?_))
    · intro x hx
      exact psi_eq_num_div_den w x
    · have hs := summable_tiltedDen_mono hx.1 hx.2 hd
      apply ne_of_gt
      apply hs.tsum_pos (tiltedWeight_nonneg hx.1) 0
      unfold tiltedWeight
      simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
      positivity
  have hs : Set.Icc 0 b ∈ 𝓝[<] b := by
    apply mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)))
    intro x hx
    exact ⟨hx.2.le, hx.1.le⟩
  exact (hc b ⟨hb.le, le_rfl⟩).mono_of_mem_nhdsWithin hs


private theorem ofReal_le_weightRadius_of_summable (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 ≤ b)
    (hs : Summable (tiltedWeight w b)) : ENNReal.ofReal b ≤ weightRadius w := by
  have hsucc : Summable (fun k : ℕ => (w (k + 1) : ℝ) * b ^ (k + 1)) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hs.mul_left b)
    have hk : b ≤ ((k : ℝ) + 1) * b := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hb
      nlinarith
    calc
      (w (k + 1) : ℝ) * b ^ (k + 1) = ((w (k + 1) : ℝ) * b ^ k) * b := by ring
      _ ≤ ((w (k + 1) : ℝ) * b ^ k) * (((k : ℝ) + 1) * b) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      _ = b * tiltedWeight w b k := by unfold tiltedWeight; ring
  have hbase : Summable (fun k : ℕ => (w k : ℝ) * b ^ k) := (summable_nat_add_iff 1).1 hsucc
  by_contra h
  have hlt : weightRadius w < ENNReal.ofReal b := lt_of_not_ge h
  rw [← weightSeries_radius] at hlt
  have hbnn : ‖b‖ₑ = ENNReal.ofReal b := by rw [← ofReal_norm, Real.norm_of_nonneg hb]
  rw [← hbnn] at hlt
  have hn := (FormalMultilinearSeries.ofScalars ℝ (fun k => (w k : ℝ))).not_summable_norm_of_radius_lt_nnnorm hlt
  apply hn
  apply hbase.congr
  intro k
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (NNReal.coe_nonneg _),
    Real.norm_of_nonneg hb]

private theorem critical_root_property (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {b : ℝ}
    (hb : 0 < b) (hc : CriticalEquation w b) :
    ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w ∧ 1 - ε < Psi w x := by
  obtain ⟨hd, hn⟩ := summable_moments_of_tail w hb.le ((summable_nat_add_iff 2).2 hc.summable)
  have hbρ := ofReal_le_weightRadius_of_summable w hb.le hd
  have hlim := tendsto_psi_left_of_summable w h1 hb hd hn
  rw [psi_eq_one_of_critical w h1 hb.le hc] at hlim
  intro ε hε
  have hev : ∀ᶠ x : ℝ in 𝓝[<] b, 1 - ε < Psi w x :=
    (tendsto_order.1 hlim).1 (1 - ε) (by linarith)
  have hmem : Set.Iio b ∩ Set.Ioi 0 ∈ 𝓝[<] b :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb))
  obtain ⟨x, hxε, hxb, hx0⟩ := (hev.and hmem).exists
  refine ⟨x, hx0.le, ?_, hxε⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff hb).2 hxb).trans_le hbρ

private theorem no_critical_root_lt (w : ℕ → ℝ≥0) (h3 : ∃ k, 3 ≤ k ∧ w k ≠ 0)
    {b b' : ℝ} (hb : 0 < b) (_hb' : 0 < b') (hbb' : b < b')
    (hc : CriticalEquation w b) (hc' : CriticalEquation w b') : False := by
  obtain ⟨K, hK, hKw⟩ := h3
  let k := K - 1
  have hk : 2 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  have hkK : k + 1 = K := Nat.sub_add_cancel (by omega : 1 ≤ K)
  have hkw : w (k + 1) ≠ 0 := by rw [hkK]; exact hKw
  have hle (j : ℕ) : criticalTerm w b j ≤ criticalTerm w b' j := by
    by_cases hj : 2 ≤ j
    · have hcj : 0 ≤ ((j : ℝ) + 1) * ((j : ℝ) - 1) * w (j + 1) := by
        have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hbb'.le j) hcj
    · have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl <;> norm_num [criticalTerm]
  have hlt : criticalTerm w b k < criticalTerm w b' k := by
    have hcj : 0 < ((k : ℝ) + 1) * ((k : ℝ) - 1) * w (k + 1) := by
      have hk' : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      positivity
    unfold criticalTerm
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hbb' hb.le hk0) hcj
  have hsc : Summable (criticalTerm w b) := hc.summable
  have hsc' : Summable (criticalTerm w b') := hc'.summable
  have hs := Summable.tsum_lt_tsum hle hlt hsc hsc'
  have hcv : (∑' k, criticalTerm w b k) = 0 := hc.tsum_eq
  have hcv' : (∑' k, criticalTerm w b' k) = 0 := hc'.tsum_eq
  rw [hcv, hcv'] at hs
  exact lt_irrefl 0 hs


private theorem radius_ne_top_of_psi_lt_one (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0)
    (h3 : ∃ k, 3 ≤ k ∧ w k ≠ 0)
    (hp : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < weightRadius w → Psi w x < 1) :
    weightRadius w ≠ ∞ := by
  intro htop
  obtain ⟨K, hK, hKw⟩ := h3
  let j := K - 3
  have hjK : j + 2 = K - 1 := by omega
  let c : ℝ := (((K - 1 : ℕ) : ℝ) + 1) * (((K - 1 : ℕ) : ℝ) - 1) * w K
  have hc : 0 < c := by
    have hK' : (1 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < K - 1)
    have hw : (0 : ℝ) < w K := by exact_mod_cast (pos_iff_ne_zero.mpr hKw)
    dsimp [c]
    positivity
  let x : ℝ := (w 1 : ℝ) / c + 1
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : 1 ≤ x := by
    dsimp [x]
    have hnn : 0 ≤ (w 1 : ℝ) / c := by positivity
    linarith
  have hxρ : ENNReal.ofReal x < weightRadius w := by rw [htop]; exact ENNReal.ofReal_lt_top
  have htBound := tailSum_le_weight_one w h1 hx0.le hxρ (hp x hx0.le hxρ)
  have hd := summable_tiltedDen w hx0.le hxρ
  have hn := summable_tiltedNum w hx0.le hxρ
  have ht : Summable (tailCritical w x) :=
    (summable_nat_add_iff 2).2 (hasSum_criticalTerm_of_moments hd hn).summable
  have hle : tailCritical w x j ≤ tailSum w x :=
    le_hasSum ht.hasSum j (fun i _ => tailCritical_nonneg hx0.le i)
  have hpow : x ≤ x ^ (K - 1) := le_self_pow₀ hx1 (by omega)
  have hcx : c * x ≤ tailCritical w x j := by
    calc
      c * x ≤ c * x ^ (K - 1) := mul_le_mul_of_nonneg_left hpow hc.le
      _ = tailCritical w x j := by
        unfold tailCritical criticalTerm
        simp only [hjK, show K - 1 + 1 = K by omega]
        dsimp [c]
  have hcx' : c * x = (w 1 : ℝ) + c := by
    dsimp [x]
    field_simp
  change tailSum w x ≤ (w 1 : ℝ) at htBound
  linarith

private theorem summable_tail_at_toReal_radius (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0)
    (hρ : weightRadius w ≠ 0) (htop : weightRadius w ≠ ∞)
    (hp : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < weightRadius w → Psi w x < 1) :
    Summable (tailCritical w (weightRadius w).toReal) := by
  let R := (weightRadius w).toReal
  have hR : 0 < R := ENNReal.toReal_pos hρ htop
  have hxρ {x : ℝ} (hx : 0 ≤ x) (hxR : x < R) : ENNReal.ofReal x < weightRadius w := by
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hxR
  apply summable_of_sum_range_le (tailCritical_nonneg hR.le)
  intro n
  let F : ℝ → ℝ := fun x => ∑ k ∈ Finset.range n, tailCritical w x k
  have hFc : Continuous F := by
    unfold F tailCritical criticalTerm
    fun_prop
  have hlim : Tendsto F (𝓝[<] R) (𝓝 (F R)) := hFc.continuousAt.continuousWithinAt
  have hmem : Set.Iio R ∩ Set.Ioi 0 ∈ 𝓝[<] R :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR))
  have hev : ∀ᶠ x : ℝ in 𝓝[<] R, F x ≤ (w 1 : ℝ) := by
    filter_upwards [hmem] with x hx
    have hxρ' := hxρ hx.2.le hx.1
    have hd := summable_tiltedDen w hx.2.le hxρ'
    have hn := summable_tiltedNum w hx.2.le hxρ'
    have ht : Summable (tailCritical w x) :=
      (summable_nat_add_iff 2).2 (hasSum_criticalTerm_of_moments hd hn).summable
    have hsum : F x ≤ tailSum w x := by
      apply sum_le_hasSum (Finset.range n) (fun i _ => tailCritical_nonneg hx.2.le i) ht.hasSum
    exact hsum.trans (tailSum_le_weight_one w h1 hx.2.le hxρ' (hp x hx.2.le hxρ'))
  exact le_of_tendsto hlim hev

private theorem exists_endpoint_root (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0)
    (h3 : ∃ k, 3 ≤ k ∧ w k ≠ 0) (hρ : weightRadius w ≠ 0)
    (hprop : ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w ∧
      1 - ε < Psi w x)
    (hp : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < weightRadius w → Psi w x < 1) :
    ∃ b : ℝ, 0 < b ∧ CriticalEquation w b := by
  have htop := radius_ne_top_of_psi_lt_one w h1 h3 hp
  let R := (weightRadius w).toReal
  have hR : 0 < R := ENNReal.toReal_pos hρ htop
  have hxρ {x : ℝ} (_hx : 0 ≤ x) (hxR : x < R) : ENNReal.ofReal x < weightRadius w := by
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hxR
  have ht : Summable (tailCritical w R) := summable_tail_at_toReal_radius w h1 hρ htop hp
  obtain ⟨hd, hn⟩ := summable_moments_of_tail w hR.le ht
  have hlim := tendsto_psi_left_of_summable w h1 hR hd hn
  have h2 : ∃ k, 2 ≤ k ∧ w k ≠ 0 := by
    obtain ⟨k, hk, hw⟩ := h3
    exact ⟨k, by omega, hw⟩
  have hmono := (strictMonoOn_psi w h1 h2).monotoneOn
  have hbelow {x : ℝ} (hx : 0 ≤ x) (hxρ' : ENNReal.ofReal x < weightRadius w) :
      Psi w x ≤ Psi w R := by
    have hxR : x < R := by
      have he : ENNReal.ofReal x < ENNReal.ofReal R := by rwa [ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).1 he
    have hm : Set.Iio R ∩ Set.Ioi x ∈ 𝓝[<] R :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hxR))
    apply ge_of_tendsto hlim
    filter_upwards [hm] with y hy
    have hy0 : 0 ≤ y := hx.trans hy.2.le
    have hyρ : ENNReal.ofReal y < weightRadius w := hxρ hy0 hy.1
    exact hmono ⟨hx, hxρ'⟩ ⟨hy0, hyρ⟩ hy.2.le
  have habove : Psi w R ≤ 1 := by
    apply le_of_tendsto hlim
    filter_upwards [inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR))] with x hx
    exact (hp x hx.2.le (hxρ hx.2.le hx.1)).le
  have hlow : 1 ≤ Psi w R := by
    by_contra hnot
    have hlt : Psi w R < 1 := lt_of_not_ge hnot
    obtain ⟨x, hx, hxρ', hpx⟩ := hprop ((1 - Psi w R) / 2) (by linarith)
    have hb := hbelow hx hxρ'
    linarith
  have hpR : Psi w R = 1 := le_antisymm habove hlow
  have hdpos : 0 < tiltedDen w R := by
    apply hd.tsum_pos (tiltedWeight_nonneg hR.le) 0
    unfold tiltedWeight
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    positivity
  rw [psi_eq_num_div_den, div_eq_one_iff_eq hdpos.ne'] at hpR
  exact ⟨R, hR, (criticalEquation_iff_num_eq_den hd hn).2 hpR⟩

/-- Remark 5.2: for every `m` in the interior of the range of `Ψ`, exactly one `b ∈ (0,ρ)` gives an
offspring law `μ` with mean `m`. -/
theorem remark5_2_mean (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) {m : ℝ} (hm : 0 < m)
    (hm' : ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w ∧ m < Psi w x) :
    ∃! b : ℝ, 0 < b ∧ ENNReal.ofReal b < weightRadius w ∧ ∃ μ : PMF ℕ, IsNodeOffspring w b μ ∧
      HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) m := by
  obtain ⟨x, hx, hxρ, hmx⟩ := hm'
  have hρ : 0 < weightRadius w := (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal x).trans_lt hxρ
  have h2 := higher_weight_of_psi_pos w h1 hx hxρ hm hmx
  have hsub : Set.Icc 0 x ⊆ {y : ℝ | 0 ≤ y ∧ ENNReal.ofReal y < weightRadius w} := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    exact (ENNReal.ofReal_le_ofReal hy.2).trans_lt hxρ
  have hc := (continuousOn_psi w h1 hρ).mono hsub
  have hmem : m ∈ Set.Icc (Psi w 0) (Psi w x) := by
    rw [psi_zero]
    exact ⟨hm.le, hmx.le⟩
  obtain ⟨b, hb, hbψ⟩ := intermediate_value_Icc hx hc hmem
  have hbρ : ENNReal.ofReal b < weightRadius w := (hsub hb).2
  have hbpos : 0 < b := by
    apply lt_of_le_of_ne hb.1
    intro hzero
    subst b
    rw [psi_zero] at hbψ
    linarith
  obtain ⟨μ, hμ⟩ := exists_nodeOffspring w h1 hb.1 hbρ
  have hmean : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) m := by
    have h := hasSum_mean_tilted hb.1 hbρ hμ
    rwa [hbψ] at h
  refine ⟨b, ⟨hbpos, hbρ, μ, hμ, hmean⟩, ?_⟩
  intro c hc
  obtain ⟨hcpos, hcρ, ν, hν, hmeanν⟩ := hc
  have hcψ : Psi w c = m := mean_eq_psi_of_tilted hν hmeanν
  exact ((strictMonoOn_psi w h1 h2).injOn (hsub hb) ⟨hcpos.le, hcρ⟩
    (hbψ.trans hcψ.symm)).symm

/-- Remark 5.2: the equation on `b` says that the offspring law `μ` is critical. -/
theorem remark5_2_critical (w : ℕ → ℝ≥0) {b : ℝ} (hb : 0 < b) {μ : PMF ℕ}
    (hμ : IsNodeOffspring w b μ) : BGW.StableTrees.IsCritical μ ↔ CriticalEquation w b := by
  exact critical_of_tilted hb.le hμ


/-- Remark 5.2: if `w(1) > 0`, `w(k) > 0` for some `k ≥ 3` and `ρ > 0`, the equation on `b` has a
positive solution if and only if `lim_{x ↑ ρ} Ψ(x) ≥ 1`, and the solution is unique. -/
theorem remark5_2_exists (w : ℕ → ℝ≥0) (h1 : w 1 ≠ 0) (h3 : ∃ k, 3 ≤ k ∧ w k ≠ 0)
    (hρ : weightRadius w ≠ 0) :
    ((∃ b : ℝ, 0 < b ∧ CriticalEquation w b) ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w ∧ 1 - ε < Psi w x) ∧
      ∀ b b' : ℝ, 0 < b → 0 < b' → CriticalEquation w b → CriticalEquation w b' → b = b' := by
  constructor
  · constructor
    · rintro ⟨b, hb, hc⟩
      exact critical_root_property w h1 hb hc
    · intro hprop
      by_cases hex : ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal x < weightRadius w ∧ 1 ≤ Psi w x
      · obtain ⟨x, hx, hxρ, hx1⟩ := hex
        by_cases hgt : 1 < Psi w x
        · obtain ⟨b, hbP, _⟩ := remark5_2_mean w h1 zero_lt_one ⟨x, hx, hxρ, hgt⟩
          obtain ⟨hb, _hbρ, μ, hμ, hmean⟩ := hbP
          have hcμ : BGW.StableTrees.IsCritical μ := (pmf_real_mean_iff μ).2 hmean
          exact ⟨b, hb, (critical_of_tilted hb.le hμ).1 hcμ⟩
        · have heq : Psi w x = 1 := le_antisymm (le_of_not_gt hgt) hx1
          have hxpos : 0 < x := by
            apply lt_of_le_of_ne hx
            intro hzero
            subst x
            rw [psi_zero] at heq
            norm_num at heq
          exact ⟨x, hxpos, critical_of_psi_eq_one w h1 hx hxρ heq⟩
      · apply exists_endpoint_root w h1 h3 hρ hprop
        intro x hx hxρ
        apply lt_of_not_ge
        intro hpx
        exact hex ⟨x, hx, hxρ, hpx⟩
  · intro b b' hb hb' hc hc'
    rcases lt_trichotomy b b' with hlt | heq | hgt
    · exact (no_critical_root_lt w h3 hb hb' hlt hc hc').elim
    · exact heq
    · exact (no_critical_root_lt w h3 hb' hb hgt hc' hc).elim

end TriangulatingStableLaminations.Proofs
