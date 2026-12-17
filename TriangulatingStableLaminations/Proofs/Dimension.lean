/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.CodingPath
import TriangulatingStableLaminations.Proofs.CodingAux
import BGW.Laminations.ChordCrossing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Hausdorff dimensions of triangulated stable laminations
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Topology
open BGW BGW.Skorokhod BGW.StableTrees BGW.Laminations
open BGW.Laminations.StableLaminationDimension
open scoped ENNReal NNReal BGW.Laminations

set_option autoImplicit false

namespace TriangulatingStableLaminations.Proofs

/-- Integrate the horizontal slice costs at each mesh. Closing the vertical projections makes
their indicators measurable without changing their diameters. -/
private theorem dimH_prod_interval_lower {X : Type*} [MetricSpace X] (E : Set X) (hE : 0 < dimH E)
    {a b : ℝ} (hab : a < b) :
    dimH E + 1 ≤ dimH (E ×ˢ Icc a b) := by
  have hs (d : ℝ≥0) (hd : (d : ℝ≥0∞) < dimH E) :
      (↑(d + 1) : ℝ≥0∞) ≤ dimH (E ×ˢ Icc a b) := by
    borelize X
    borelize (X × ℝ)
    apply le_dimH_of_hausdorffMeasure_ne_zero
    intro hzero
    have hvol : volume (Icc a b) ≠ 0 := by
      rw [Real.volume_Icc]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    apply ENNReal.top_ne_zero
    rw [← hausdorffMeasure_of_lt_dimH hd, hausdorffMeasure_apply]
    refine le_antisymm (iSup₂_le fun r hr => ?_) bot_le
    let A : ℝ≥0∞ := ⨅ (s : ℕ → Set X) (_ : E ⊆ ⋃ n, s n)
      (_ : ∀ n, Metric.ediam (s n) ≤ r),
        ∑' n, ⨆ _ : (s n).Nonempty, Metric.ediam (s n) ^ (d : ℝ)
    change A ≤ 0
    suffices h : A * volume (Icc a b) ≤ μH[(d + 1 : ℝ≥0)] (E ×ˢ Icc a b) by
      rw [hzero, nonpos_iff_eq_zero, mul_eq_zero] at h
      exact (h.resolve_right hvol).le
    rw [hausdorffMeasure_apply]
    refine le_iSup₂_of_le r hr (le_iInf fun t => le_iInf fun ht => le_iInf fun hdiam => ?_)
    let V : ℕ → Set ℝ := fun n => closure (Prod.snd '' t n)
    let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
      (V n).indicator (fun _ => Metric.ediam (t n) ^ (d : ℝ))
    have hsnd (n : ℕ) : volume (V n) ≤ Metric.ediam (t n) := by
      refine (Real.volume_le_diam _).trans ?_
      rw [Metric.ediam_closure]
      simpa using (LipschitzWith.prod_snd (α := X) (β := ℝ)).ediam_image_le (t n)
    have hslice (y : ℝ) (hy : y ∈ Icc a b) : A ≤ ∑' n, g n y := by
      let s : ℕ → Set X := fun n => {x | (x, y) ∈ t n}
      have hsub (n : ℕ) : s n ⊆ Prod.fst '' t n := fun x hx => ⟨(x, y), hx, rfl⟩
      have hsmall (n : ℕ) : Metric.ediam (s n) ≤ Metric.ediam (t n) :=
        (Metric.ediam_mono (hsub n)).trans (by
          simpa using (LipschitzWith.prod_fst (α := X) (β := ℝ)).ediam_image_le (t n))
      refine iInf₂_le_of_le s (fun x hx => ?_) (iInf_le_of_le
        (fun n => (hsmall n).trans (hdiam n)) (ENNReal.tsum_le_tsum fun n => ?_))
      · have hxy : (x, y) ∈ E ×ˢ Icc a b := ⟨hx, hy⟩
        obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hxy)
        exact mem_iUnion.mpr ⟨n, hn⟩
      · refine iSup_le fun ⟨x, hx⟩ => ?_
        have hyV : y ∈ V n := subset_closure ⟨(x, y), hx, rfl⟩
        rw [show g n y = _ from indicator_of_mem hyV _]
        exact ENNReal.rpow_le_rpow (hsmall n) d.coe_nonneg
    calc
      A * volume (Icc a b) = ∫⁻ y, (Icc a b).indicator (fun _ => A) y := by
        rw [lintegral_indicator_const measurableSet_Icc]
      _ ≤ ∫⁻ y, ∑' n, g n y := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ Icc a b
        · simpa only [indicator_of_mem hy] using hslice y hy
        · rw [indicator_of_notMem hy]
          exact bot_le
      _ = ∑' n, ∫⁻ y, g n y := by
        rw [lintegral_tsum fun n =>
          (measurable_const.indicator isClosed_closure.measurableSet).aemeasurable]
      _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [show (↑(d + 1 : ℝ≥0) : ℝ) = (d : ℝ) + 1 by simp]
        by_cases hn : (t n).Nonempty
        · change (∫⁻ y, (V n).indicator (fun _ => Metric.ediam (t n) ^ (d : ℝ)) y) ≤ _
          rw [lintegral_indicator_const isClosed_closure.measurableSet,
            iSup_pos hn, ENNReal.rpow_add_of_nonneg (d : ℝ) 1 d.coe_nonneg zero_le_one,
            ENNReal.rpow_one]
          exact mul_le_mul' le_rfl (hsnd n)
        · have hv : V n = ∅ := by simp [V, Set.not_nonempty_iff_eq_empty.mp hn]
          simp [g, hv]
  by_contra! h
  have hlt : dimH (E ×ˢ Icc a b) - 1 < dimH E := by
    by_cases hp : 1 ≤ dimH (E ×ˢ Icc a b)
    · by_contra! hd
      exact h.not_ge (calc
        dimH E + 1 ≤ (dimH (E ×ˢ Icc a b) - 1) + 1 := by gcongr
        _ = _ := tsub_add_cancel_of_le hp)
    · rw [tsub_eq_zero_of_le (le_of_not_ge hp)]
      exact hE
  obtain ⟨d, hd, hdE⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hle := hs d hdE
  rw [ENNReal.coe_add, ENNReal.coe_one] at hle
  exact hd.not_ge (ENNReal.le_sub_of_add_le_right (by simp) hle)

/-- Transfer an arbitrary property through a pushforward using the conditional law of the
source given its image. This avoids a measurability assumption on the property itself. -/
private theorem ae_map_of_ae_preimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableEq β] [Nonempty α] [StandardBorelSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → β} (hg : AEMeasurable g μ)
    {P : β → Prop} (h : ∀ᵐ x ∂μ, P (g x)) : ∀ᵐ y ∂μ.map g, P y := by
  let k := hg.mk g
  have hk : Measurable k := hg.measurable_mk
  have he := hg.ae_eq_mk
  have h' : ∀ᵐ x ∂μ, P (k x) := by
    filter_upwards [h, he] with x hx hex
    change g x = k x at hex
    rwa [← hex]
  rw [Measure.map_congr he]
  let K := condDistrib id k μ
  have hj : (μ.map k) ⊗ₘ K = μ.map (fun x => (k x, x)) :=
    compProd_map_condDistrib hk.aemeasurable measurable_id.aemeasurable
  have hgraph : ∀ᵐ z : β × α ∂((μ.map k) ⊗ₘ K), z.1 = k z.2 := by
    rw [hj]
    exact (ae_map_iff (hk.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hk.comp measurable_snd))).mpr
      (Eventually.of_forall fun _ => rfl)
  have hgood : ∀ᵐ z : β × α ∂((μ.map k) ⊗ₘ K), P (k z.2) := by
    apply ae_of_ae_map measurable_snd.aemeasurable (p := fun x => P (k x))
    change ∀ᵐ x ∂((μ.map k) ⊗ₘ K).snd, P (k x)
    rw [hj]
    change ∀ᵐ x ∂(μ.map (fun x => (k x, id x))).snd, P (k x)
    rwa [Measure.snd_map_prodMk hk measurable_id, Measure.map_id]
  filter_upwards [Measure.ae_ae_of_ae_compProd (hgraph.and hgood)] with z hz
  obtain ⟨x, hzx, hx⟩ := hz.exists
  exact hzx.symm ▸ hx

private theorem ae_cadlag_dimensions {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)),
      dimH (endpointSet (cadlagCompacts Z)) = ENNReal.ofReal (1 - 1 / α) ∧
        dimH (cadlagCompacts Z : Set ClosedDisk) = ENNReal.ofReal (2 - 1 / α) := by
  have h := (ae_stableLaminationEndpoints_dimH ⟨hα.1, hα.2.le⟩).and
    (ae_stableLamination_dimH ⟨hα.1, hα.2.le⟩)
  exact ae_of_ae_map (aemeasurable_cadlagCompacts_levyExcLaw hα) h

private theorem dimH_uniform_two :
    ∀ᵐ L ∂(uniformTriangulationLaw 2),
      dimH (endpointSet L) = ENNReal.ofReal (1 / 2) ∧
        dimH (L : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / 2) := by
  rw [uniformTriangulationLaw, ite_eq_right (lt_irrefl _), ← stableLaminationLaw_two]
  have h := (ae_stableLaminationEndpoints_dimH (θ := 2) (by norm_num)).and
    (ae_stableLamination_dimH (θ := 2) (by norm_num))
  simpa only [endpointSet, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    show (2 - 1 / 2 : ℝ) = 1 + 1 / 2 by norm_num] using h

private theorem dimH_image_le_of_locally_lipschitz {X Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MetricSpace Y]
    {f : X → Y} {S : Set X}
    (h : ∀ x ∈ S, ∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) :
    dimH (f '' S) ≤ dimH S := by
  classical
  choose K V hV hLip using fun x : S => h x x.2
  obtain ⟨I, hI, hcover⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : S => interior (V x))
      (fun _ => isOpen_interior)
  have hsub : S ⊆ ⋃ x ∈ I, S ∩ interior (V x) := by
    intro x hx
    have hh : x ∈ ⋃ y : S, interior (V y) :=
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hV ⟨x, hx⟩)⟩
    rw [← hcover] at hh
    obtain ⟨y, hy, hxV⟩ := mem_iUnion₂.mp hh
    exact mem_iUnion₂.mpr ⟨y, hy, hx, hxV⟩
  refine (dimH_mono (image_mono hsub)).trans ?_
  simp only [image_iUnion]
  rw [dimH_bUnion hI]
  exact iSup₂_le fun x _ =>
    ((hLip x).mono (inter_subset_right.trans interior_subset)).dimH_image_le.trans
      (dimH_mono inter_subset_left)

private noncomputable def fanMap (p : ℂ) (z : ℂ × ℝ) : ℂ :=
  p + z.2 • (z.1 - p)

private theorem dimH_fanMap_le (p : ℂ) (B : Set ℂ) :
    dimH (fanMap p '' (B ×ˢ Icc 0 1)) ≤ dimH (B ×ˢ Icc (0 : ℝ) 1) := by
  apply dimH_image_le_of_locally_lipschitz (f := fanMap p) (S := B ×ˢ Icc 0 1)
  intro z _
  apply ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ)
  unfold fanMap
  fun_prop

/-- The other intersection of the ray with the circle recovers the endpoint and the
interpolation parameter. The inverse is smooth on the image away from the center. -/
private theorem dimH_fanMap_lower {p : ℂ} (hp : ‖p‖ = 1) {B : Set ℂ}
    (hB : ∀ x ∈ B, ‖x‖ = 1) (hpos : 0 < dimH B) :
    dimH B + 1 ≤ dimH (fanMap p '' (B ×ˢ Icc 0 1)) := by
  let S := (B \ {p}) ×ˢ Icc (1 / 2 : ℝ) 1
  let N (z : ℂ) : ℝ := Complex.normSq (z - p)
  let D (z : ℂ) : ℝ := -2 * (p.re * (z - p).re + p.im * (z - p).im)
  let u (z : ℂ) : ℝ := N z / D z
  let G (z : ℂ) : ℂ × ℝ := (p + (u z)⁻¹ • (z - p), u z)
  have hB' : dimH (B \ {p}) = dimH B := by
    apply le_antisymm (dimH_mono sdiff_subset)
    have h := dimH_mono (subset_sdiff_union (s := B) (t := {p}))
    rwa [dimH_union, dimH_singleton, max_zero] at h
  have heval (z : ℂ × ℝ) (hz : z ∈ S) :
      u (fanMap p z) = z.2 ∧ D (fanMap p z) ≠ 0 := by
    have hne : z.1 ≠ p := fun h => hz.1.2 (mem_singleton_iff.mpr h)
    have hN : Complex.normSq (z.1 - p) ≠ 0 :=
      fun h => hne (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h))
    have ht : z.2 ≠ 0 := by have := hz.2.1; norm_num at this; linarith
    have hsub : fanMap p z - p = z.2 • (z.1 - p) := by simp [fanMap]
    have hn : N (fanMap p z) = z.2 ^ 2 * Complex.normSq (z.1 - p) := by
      simp only [N, hsub, Complex.normSq_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    have hp' : Complex.normSq p = 1 := by rw [Complex.normSq_eq_norm_sq, hp, one_pow]
    have hx' : Complex.normSq z.1 = 1 := by
      rw [Complex.normSq_eq_norm_sq, hB _ hz.1.1, one_pow]
    have hd : D (fanMap p z) = z.2 * Complex.normSq (z.1 - p) := by
      dsimp only [D]
      rw [hsub]
      simp only [Complex.normSq_apply, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, Complex.sub_re, Complex.sub_im] at hp' hx' ⊢
      linear_combination z.2 * hp' - z.2 * hx'
    have hD := hd.symm ▸ mul_ne_zero ht hN
    exact ⟨(div_eq_iff hD).mpr (by rw [hn, hd]; ring), hD⟩
  have hInv : G '' (fanMap p '' S) = S := by
    rw [image_image]
    suffices h : EqOn (G ∘ fanMap p) id S by
      change (G ∘ fanMap p) '' S = S
      rw [h.image_eq, image_id]
    intro z hz
    have ht : z.2 ≠ 0 := by have := hz.2.1; norm_num at this; linarith
    change (p + (u (fanMap p z))⁻¹ • (fanMap p z - p), u (fanMap p z)) = z
    rw [(heval z hz).1, show fanMap p z - p = z.2 • (z.1 - p) by simp [fanMap],
      smul_smul, inv_mul_cancel₀ ht, one_smul, add_sub_cancel]

  have hLip : dimH (G '' (fanMap p '' S)) ≤ dimH (fanMap p '' S) := by
    apply dimH_image_le_of_locally_lipschitz
    rintro _ ⟨z, hz, rfl⟩
    have hu : ContDiffAt ℝ 1 u (fanMap p z) := by
      apply ContDiffAt.div
      · change ContDiffAt ℝ 1 (fun w : ℂ =>
          Complex.reCLM (w - p) * Complex.reCLM (w - p) +
            Complex.imCLM (w - p) * Complex.imCLM (w - p)) _
        fun_prop
      · change ContDiffAt ℝ 1 (fun w : ℂ =>
          -2 * (p.re * Complex.reCLM (w - p) + p.im * Complex.imCLM (w - p))) _
        fun_prop
      · exact (heval z hz).2
    have hu0 : u (fanMap p z) ≠ 0 := by
      rw [(heval z hz).1]
      have := hz.2.1
      norm_num at this
      linarith
    have hi := hu.inv hu0
    apply ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ)
    unfold G
    fun_prop
  rw [hInv] at hLip
  have hprod := dimH_prod_interval_lower (B \ {p}) (hB'.symm ▸ hpos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [hB'] at hprod
  refine hprod.trans (hLip.trans (dimH_mono (image_mono ?_)))
  exact prod_mono sdiff_subset (Icc_subset_Icc_left (by norm_num))

private def fan (p : unitInterval) (B : Set unitInterval) : Set ClosedDisk :=
  ⋃ r ∈ B, chord p r

private theorem coe_image_fan (p : unitInterval) (B : Set unitInterval) :
    (Subtype.val : ClosedDisk → ℂ) '' fan p B =
      fanMap (boundaryPoint p : ℂ) ''
        (((fun t => (boundaryPoint t : ℂ)) '' B) ×ˢ Icc 0 1) := by
  have hmap (r : unitInterval) (t : ℝ) :
      fanMap (boundaryPoint p : ℂ) ((boundaryPoint r : ℂ), t) =
        AffineMap.lineMap (boundaryPoint p : ℂ) (boundaryPoint r : ℂ) t := by
    rw [AffineMap.lineMap_apply]
    change _ = t • ((boundaryPoint r : ℂ) - (boundaryPoint p : ℂ)) + _
    exact add_comm _ _
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨r, hr, hw⟩ := mem_iUnion₂.mp hw
    change (w : ℂ) ∈ segment ℝ (boundaryPoint p : ℂ) (boundaryPoint r : ℂ) at hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ht, he⟩ := hw
    exact ⟨((boundaryPoint r : ℂ), t), ⟨⟨r, hr, rfl⟩, ht⟩, (hmap r t).trans he⟩
  · rintro ⟨⟨x, t⟩, ⟨⟨r, hr, rfl⟩, ht⟩, rfl⟩
    have hseg : fanMap (boundaryPoint p : ℂ) ((boundaryPoint r : ℂ), t) ∈
        segment ℝ (boundaryPoint p : ℂ) (boundaryPoint r : ℂ) :=
      hmap r t ▸ lineMap_mem_segment ℝ _ _ ht
    exact ⟨⟨_, (convex_closedBall (0 : ℂ) 1).segment_subset
        (boundaryPoint p).2 (boundaryPoint r).2 hseg⟩, mem_iUnion₂.mpr ⟨r, hr, hseg⟩, rfl⟩

private theorem dimH_fan_lower (p : unitInterval) (B : Set unitInterval)
    (hB : 0 < dimH (boundaryPoint '' B)) :
    dimH (boundaryPoint '' B) + 1 ≤ dimH (fan p B) := by
  rw [← isometry_subtype_coe.dimH_image (fan p B), coe_image_fan]
  have hB' : (fun t => (boundaryPoint t : ℂ)) '' B =
      (Subtype.val : ClosedDisk → ℂ) '' (boundaryPoint '' B) := by rw [image_image]
  rw [hB', ← isometry_subtype_coe.dimH_image (boundaryPoint '' B)]
  exact dimH_fanMap_lower (BrownianAux.norm_boundaryPoint p)
    (by rintro _ ⟨_, ⟨r, _, rfl⟩, rfl⟩; exact BrownianAux.norm_boundaryPoint r)
    (by rwa [isometry_subtype_coe.dimH_image])

/-- A mesh of size at most `r` with at most `3 / r` cells covers the unit interval. -/
private theorem interval_mesh {r : ℝ≥0∞} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ (N : ℕ) (J : Fin N → Set ℝ), Icc 0 1 ⊆ ⋃ j, J j ∧
      (∀ j, Metric.ediam (J j) ≤ r) ∧ (N : ℝ≥0∞) ≤ 3 * r⁻¹ := by
  let a := r.toReal
  have hrt : r ≠ ∞ := ne_top_of_le_ne_top (by simp) hr1
  have ha : 0 < a := ENNReal.toReal_pos hr.ne' hrt
  have ha1 : a ≤ 1 := by simpa [a] using ENNReal.toReal_mono (by simp) hr1
  let n := ⌈a⁻¹⌉₊
  have hn : (0 : ℝ) < n := (inv_pos.mpr ha).trans_le (Nat.le_ceil _)
  let J (j : Fin (n + 1)) : Set ℝ := Icc ((j : ℕ) / (n : ℝ)) (((j : ℕ) + 1) / n)
  refine ⟨n + 1, J, ?_, ?_, ?_⟩
  · intro x hx
    let j := ⌊x * n⌋₊
    have hj : j ≤ n := Nat.floor_le_of_le (by nlinarith [hx.2, hn.le])
    refine mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, ?_⟩
    exact ⟨(div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg hx.1 hn.le)),
      (le_div_iff₀ hn).mpr (Nat.lt_floor_add_one (x * n)).le⟩
  · intro j
    rw [show r = ENNReal.ofReal a from (ENNReal.ofReal_toReal hrt).symm, Real.ediam_Icc]
    apply ENNReal.ofReal_le_ofReal
    rw [← sub_div, add_sub_cancel_left]
    exact (div_le_iff₀ hn).mpr (by
      have hh := (inv_le_iff_one_le_mul₀ ha).mp (Nat.le_ceil (a⁻¹))
      nlinarith)
  · rw [show r = ENNReal.ofReal a from (ENNReal.ofReal_toReal hrt).symm,
      ← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_natCast,
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hinv : 1 ≤ a⁻¹ := by rw [← one_div]; exact (le_div_iff₀ ha).mpr (by simpa using ha1)
    have hceil : (n : ℝ) < a⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr ha.le)
    push_cast
    linarith

/-- Subdivide the interval at the scale of each base set in a Hausdorff cover.
The number of subdivisions contributes one inverse power of the diameter. -/
private theorem dimH_prod_interval_upper {X : Type*} [MetricSpace X] (E : Set X) :
    dimH (E ×ˢ Icc (0 : ℝ) 1) ≤ dimH E + 1 := by
  classical
  by_contra! h
  have hgap : dimH E < dimH (E ×ˢ Icc (0 : ℝ) 1) - 1 :=
    (ENNReal.addLECancellable_iff_ne_top.mpr (by simp : (1 : ℝ≥0∞) ≠ ∞)).lt_tsub_of_add_lt_right h
  obtain ⟨d, hd, hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hgap
  have hdpos : 0 < (d : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (bot_le.trans_lt hd))
  have hlarge : (↑(d + 1 : ℝ≥0) : ℝ≥0∞) < dimH (E ×ˢ Icc (0 : ℝ) 1) := by
    rw [ENNReal.coe_add, ENNReal.coe_one]
    have hle : 1 ≤ dimH (E ×ˢ Icc (0 : ℝ) 1) := le_add_self.trans h.le
    simpa only [tsub_add_cancel_of_le hle] using ENNReal.add_lt_add_right (by simp : (1 : ℝ≥0∞) ≠ ∞) hd'
  borelize X
  borelize (X × ℝ)
  have hzero := hausdorffMeasure_of_dimH_lt hd
  let r (m : ℕ) : ℝ≥0∞ := ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hr (m : ℕ) : 0 < r m := by simp [r]
  have hr1 (m : ℕ) : r m ≤ 1 := by simp [r]
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hcover (m : ℕ) : ∃ t : ℕ → Set X, E ⊆ ⋃ i, t i ∧
      (∀ i, Metric.ediam (t i) ≤ r m) ∧
      ∑' i, Metric.ediam (t i) ^ (d : ℝ) < r m := by
    rw [hausdorffMeasure_apply] at hzero
    have hlt : (⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ i, t i)
        (_ : ∀ i, Metric.ediam (t i) ≤ r m),
        ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (d : ℝ)) < r m :=
      (le_iSup₂ (f := fun r _ =>
        ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ i, t i) (_ : ∀ i, Metric.ediam (t i) ≤ r),
          ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (d : ℝ)) (r m) (hr m)).trans_lt
        (hzero.symm ▸ hr m)
    simp only [iInf_lt_iff] at hlt
    obtain ⟨t, ht, hdiam, hcost⟩ := hlt
    refine ⟨t, ht, hdiam, ?_⟩
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) hcost
    by_cases hi : (t i).Nonempty
    · simp [hi]
    · simp [Set.not_nonempty_iff_eq_empty.mp hi, ENNReal.zero_rpow_of_pos hdpos]
  choose t ht hdiam hcost using hcover
  choose w hw hwcost using fun m => ENNReal.exists_pos_sum_of_countable' (hr m).ne' ℕ
  let ρ (m i : ℕ) := max (Metric.ediam (t m i)) (min (r m) ((w m i) ^ (d : ℝ)⁻¹))
  have hρ (m i : ℕ) : 0 < ρ m i := by
    exact (lt_min (hr m) (ENNReal.rpow_pos (hw m i)
      (ne_top_of_le_ne_top (ne_top_of_le_ne_top (by simp) (hr1 m))
        ((ENNReal.le_tsum i).trans (hwcost m).le)))).trans_le (le_max_right _ _)
  have hρr (m i : ℕ) : ρ m i ≤ r m := max_le (hdiam m i) (min_le_left _ _)
  have hρt (m i : ℕ) : ρ m i ≠ ∞ :=
    ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞) ((hρr m i).trans (hr1 m))
  have hρcost (m i : ℕ) :
      ρ m i ^ (d : ℝ) ≤ Metric.ediam (t m i) ^ (d : ℝ) + w m i := by
    apply (ENNReal.rpow_le_rpow
      (max_le_max le_rfl (min_le_right (r m) ((w m i) ^ (d : ℝ)⁻¹))) hdpos.le).trans
    rw [max_def]
    split_ifs with h
    · rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hdpos.ne', ENNReal.rpow_one]
      exact le_add_self
    · exact le_self_add
  choose N J hJ hJdiam hN using fun m i => interval_mesh (hρ m i) ((hρr m i).trans (hr1 m))
  let C (m : ℕ) (i : Σ i : ℕ, Fin (N m i)) : Set (X × ℝ) := t m i.1 ×ˢ J m i.1 i.2
  have hC (m : ℕ) (i : Σ i : ℕ, Fin (N m i)) : Metric.ediam (C m i) ≤ ρ m i.1 := by
    apply Metric.ediam_le_iff.mpr
    intro x hx y hy
    exact max_le
      ((Metric.edist_le_ediam_of_mem hx.1 hy.1).trans (le_max_left _ _))
      ((Metric.edist_le_ediam_of_mem hx.2 hy.2).trans (hJdiam _ _ _))
  have hsub (m : ℕ) : E ×ˢ Icc 0 1 ⊆ ⋃ i, C m i := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht m hz.1)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ m i hz.2)
    exact mem_iUnion.mpr ⟨⟨i, j⟩, hi, hj⟩
  have hsmall (m : ℕ) : ∑' i, Metric.ediam (C m i) ^ ((d : ℝ) + 1) ≤ 6 * r m := by
    rw [ENNReal.tsum_sigma']
    calc
      _ ≤ ∑' i, 3 * (Metric.ediam (t m i) ^ (d : ℝ) + w m i) := by
        apply ENNReal.tsum_le_tsum
        intro i
        calc
          _ ≤ ∑' _j : Fin (N m i), ρ m i ^ ((d : ℝ) + 1) :=
            ENNReal.tsum_le_tsum fun j => ENNReal.rpow_le_rpow (hC m ⟨i, j⟩) (by positivity)
          _ = (N m i : ℝ≥0∞) * ρ m i ^ ((d : ℝ) + 1) := by
            simp [tsum_fintype, nsmul_eq_mul]
          _ ≤ (3 * (ρ m i)⁻¹) * ρ m i ^ ((d : ℝ) + 1) := by gcongr; exact hN m i
          _ = 3 * ρ m i ^ (d : ℝ) := by
            rw [ENNReal.rpow_add_of_nonneg (d : ℝ) 1 hdpos.le zero_le_one,
              ENNReal.rpow_one, show 3 * (ρ m i)⁻¹ * (ρ m i ^ (d : ℝ) * ρ m i) =
                3 * ρ m i ^ (d : ℝ) * ((ρ m i) * (ρ m i)⁻¹) by ring,
              ENNReal.mul_inv_cancel (hρ m i).ne' (hρt m i), mul_one]
          _ ≤ _ := mul_le_mul' le_rfl (hρcost m i)
      _ ≤ 6 * r m := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
        calc
          _ ≤ 3 * (r m + r m) :=
            mul_le_mul' le_rfl (add_le_add (hcost m).le (hwcost m).le)
          _ = _ := by ring
  have hm := hausdorffMeasure_le_liminf_tsum ((d : ℝ) + 1) _ r hr_lim C
    (Eventually.of_forall fun m i => (hC m i).trans (hρr m i.1)) (Eventually.of_forall hsub)
  have hz : Tendsto (fun m => 6 * r m) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hr_lim (Or.inr (by simp : (6 : ℝ≥0∞) ≠ ∞))
  have hm0 := hm.trans ((liminf_le_liminf (Eventually.of_forall hsmall)).trans_eq hz.liminf_eq)
  have hh := hausdorffMeasure_of_lt_dimH hlarge
  rw [NNReal.coe_add, NNReal.coe_one] at hh
  rw [hh] at hm0
  exact ENNReal.top_ne_zero (nonpos_iff_eq_zero.mp hm0)

private theorem dimH_fan_upper (p : unitInterval) (B : Set unitInterval) :
    dimH (fan p B) ≤ dimH (boundaryPoint '' B) + 1 := by
  rw [← isometry_subtype_coe.dimH_image (fan p B), coe_image_fan]
  let S : Set ℂ := (Subtype.val : ClosedDisk → ℂ) '' (boundaryPoint '' B)
  rw [show (fun t => (boundaryPoint t : ℂ)) '' B = S by dsimp [S]; rw [image_image]]
  change dimH (fanMap (boundaryPoint p : ℂ) '' (S ×ˢ Icc 0 1)) ≤
    dimH (boundaryPoint '' B) + 1
  rw [← isometry_subtype_coe.dimH_image (boundaryPoint '' B)]
  exact (dimH_fanMap_le _ _).trans (dimH_prod_interval_upper S)

private theorem carrier_decomposition {Z : D 1 ℝ} (hZ : IsCodingPath Z)
    (ℓ : unitInterval → unitInterval) :
    (triangulatedCompacts Z ℓ : Set ClosedDisk) =
      (cadlagCompacts Z : Set ClosedDisk) ∪
        ⋃ u : {u : unitInterval // 0 < pathJump Z u},
          fan (jumpLabelPoint Z u (ℓ u)) (faceBoundary Z u) := by
  let R := triangulatedChordRelation Z ℓ
  have hdiag : ∀ t : unitInterval, (t, t) ∈ R :=
    fun t => Or.inl (cadlagChordRelation_refl Z t)
  rw [(proposition3_1 hZ ℓ).2,
    coe_cadlagCompacts Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg hZ.h1 hZ.h2 hZ.h3 hZ.h4]
  ext z
  change z ∈ chordUnion R ↔ _
  constructor
  · intro hz
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp hz
    rcases hp with hp | ⟨u, hu, r, hr, hp | hp⟩
    · exact Or.inl ((mem_codedSet_iff (cadlagChordRelation_refl Z)).mpr ⟨p, hp, hz⟩)
    · subst p
      exact Or.inr (mem_iUnion.mpr ⟨⟨u, hu⟩, mem_iUnion₂.mpr ⟨r, hr, hz⟩⟩)
    · subst p
      exact Or.inr (mem_iUnion.mpr ⟨⟨u, hu⟩, mem_iUnion₂.mpr
        ⟨r, hr, BrownianAux.chord_comm r _ ▸ hz⟩⟩)
  · rintro (hz | hz)
    · obtain ⟨p, hp, hz⟩ := (mem_codedSet_iff (cadlagChordRelation_refl Z)).mp hz
      exact mem_iUnion₂.mpr ⟨p, Or.inl hp, hz⟩
    · obtain ⟨u, hu⟩ := mem_iUnion.mp hz
      obtain ⟨r, hr, hz⟩ := mem_iUnion₂.mp hu
      exact mem_iUnion₂.mpr ⟨_, Or.inr
        (mem_faceFanRelation_of_mem_faceBoundary Z ℓ u.2 hr), hz⟩

private theorem endpoint_subset {Z : D 1 ℝ} (hZ : IsCodingPath Z)
    (ℓ : unitInterval → unitInterval)
    (hempty : interior (triangulatedCompacts Z ℓ : Set ClosedDisk) = ∅) :
    endpointSet (triangulatedCompacts Z ℓ) ⊆ endpointSet (cadlagCompacts Z) ∪
      ⋃ u : {u : unitInterval // 0 < pathJump Z u}, boundaryPoint '' faceBoundary Z u := by
  let R := triangulatedChordRelation Z ℓ
  have hdiag : ∀ t : unitInterval, (t, t) ∈ R :=
    fun t => Or.inl (cadlagChordRelation_refl Z t)
  have hcoded : (triangulatedCompacts Z ℓ : Set ClosedDisk) = codedSet R :=
    coe_triangulatedCompacts Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg hZ.h1 hZ.h2 hZ.h3 hZ.h4 ℓ
  have hclosed : IsClosed R :=
    isClosed_triangulatedChordRelation Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg
      hZ.h1 hZ.h2 hZ.h3 hZ.h4 ℓ
  have hnc : NonCrossingFamily R := (proposition3_1 hZ ℓ).1.noncrossing
  rw [hcoded] at hempty
  rintro _ ⟨s, ⟨t, hst, hsub⟩, rfl⟩
  rw [hcoded] at hsub
  have hcompat := CodingAux.compatible_of_contained_chord_of_diagonal hdiag
    (isCompact_codedSet_of_isClosed hclosed) hnc
    hempty (s, t) hsub
  obtain ⟨w, hw⟩ := exists_mem_openChord s t
  obtain ⟨⟨a, b⟩, hab, he⟩ := compatibleChord_eq_of_mem hdiag hst hcompat hw
    (hsub (openSegment_subset_segment ℝ _ _ hw))
  rcases hab with hab | ⟨u, hu, r, hr, hab | hab⟩
  · left
    refine ⟨s, ⟨t, hst, ?_⟩, rfl⟩
    rw [he, coe_cadlagCompacts Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg
      hZ.h1 hZ.h2 hZ.h3 hZ.h4]
    exact fun _ hz => (mem_codedSet_iff (cadlagChordRelation_refl Z)).mpr ⟨(a, b), hab, hz⟩
  · right
    have hc := jumpLabelPoint_mem_faceBoundary Z hZ.one hZ.pos hZ.jump_nonneg u (ℓ u)
    have hs : boundaryPoint s ∈ chord a b := he ▸ left_mem_segment ℝ _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    refine mem_iUnion.mpr ⟨⟨u, hu⟩, ?_⟩
    rcases boundary_endpoints_of_mem_chord hs with h | h
    · exact ⟨_, hc, h.symm⟩
    · exact ⟨_, hr, h.symm⟩
  · right
    have hc := jumpLabelPoint_mem_faceBoundary Z hZ.one hZ.pos hZ.jump_nonneg u (ℓ u)
    have hs : boundaryPoint s ∈ chord a b := he ▸ left_mem_segment ℝ _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    refine mem_iUnion.mpr ⟨⟨u, hu⟩, ?_⟩
    rcases boundary_endpoints_of_mem_chord hs with h | h
    · exact ⟨_, hr, h.symm⟩
    · exact ⟨_, hc, h.symm⟩

private theorem face_subset_endpoints {Z : D 1 ℝ} (hZ : IsCodingPath Z)
    (ℓ : unitInterval → unitInterval) {u : unitInterval} (hu : 0 < pathJump Z u) :
    (boundaryPoint '' faceBoundary Z u) \ {boundaryPoint (jumpLabelPoint Z u (ℓ u))} ⊆
      endpointSet (triangulatedCompacts Z ℓ) := by
  rintro _ ⟨⟨r, hr, rfl⟩, hne⟩
  refine ⟨r, ⟨jumpLabelPoint Z u (ℓ u), hne, ?_⟩, rfl⟩
  rw [(proposition3_1 hZ ℓ).2]
  intro z hz
  exact mem_iUnion₂.mpr ⟨(r, jumpLabelPoint Z u (ℓ u)),
    Or.inr ⟨u, hu, r, hr, Or.inr rfl⟩, hz⟩

/-- Theorem 3.4, with one almost-sure event for all labellings. -/
theorem theorem3_4 {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)), ∀ ℓ : unitInterval → unitInterval,
      dimH (endpointSet (triangulatedCompacts Z ℓ)) = ENNReal.ofReal (1 / α) ∧
        dimH (triangulatedCompacts Z ℓ : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α) := by
  filter_upwards [ae_isCodingPath hα, ae_cadlag_dimensions hα, ae_stableFaceBoundary_dimH hα,
    ae_stableLaminationRegularity_levyExcLaw hα] with Z hZ hbase hface hreg ℓ
  let J := {u : unitInterval | 0 < pathJump Z u}
  have hJ : J.Countable := by
    refine (countable_range (fun n => unitJumpTimeCover n Z)).mono ?_
    intro u hu
    exact unitJumpTimeCover_spec.2 Z u (sub_ne_zero.mp (ne_of_gt hu))
  have : Countable {u : unitInterval // 0 < pathJump Z u} := hJ.to_subtype
  obtain ⟨u, hu, _⟩ := hreg.1.exists_mem_open isOpen_univ
    (univ_nonempty (α := unitInterval))
  have hu' : 0 < pathJump Z u := lt_of_le_of_ne (sub_nonneg.mpr (hZ.jump_nonneg u)) (Ne.symm hu)
  let v : J := ⟨u, hu'⟩
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hdiv0 : 0 < 1 / α := one_div_pos.mpr hα0
  have hdiv₁ : 1 / α < 1 := (div_lt_iff₀ hα0).mpr (by simpa using hα.1)
  have hdiv₂ : (1 / 2 : ℝ) ≤ 1 / α :=
    (le_div_iff₀ hα0).mpr (by linarith [hα.2])
  have hadd : ENNReal.ofReal (1 / α) + 1 = ENNReal.ofReal (1 + 1 / α) := by
    rw [add_comm, ENNReal.ofReal_add zero_le_one hdiv0.le, ENNReal.ofReal_one]
  have hdim : dimH (triangulatedCompacts Z ℓ : Set ClosedDisk) =
      ENNReal.ofReal (1 + 1 / α) := by
    rw [carrier_decomposition hZ ℓ]
    apply le_antisymm
    · rw [dimH_union, dimH_iUnion, hbase.2]
      refine max_le (ENNReal.ofReal_le_ofReal (by linarith)) (iSup_le fun w => ?_)
      exact (dimH_fan_upper _ _).trans_eq (by rw [hface w w.2, hadd])
    · have hlower := dimH_fan_lower (jumpLabelPoint Z v (ℓ v)) (faceBoundary Z v)
        (by rw [hface v v.2]; exact ENNReal.ofReal_pos.mpr hdiv0)
      rw [hface v v.2, hadd] at hlower
      exact hlower.trans (dimH_mono ((subset_iUnion (fun w : J =>
        fan (jumpLabelPoint Z w (ℓ w)) (faceBoundary Z w)) v).trans subset_union_right))
  refine ⟨le_antisymm ?_ ?_, hdim⟩
  · have hempty := CodingAux.interior_eq_empty_of_dimH_lt_two
      (S := (triangulatedCompacts Z ℓ : Set ClosedDisk)) (by
        rw [hdim, ← ENNReal.ofReal_ofNat]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith))
    refine (dimH_mono (endpoint_subset hZ ℓ hempty)).trans ?_
    rw [dimH_union, dimH_iUnion, hbase.1]
    exact max_le (ENNReal.ofReal_le_ofReal (by linarith)) (iSup_le fun w => (hface w w.2).le)
  · have hs := face_subset_endpoints hZ ℓ v.2
    have hdim' := dimH_mono (subset_sdiff_union (s := boundaryPoint '' faceBoundary Z v)
      (t := {boundaryPoint (jumpLabelPoint Z v (ℓ v))}))
    rw [dimH_union, dimH_singleton, max_zero, hface v v.2] at hdim'
    exact hdim'.trans (dimH_mono hs)

/-- The dimensions of the uniform triangulation law, including its Brownian case. -/
theorem dimH_uniformTriangulation {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    ∀ᵐ L ∂(uniformTriangulationLaw α),
      dimH (endpointSet L) = ENNReal.ofReal (1 / α) ∧
        dimH (L : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α) := by
  rcases hα.2.lt_or_eq with hlt | rfl
  · have hα' := And.intro hα.1 hlt
    rw [uniformTriangulationLaw, ite_eq_left hlt]
    let zeroPath : D 1 ℝ := ⟨fun _ => 0, continuous_const.isCadlag⟩
    let _ : Nonempty (D 1 ℝ × (ℕ → unitInterval)) := ⟨⟨zeroPath, fun _ => 0⟩⟩
    have h := (Measure.quasiMeasurePreserving_fst
      (ν := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).ae (theorem3_4 hα')
    have himage := ae_map_of_ae_preimage (aemeasurable_triangulatedCompacts_levyExcLaw hα')
      (P := fun L => dimH (endpointSet L) = ENNReal.ofReal (1 / α) ∧
        dimH (L : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α))
      (h.mono fun p hp => hp (seqJumpLabelling p.1 p.2))
    simpa only [uniformStableTriangulationLaw, uniformStableTriangulationLawOf,
      ProbabilityMeasure.coe_mk, seqJumpLabelling] using himage
  · exact dimH_uniform_two

/-- Remark 3.5: the two pairs of dimensions and the one-sided limits of their formulas. -/
theorem remark3_5_dimensions :
    (∀ α : ℝ, 1 < α → α < 2 →
      ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)), ∀ ℓ : unitInterval → unitInterval,
        dimH (endpointSet (cadlagCompacts Z)) = ENNReal.ofReal (1 - 1 / α) ∧
        dimH (cadlagCompacts Z : Set ClosedDisk) = ENNReal.ofReal (2 - 1 / α) ∧
        dimH (endpointSet (triangulatedCompacts Z ℓ)) = ENNReal.ofReal (1 / α) ∧
        dimH (triangulatedCompacts Z ℓ : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α)) ∧
      Tendsto (fun α : ℝ => (1 - 1 / α, 1 / α)) (𝓝[<] 2) (𝓝 (1 / 2, 1 / 2)) ∧
      Tendsto (fun α : ℝ => (2 - 1 / α, 1 + 1 / α)) (𝓝[<] 2) (𝓝 (3 / 2, 3 / 2)) ∧
      Tendsto (fun α : ℝ => (2 - 1 / α, 1 + 1 / α)) (𝓝[>] 1) (𝓝 (1, 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα hα'
    filter_upwards [ae_cadlag_dimensions ⟨hα, hα'⟩, theorem3_4 ⟨hα, hα'⟩] with Z h h' ℓ
    exact ⟨h.1, h.2, h' ℓ⟩
  · have h : ContinuousAt (fun α : ℝ => (1 - 1 / α, 1 / α)) 2 := by
      fun_prop (disch := norm_num)
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (2 : ℝ)) h
    change Tendsto _ _ (𝓝 ((1 - 1 / 2, 1 / 2) : ℝ × ℝ)) at ht
    convert ht using 1
    norm_num
  · have h : ContinuousAt (fun α : ℝ => (2 - 1 / α, 1 + 1 / α)) 2 := by
      fun_prop (disch := norm_num)
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (2 : ℝ)) h
    change Tendsto _ _ (𝓝 ((2 - 1 / 2, 1 + 1 / 2) : ℝ × ℝ)) at ht
    convert ht using 1
    norm_num
  · have h : ContinuousAt (fun α : ℝ => (2 - 1 / α, 1 + 1 / α)) 1 := by
      fun_prop (disch := norm_num)
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (1 : ℝ)) h
    change Tendsto _ _ (𝓝 ((2 - 1 / 1, 1 + 1 / 1) : ℝ × ℝ)) at ht
    convert ht using 1
    norm_num

end TriangulatingStableLaminations.Proofs
