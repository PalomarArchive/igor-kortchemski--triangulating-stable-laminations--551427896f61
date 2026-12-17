/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.BgwLaw
import BGW.Laminations.NoncrossingTreeCodingAuxConvergence
import BGW.Laminations.ConditionedDissectionBrownianAux
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.Probability.SkorokhodLift
import BGW.LocallyFinite.NongenericHeight

/-!
# Proofs: Proposition 4.1 and Corollary 4.2
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

noncomputable section

private theorem tendsto_skorokhod_of_tendstoUniformly {f : C(unitInterval, ℝ)}
    {u : ℕ → D 1 ℝ} (hu : TendstoUniformly (fun k t => u k t) f atTop) :
    Tendsto u atTop (𝓝 (ofContinuous f)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε / 2) (half_pos hε)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt ((dist_le_iSup_dist (u k) (ofContinuous f)).trans
    (ciSup_le fun t => ?_)) (half_lt_self hε)
  change dist (u k t) (f t) ≤ ε / 2
  rw [dist_comm]
  exact (hk t).le

private theorem memLp_offspring_of_summable_second_moment {μ : PMF ℕ}
    (hvar : Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  apply integrable_sum_dirac (fun k => measure_ne_top μ.toMeasure {k})
  simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _),
    Real.norm_of_nonneg (sq_nonneg _), mul_comm] using hvar

private theorem exactPlaneTree_height_sublinear {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    ∀ ε > 0, Tendsto (fun k =>
      (BGW.Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | ε < (τ.treeHeight : ℝ) / q k}) atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM, htight⟩ :=
    BGW.Looptrees.exactTree_normalized_height_tight h hqtop hq δ hδ
  filter_upwards [htight,
    ((BGW.StableTrees.Scalar.tendsto_atTop h).comp hqtop).eventually_ge_atTop (M / ε)]
    with k hk hBk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hm : MeasurableSet {τ : PlaneTree | ε < (τ.treeHeight : ℝ) / q k} :=
    MeasurableSet.of_discrete
  rw [BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply BGW.Looptrees.measurable_finiteTreeOrLeaf hm]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans_lt hk
  intro τ hτ
  change ε < ((BGW.Looptrees.finiteTreeOrLeaf τ).treeHeight : ℝ) / q k at hτ
  have hpos := BGW.Looptrees.norming_pos_of_admissible h (hq k)
  have hM' := (div_le_iff₀ hε).mp hBk
  change M < B (q k) * ((BGW.Looptrees.finiteTreeOrLeaf τ).treeHeight : ℝ) / q k
  rw [mul_div_assoc]
  exact hM'.trans_lt (mul_lt_mul_of_pos_left hτ hpos)

/-- A function vanishing off a finite set is measurable. -/
theorem measurable_of_eq_zero_off_finite {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {s : Set S} (hs : s.Finite) (c : S → ℝ)
    (hc : ∀ x ∉ s, c x = 0) : Measurable c := by
  intro t _
  have h1 : MeasurableSet (c ⁻¹' t ∩ s) := (hs.subset inter_subset_right).measurableSet
  by_cases h0 : (0 : ℝ) ∈ t
  · have he : c ⁻¹' t = (c ⁻¹' t ∩ s) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, hc x hx, h0]
    rw [he]
    exact h1.union hs.measurableSet.compl
  · have he : c ⁻¹' t = c ⁻¹' t ∩ s := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, hc x hx, h0]
    rw [he]
    exact h1

/-- Noncrossing trees whose rescaled Łukasiewicz path converges in law to the excursion of index `2`
and whose height is negligible with respect to their size converge in law to the Brownian
triangulation, whatever the embeddings. -/
theorem brownian_of_walk_height {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (P : (k : ℕ) → ProbabilityMeasure (NoncrossingTree (q k)))
    (B : ℕ → ℝ) (hB : ∀ k, 0 < B k)
    (hW : Tendsto (fun k => (P k).map (fun θ =>
      stepPath (shape (hq k) θ).increments (B k))) atTop (𝓝 (levyExcLaw 2)))
    (hH : ∀ ε > 0, Tendsto (fun k =>
      (P k : Measure (NoncrossingTree (q k))).real
        {θ | ε < ((shape (hq k) θ).treeHeight : ℝ) / q k}) atTop (𝓝 0)) :
    Tendsto (fun k => (P k).map noncrossingTreeCompacts) atTop
      (𝓝 brownianTriangulationLaw) := by
  classical
  let W (k : ℕ) (θ : NoncrossingTree (q k)) : D 1 ℝ :=
    stepPath (shape (hq k) θ).increments (B k)
  let H (k : ℕ) (θ : NoncrossingTree (q k)) : ℝ :=
    ((shape (hq k) θ).treeHeight : ℝ) / q k
  let F (k : ℕ) (θ : NoncrossingTree (q k)) : D 1 ℝ × ℝ := (W k θ, H k θ)
  let V (k : ℕ) (θ : NoncrossingTree (q k)) : NonemptyCompacts ClosedDisk :=
    noncrossingTreeCompacts θ
  let Q := (levyExcLaw 2).map (fun Z => (Z, (0 : ℝ)))
  have herr : ∀ ε > 0, Tendsto (fun k => (P k : Measure (NoncrossingTree (q k))).real
      {θ | ε < dist (H k θ) 0}) atTop (𝓝 0) := by
    intro ε hε
    apply (hH ε hε).congr'
    filter_upwards with k
    congr 1
    ext θ
    simp only [Set.mem_ofPred_eq, H, Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((shape (hq k) θ).treeHeight : ℝ) / q k)]
  have hlim : Tendsto (fun k => (P k).map (F k)) atTop (𝓝 Q) :=
    BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P
      (fun _ => measurable_from_top) (fun _ => measurable_from_top) hW herr
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hlim
  have hY₁ : (volume : Measure unitInterval).map (Prod.fst ∘ Y) =
      (levyExcLaw 2 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_fst hY, hYlaw]
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    have hF : Measurable (fun Z : D 1 ℝ => (Z, (0 : ℝ))) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst hF]
    simp [Function.comp_def]
  have hY₂ : ∀ᵐ ω ∂(volume : Measure unitInterval), (Y ω).2 = (0 : ℝ) := by
    apply (ae_map_iff hY.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mp
    rw [hYlaw]
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mpr (ae_of_all _ fun _ => rfl)
  have hsupp : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ n, X n ω ∈ Set.range (F n) := by
    rw [ae_all_iff]
    intro n
    have hfin : MeasurableSet (Set.range (F n)) := (Set.finite_range (F n)).measurableSet
    apply (ae_map_iff (hX n).aemeasurable hfin).mp
    rw [hXlaw n, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff measurable_from_top.aemeasurable hfin).mpr
      (ae_of_all _ fun θ => ⟨θ, rfl⟩)
  obtain ⟨g, hg, hglaw, hgood⟩ := ConditionedDissection.exists_brownian_path_section
  let Z := Prod.fst ∘ Y
  have hZ : Measurable Z := measurable_fst.comp hY
  let Φ : unitInterval → NonemptyCompacts ClosedDisk := continuousCompacts ∘ g ∘ Z
  have hΦ : Measurable Φ := measurable_continuousCompacts.comp (hg.comp hZ)
  have hlimit : (volume : Measure unitInterval).map Φ =
      (brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)) := by
    rw [← Measure.map_map measurable_continuousCompacts (hg.comp hZ),
      ← Measure.map_map hg hZ, hY₁, hglaw, brownianTriangulationLaw_eq_map,
      ProbabilityMeasure.toMeasure_map]
  have hpoint : ∀ᵐ ω ∂(volume : Measure unitInterval),
      ∀ θ : (k : ℕ) → NoncrossingTree (q k), (∀ k, F k (θ k) = X k ω) →
        Tendsto (fun k => V k (θ k)) atTop (𝓝 (Φ ω)) := by
    rw [← hY₁] at hgood
    filter_upwards [hconv, hY₂, ae_of_ae_map hZ.aemeasurable hgood] with ω hω hω2 he θ hθ
    obtain ⟨hZeq, hreg, hloop, hmin⟩ := he
    have hWalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop
        (𝓝 (ofContinuous (T := 1) (Real.sqrt 2 • g (Z ω)))) := by
      rw [← hZeq]
      apply (continuous_fst.continuousAt.tendsto.comp hω).congr'
      filter_upwards with k
      change (X k ω).1 = _
      rw [← hθ k]
    have hHeight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop
        (𝓝 0) := by
      rw [← hω2]
      apply (continuous_snd.continuousAt.tendsto.comp hω).congr'
      filter_upwards with k
      change (X k ω).2 = _
      rw [← hθ k]
    have h := tendsto_noncrossingTreeCompacts_continuous (Real.sqrt 2 • g (Z ω))
      hq θ B hB hHeight hWalk hreg.1 hloop hmin
    rw [continuousCompacts_smul _ (by positivity : 0 < Real.sqrt 2)] at h
    exact h
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint (k : ℕ) : ∫ x, f x ∂((P k).map noncrossingTreeCompacts :
      Measure (NonemptyCompacts ClosedDisk)) =
        ∫ θ, f (V k θ) ∂(P k : Measure (NoncrossingTree (q k))) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map measurable_from_top.aemeasurable f.continuous.aestronglyMeasurable
  have hL : ∫ x, f x ∂(brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)) =
      ∫ ω, f (Φ ω) ∂(volume : Measure unitInterval) := by
    rw [← hlimit]
    exact integral_map hΦ.aemeasurable f.continuous.aestronglyMeasurable
  simp only [hint, hL]
  have key : ∀ c : (k : ℕ) → D 1 ℝ × ℝ → ℝ, (∀ k x, |c k x| ≤ ‖f‖) →
      (∀ k x, x ∉ Set.range (F k) → c k x = 0) →
      (∀ k θ, ∃ θ', F k θ' = F k θ ∧ c k (F k θ) = f (V k θ')) →
      Tendsto (fun k => ∫ θ, c k (F k θ) ∂(P k : Measure (NoncrossingTree (q k)))) atTop
        (𝓝 (∫ ω, f (Φ ω) ∂(volume : Measure unitInterval))) := by
    intro c hcb hc0 hcsel
    have hcm (k : ℕ) : Measurable (c k) :=
      measurable_of_eq_zero_off_finite (Set.finite_range (F k)) (c k) (hc0 k)
    have heq (k : ℕ) : ∫ θ, c k (F k θ) ∂(P k : Measure (NoncrossingTree (q k))) =
        ∫ ω, c k (X k ω) ∂(volume : Measure unitInterval) := by
      have h1 : ∫ x, c k x ∂((P k : Measure (NoncrossingTree (q k))).map (F k)) =
          ∫ θ, c k (F k θ) ∂(P k : Measure (NoncrossingTree (q k))) :=
        integral_map measurable_from_top.aemeasurable (hcm k).aestronglyMeasurable
      have h2 : ∫ x, c k x ∂(Measure.map (X k) (volume : Measure unitInterval)) =
          ∫ ω, c k (X k ω) ∂(volume : Measure unitInterval) :=
        integral_map (hX k).aemeasurable (hcm k).aestronglyMeasurable
      rw [← h1, ← h2, hXlaw k, ProbabilityMeasure.toMeasure_map]
    simp only [heq]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => ((hcm k).comp (hX k)).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hcb k (X k ω)) ?_
    filter_upwards [hsupp, hpoint] with ω hω hωp
    choose θ hθ using hω
    choose θ' hθ' hθc using fun k => hcsel k (θ k)
    have hf := (f.continuous.tendsto _).comp (hωp θ' fun k => (hθ' k).trans (hθ k))
    apply hf.congr'
    filter_upwards with k
    simp only [Function.comp_apply]
    rw [← hθ k, hθc k]
  let fib (k : ℕ) (x : D 1 ℝ × ℝ) : Finset (NoncrossingTree (q k)) :=
    Finset.univ.filter fun θ => F k θ = x
  have hfib (k : ℕ) (x : D 1 ℝ × ℝ) (θ : NoncrossingTree (q k)) :
      θ ∈ fib k x ↔ F k θ = x := by
    simp [fib]
  have hmemfib (k : ℕ) (θ : NoncrossingTree (q k)) : θ ∈ fib k (F k θ) :=
    (hfib k _ θ).mpr rfl
  have hoff (k : ℕ) (x : D 1 ℝ × ℝ) (hx : x ∉ Set.range (F k)) : ¬ (fib k x).Nonempty := by
    rintro ⟨θ, hθ⟩
    exact hx ⟨θ, (hfib k x θ).mp hθ⟩
  have hfb (k : ℕ) (θ : NoncrossingTree (q k)) : |f (V k θ)| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (V k θ)
  let u (k : ℕ) (x : D 1 ℝ × ℝ) : ℝ :=
    if h : (fib k x).Nonempty then (fib k x).sup' h fun θ => f (V k θ) else 0
  let l (k : ℕ) (x : D 1 ℝ × ℝ) : ℝ :=
    if h : (fib k x).Nonempty then (fib k x).inf' h fun θ => f (V k θ) else 0
  have hu : Tendsto (fun k => ∫ θ, u k (F k θ) ∂(P k : Measure (NoncrossingTree (q k))))
      atTop (𝓝 (∫ ω, f (Φ ω) ∂(volume : Measure unitInterval))) := by
    refine key u (fun k x => ?_) (fun k x hx => ?_) (fun k θ => ?_)
    · by_cases h : (fib k x).Nonempty
      · obtain ⟨θ, -, heq⟩ := Finset.exists_mem_eq_sup' h fun θ => f (V k θ)
        simp only [u, h, ↓reduceDIte, heq]
        exact hfb k θ
      · simp [u, h]
    · simp [u, hoff k x hx]
    · have hne : (fib k (F k θ)).Nonempty := ⟨θ, hmemfib k θ⟩
      obtain ⟨θ', hθ', heq⟩ := Finset.exists_mem_eq_sup' hne fun θ => f (V k θ)
      exact ⟨θ', (hfib k _ θ').mp hθ', by simp only [u, hne, ↓reduceDIte, heq]⟩
  have hl : Tendsto (fun k => ∫ θ, l k (F k θ) ∂(P k : Measure (NoncrossingTree (q k))))
      atTop (𝓝 (∫ ω, f (Φ ω) ∂(volume : Measure unitInterval))) := by
    refine key l (fun k x => ?_) (fun k x hx => ?_) (fun k θ => ?_)
    · by_cases h : (fib k x).Nonempty
      · obtain ⟨θ, -, heq⟩ := Finset.exists_mem_eq_inf' h fun θ => f (V k θ)
        simp only [l, h, ↓reduceDIte, heq]
        exact hfb k θ
      · simp [l, h]
    · simp [l, hoff k x hx]
    · have hne : (fib k (F k θ)).Nonempty := ⟨θ, hmemfib k θ⟩
      obtain ⟨θ', hθ', heq⟩ := Finset.exists_mem_eq_inf' hne fun θ => f (V k θ)
      exact ⟨θ', (hfib k _ θ').mp hθ', by simp only [l, hne, ↓reduceDIte, heq]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun k => ?_) (fun k => ?_)
  · refine integral_mono Integrable.of_finite Integrable.of_finite (fun θ => ?_)
    have hne : (fib k (F k θ)).Nonempty := ⟨θ, hmemfib k θ⟩
    simp only [l, hne, ↓reduceDIte]
    exact Finset.inf'_le (f := fun θ => f (V k θ)) (hmemfib k θ)
  · refine integral_mono Integrable.of_finite Integrable.of_finite (fun θ => ?_)
    have hne : (fib k (F k θ)).Nonempty := ⟨θ, hmemfib k θ⟩
    simp only [u, hne, ↓reduceDIte]
    exact Finset.le_sup' (f := fun θ => f (V k θ)) (hmemfib k θ)

private theorem isProbabilityMeasure_of_map_treeShape {μ : PMF ℕ} {n : ℕ}
    (hn : bgwLaw μ (sizeSet n) ≠ 0) (Q : Measure (NoncrossingTree n))
    (hQ : Q.map treeShape = condBgwLaw μ n) : IsProbabilityMeasure Q := by
  have hn' := (admissible_iff_bgwLaw_sizeSet_ne_zero n).mpr hn
  let _ : IsProbabilityMeasure (condBgwLaw μ n) := by
    rw [condBgwLaw_eq_exactPlaneTreeLaw hn']
    infer_instance
  refine ⟨?_⟩
  have hm := congrArg (fun ν : Measure PlaneTree => ν Set.univ) hQ
  have hmap : (Q.map treeShape) Set.univ = Q Set.univ := by
    rw [Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ]
  rw [hmap] at hm
  exact hm.trans measure_univ

/-- Proposition 4.1. -/
theorem proposition4_1 (f : C(unitInterval, ℝ)) (hf : ∀ t, 0 ≤ f t) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hmin : DistinctLocalMinima f) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (θ : (k : ℕ) → NoncrossingTree (N k))
    (hheight : Tendsto (fun k => ((treeShape (θ k)).treeHeight : ℝ) / N k) atTop (𝓝 0))
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hwalk : TendstoUniformly
      (fun (k : ℕ) (s : unitInterval) => lukPath (treeShape (θ k)) (B k) s) f atTop) :
    Tendsto (fun k => noncrossingTreeCompacts (θ k)) atTop (𝓝 (continuousCompacts f)) := by
  have _ := hN
  have hwalkD : Tendsto (fun k => lukPath (treeShape (θ k)) (B k)) atTop
      (𝓝 (ofContinuous f)) := tendsto_skorokhod_of_tendstoUniformly hwalk
  obtain ⟨m, hm⟩ := (hB.eventually_gt_atTop 0).exists_forall_of_atTop
  apply (tendsto_add_atTop_iff_nat m).mp
  have h := tendsto_noncrossingTreeCompacts_continuous f
    (fun k => size_pos (θ (k + m))) (fun k => θ (k + m)) (fun k => B (k + m))
    (fun k => hm (k + m) (by omega))
    (hheight.comp (tendsto_add_atTop_nat m))
    (hwalkD.comp (tendsto_add_atTop_nat m)) hmin (hf0.trans hf1.symm)
    (by simpa only [hf0] using hf)
  simpa only [treeShape, lukPath] using h

/-- Corollary 4.2. -/
theorem corollary4_2 {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : Summable fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal)
    (P : (n : ℕ) → Measure (NoncrossingTree n))
    (hP : ∀ n, bgwLaw μ (sizeSet n) ≠ 0 → (P n).map treeShape = condBgwLaw μ n) :
    ConvergesInLaw (fun n => (P n).map noncrossingTreeCompacts)
      (along fun n => bgwLaw μ (sizeSet n) ≠ 0) (uniformTriangulationLaw 2) := by
  classical
  rw [show uniformTriangulationLaw 2 = (brownianTriangulationLaw :
    Measure (NonemptyCompacts ClosedDisk)) by simp [uniformTriangulationLaw]]
  intro f
  let _ : (along fun n => bgwLaw μ (sizeSet n) ≠ 0).IsCountablyGenerated := by
    exact (Filter.atTop_basis.inf_principal _).isCountablyGenerated
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hpa : ∀ᶠ k in atTop, bgwLaw μ (sizeSet (q k)) ≠ 0 :=
    hq.eventually ((eventually_principal.mpr fun _ h => h).filter_mono inf_le_right)
  have hqa : ∀ᶠ k in atTop, Admissible μ (q k) :=
    hpa.mono fun k hk => (admissible_iff_bgwLaw_sizeSet_ne_zero _).mpr hk
  obtain ⟨k₀, hk₀⟩ := hqa.exists
  let q' k := if Admissible μ (q k) then q k else q k₀
  have hqeq : q =ᶠ[atTop] q' := hqa.mono fun k hk => (ite_eq_left hk).symm
  have hq'top := (hq.mono_right (show
    (along fun n => bgwLaw μ (sizeSet n) ≠ 0) ≤ atTop from inf_le_left)).congr' hqeq
  have hq'a (k : ℕ) : Admissible μ (q' k) := by
    dsimp [q']
    split <;> assumption
  have hq'pos (k : ℕ) : 0 < q' k := by
    by_contra hn
    have hz : q' k = 0 := by omega
    exact hq'a k (by simp [hz, LocallyFinite.sizeEvent_zero])
  let P' (k : ℕ) : ProbabilityMeasure (NoncrossingTree (q' k)) :=
    ⟨P (q' k), isProbabilityMeasure_of_map_treeShape
      ((admissible_iff_bgwLaw_sizeSet_ne_zero _).mp (hq'a k)) _
      (hP _ ((admissible_iff_bgwLaw_sizeSet_ne_zero _).mp (hq'a k)))⟩
  have hshape (k : ℕ) : (P' k : Measure (NoncrossingTree (q' k))).map treeShape =
      (BGW.Looptrees.exactPlaneTreeLaw μ (q' k) : Measure PlaneTree) := by
    change (P (q' k)).map treeShape = _
    exact (hP _ ((admissible_iff_bgwLaw_sizeSet_ne_zero _).mp (hq'a k))).trans
      (condBgwLaw_eq_exactPlaneTreeLaw (hq'a k))
  let B : ℕ → ℝ := fun n =>
    (Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw μ) / Real.sqrt 2) * Real.sqrt n
  have hB : StableDomain μ 2 B :=
    BGW.StableTrees.Scalar.stableDomain_of_finiteVariance hc hne
      (memLp_offspring_of_summable_second_moment hvar)
  have hW : Tendsto (fun k => (P' k).map (fun θ =>
      stepPath (shape (hq'pos k) θ).increments (B (q' k)))) atTop
      (𝓝 (levyExcLaw 2)) := by
    apply (BGW.Looptrees.tendsto_exactPlaneTree_stepPath hB hq'top hq'a).congr'
    filter_upwards with k
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, ← hshape k]
    rw [Measure.map_map measurable_from_top measurable_from_top]
    rfl
  have hH : ∀ ε > 0, Tendsto (fun k =>
      (P' k : Measure (NoncrossingTree (q' k))).real
        {θ | ε < ((shape (hq'pos k) θ).treeHeight : ℝ) / q' k}) atTop (𝓝 0) := by
    intro ε hε
    apply (exactPlaneTree_height_sublinear hB hq'top hq'a ε hε).congr'
    filter_upwards with k
    rw [measureReal_def, measureReal_def, ← hshape k,
      Measure.map_apply measurable_from_top MeasurableSet.of_discrete]
    rfl
  have hlim := brownian_of_walk_height hq'pos P' (fun k => B (q' k))
    (fun k => BGW.Looptrees.norming_pos_of_admissible hB (hq'a k)) hW hH
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f).congr'
  filter_upwards [hqeq] with k hk
  change (∫ x, f x ∂((P (q' k)).map noncrossingTreeCompacts)) = _
  simp only [Function.comp_apply]
  rw [← hk]

end

end TriangulatingStableLaminations.Proofs
