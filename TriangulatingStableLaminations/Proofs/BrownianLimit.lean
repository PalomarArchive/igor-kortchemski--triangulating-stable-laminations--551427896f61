/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.CodingPath
import BGW.Laminations.BrownianWalkApproximationAux
import BGW.Laminations.ConditionedDissectionBrownianAux
import BGW.Looptrees.ParameterTwo
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proofs: Remark 3.5
-/

public section

open Set Filter Topology MeasureTheory TopologicalSpace
open BGW BGW.Skorokhod BGW.StableTrees BGW.Laminations
open scoped ENNReal NNReal Topology BGW.Laminations

namespace TriangulatingStableLaminations.Proofs

private theorem leftLim_dist_le (Z : D 1 ℝ) (f : C(unitInterval, ℝ)) {η : ℝ}
    (h : ∀ t, dist (Z t) (f t) ≤ η) (s : unitInterval) :
    dist (Function.leftLim Z s) (f s) ≤ η := by
  by_cases hs : s = 0
  · subst s
    rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot]
    exact h 0
  · let := nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr hs⟩
    exact le_of_tendsto
      (((isCadlag Z).tendsto_nhdsLT_leftLim s).dist
        (f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
      (Eventually.of_forall h)

private theorem leftLim_sSup_le_level (Z : D 1 ℝ)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    {S : Set unitInterval} (hne : S.Nonempty) {L : ℝ} (hS : ∀ t ∈ S, Z t ≤ L) :
    Function.leftLim Z (sSup S) ≤ L := by
  by_cases hm : sSup S ∈ S
  · exact (hj _).trans (hS _ hm)
  by_contra! h
  obtain ⟨x, hx⟩ := hne
  have hxlt : x < sSup S := lt_of_le_of_ne (le_sSup hx) (fun he => hm (he ▸ hx))
  obtain ⟨y, hy, hwin⟩ := (nhdsLT_basis_of_exists_lt ⟨x, hxlt⟩).mem_iff.mp
    (((isCadlag Z).tendsto_nhdsLT_leftLim (sSup S)).eventually (Ioi_mem_nhds h))
  obtain ⟨t, ht, hyt⟩ := lt_sSup_iff.mp hy
  exact (hS t ht).not_gt (hwin ⟨hyt, lt_of_le_of_ne (le_sSup ht) (fun he => hm (he ▸ ht))⟩)

private theorem firstReturn_in_windows (Z : D 1 ℝ)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    {a b c d : unitInterval} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    {L η : ℝ} (ha : Z a ≤ L) (hd : Z d ≤ L - 2 * η)
    (hleft : L < Function.leftLim Z b) (hmiddle : ∀ t ∈ Icc b c, L < Z t)
    (hjump : ∀ t, Z t - Function.leftLim Z t ≤ 2 * η) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc c d, IsFirstReturn Z u v := by
  -- Start at the last passage below or at the level before the high middle interval.
  let S : Set unitInterval := {t | t ≤ b ∧ Z t ≤ L}
  let u := sSup S
  have haS : a ∈ S := ⟨hab.le, ha⟩
  have hau : a ≤ u := le_sSup haS
  have hleftu : Function.leftLim Z u ≤ L :=
    leftLim_sSup_le_level Z hj ⟨a, haS⟩ (fun _ ht => ht.2)
  obtain ⟨y, hy, hwin⟩ := (nhdsLT_basis_of_exists_lt ⟨a, hab⟩).mem_iff.mp
    (((isCadlag Z).tendsto_nhdsLT_leftLim b).eventually (Ioi_mem_nhds hleft))
  have huy : u ≤ y := by
    apply sSup_le
    intro t ht
    by_contra! hyt
    have htb : t < b := lt_of_le_of_ne ht.1 (fun he => ht.2.not_gt (he ▸ hleft.trans_le (hj b)))
    exact ht.2.not_gt (hwin ⟨hyt, htb⟩)
  have hub : u < b := huy.trans_lt hy
  have hhigh (r : unitInterval) (hr : r ∈ Ioc u c) : L < Z r := by
    by_cases hrb : r ≤ b
    · exact lt_of_not_ge (fun h => hr.1.not_ge (le_sSup (show r ∈ S from ⟨hrb, h⟩)))
    · exact hmiddle r ⟨le_of_not_ge hrb, hr.2⟩
  have hZu : L ≤ Z u := by
    let := nhdsGT_neBot_of_exists_gt ⟨b, hub⟩
    apply ge_of_tendsto ((isCadlag Z).isRightContinuous u)
    filter_upwards [Ioo_mem_nhdsGT hub] with r hr
    exact (hhigh r ⟨hr.1, hr.2.le.trans hbc⟩).le
  have hd' : Z d ≤ Function.leftLim Z u := by linarith [hjump u]
  -- The jump bound puts the final low value below the return level.
  let T : Set unitInterval := {t | u < t ∧ Z t ≤ Function.leftLim Z u}
  have hdT : d ∈ T := ⟨hub.trans_le hbc |>.trans hcd, hd'⟩
  have hT : T.Nonempty := ⟨d, hdT⟩
  let v := sInf T
  have hcv : c ≤ v := by
    apply le_sInf
    intro t ht
    by_contra! htc
    exact ht.2.not_gt (hleftu.trans_lt (hhigh t ⟨ht.1, htc.le⟩))
  exact ⟨u, ⟨hau, hub.le⟩, v, ⟨hcv, sInf_le hdT⟩,
    hub.trans_le (hbc.trans hcv), Set.Icc.coe_sInf zero_le_one hT⟩

private theorem approximates_cadlag (f : C(unitInterval, ℝ)) (hf : DistinctLocalMinima f)
    (hloop : f 0 = f 1) (hmin : ∀ t, f 0 ≤ f t)
    (Z : ℕ → D 1 ℝ) (hgood : ∀ n, IsCodingPath (Z n))
    (hZ : Tendsto Z atTop (𝓝 (ofContinuous (T := 1) f))) :
    ApproximatesRelation (continuousChordRelation f) (fun n => cadlagChordRelation (Z n)) := by
  have hu := tendsto_iSup_dist_of_tendsto_ofContinuous hZ
  have hordered {s t : unitInterval} (hst : s < t) (hp : (s, t) ∈ continuousChordRelation f)
      {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∃ q ∈ cadlagChordRelation (Z n),
        dist (s, t) q < ε := by
    by_cases hroot : (s, t) = (0, 1)
    · rw [hroot]
      exact Eventually.of_forall fun n => ⟨(0, 1), Or.inr (Or.inl
        ((isFirstReturn_iff (Z n) (hgood n).jump_nonneg).mpr (by
          rw [leftLim_eq_of_isBot (f := Z n) (a := (0 : unitInterval)) isBot_bot,
            (hgood n).zero, (hgood n).one]
          exact ⟨zero_lt_one, rfl, fun r hr => (hgood n).pos r hr.1 hr.2⟩))),
        by simpa using hε⟩
    obtain ⟨a, b, c, d, hab, hbc, hcd, hs, ht, L, ha, hd, hm⟩ :=
      ConditionedDissection.chord_windows f hf hmin (hloop ▸ hmin) hst hroot hp hε
    obtain ⟨x, hx, hxMin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hbc) f.continuous.continuousOn
    have hmidMin (r : unitInterval) (hr : r ∈ Icc b c) : f x ≤ f r := hxMin hr
    let η := min (L - f a) (min ((L - f d) / 3) (f x - L)) / 2
    have hη : 0 < η := by
      exact half_pos (lt_min (sub_pos.mpr ha)
        (lt_min (div_pos (sub_pos.mpr hd) (by norm_num)) (sub_pos.mpr (hm x hx))))
    have hηa : 2 * η ≤ L - f a := by
      dsimp [η]
      linarith [min_le_left (L - f a) (min ((L - f d) / 3) (f x - L))]
    have hηd : 2 * η ≤ (L - f d) / 3 := by
      dsimp [η]
      linarith [(min_le_right (L - f a) _).trans (min_le_left ((L - f d) / 3) (f x - L))]
    have hηx : 2 * η ≤ f x - L := by
      dsimp [η]
      linarith [(min_le_right (L - f a) _).trans (min_le_right ((L - f d) / 3) (f x - L))]
    filter_upwards [hu.eventually (Iio_mem_nhds hη)] with n hn
    have hbdd := bddAbove_range_dist (Z n) (ofContinuous (T := 1) f) (OrderIso.refl _)
    have hclose (r : unitInterval) : dist (Z n r) (f r) ≤ η :=
      (le_ciSup hbdd r).trans hn.le
    have hv (r : unitInterval) : |Z n r - f r| ≤ η := by
      simpa only [Real.dist_eq] using hclose r
    have hl (r : unitInterval) : |Function.leftLim (Z n) r - f r| ≤ η := by
      simpa only [Real.dist_eq] using leftLim_dist_le (Z n) f hclose r
    obtain ⟨u, hu, v, hv', hret⟩ := firstReturn_in_windows (Z n) (hgood n).jump_nonneg hab hbc hcd
      (L := L) (η := η)
      (by linarith [(abs_le.mp (hv a)).2])
      (by linarith [(abs_le.mp (hv d)).2])
      (by linarith [(abs_le.mp (hl b)).1, hmidMin b ⟨le_rfl, hbc⟩])
      (fun r hr => by linarith [(abs_le.mp (hv r)).1, hmidMin r hr])
      (fun r => by linarith [(abs_le.mp (hv r)).2, (abs_le.mp (hl r)).1])
    exact ⟨(u, v), Or.inr (Or.inl hret), max_lt (hs u hu) (ht v hv')⟩
  rintro ⟨s, t⟩ hp ε hε
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hordered hst hp hε
  · exact Eventually.of_forall fun n => ⟨(s, s), cadlagChordRelation_refl (Z n) s,
      by simpa using hε⟩
  · filter_upwards [hordered hts ((continuousChordRelation_symm f).mp hp) hε] with n hn
    obtain ⟨⟨v, u⟩, hq, hclose⟩ := hn
    exact ⟨(u, v), (cadlagChordRelation_symm _).mp hq,
      max_lt (max_lt_iff.mp hclose).2 (max_lt_iff.mp hclose).1⟩

-- Every compact coding considered here contains the first-return chords and is noncrossing.
private def codingGraph : Set (D 1 ℝ × NonemptyCompacts ClosedDisk) :=
  {p | IsCodingPath p.1 ∧ ∃ R : Set (unitInterval × unitInterval),
    cadlagChordRelation p.1 ⊆ R ∧ NonCrossingFamily R ∧ p.2 = codedCompactsOfRelation R}

private theorem brownian_graph_fiber (f : C(unitInterval, ℝ)) (hf : DistinctLocalMinima f)
    (hloop : f 0 = f 1) (hmin : ∀ t, f 0 ≤ f t) {K : NonemptyCompacts ClosedDisk}
    (hK : (ofContinuous (T := 1) f, K) ∈ closure codingGraph) :
    K = cadlagCompacts (ofContinuous (T := 1) f) := by
  obtain ⟨p, hp, hpLim⟩ := mem_closure_iff_seq_limit.mp hK
  have hgood (n : ℕ) : IsCodingPath (p n).1 := (hp n).1
  choose R hsub hnc hR using fun n => (hp n).2
  have hz : Tendsto (fun n => (p n).1) atTop (𝓝 (ofContinuous (T := 1) f)) :=
    (continuous_fst.tendsto _).comp hpLim
  have happ := approximates_cadlag f hf hloop hmin (fun n => (p n).1) hgood hz
  have hforward : ApproximatesRelation (continuousChordRelation f) R := by
    intro q hq ε hε
    filter_upwards [happ q hq ε hε] with n hn
    obtain ⟨r, hr, hdist⟩ := hn
    exact ⟨r, hsub n hr, hdist⟩
  have hL : Tendsto (fun n => (p n).2) atTop (𝓝 (continuousCompacts f)) := by
    have hcoding : continuousCompacts f = codedCompactsOfRelation (continuousChordRelation f) := by
      apply NonemptyCompacts.ext
      rw [coe_continuousCompacts]
      exact (BrownianAux.isCompact_codedSet_continuousChordRelation f).isClosed.closure_eq.symm
    simpa only [hR, hcoding] using
      tendsto_codedCompactsOfRelation_of_maximal R (continuousChordRelation f)
        hforward hnc (continuousCompacts_maximal f hloop hmin)
  rw [cadlagCompacts_ofContinuous_of_regular f hf hloop hmin]
  exact tendsto_nhds_unique ((continuous_snd.tendsto _).comp hpLim) hL

private theorem convergence_of_codingGraph {a : ℕ → ℝ} (ha : ∀ n, a n < 2)
    (hlim : Tendsto a atTop (𝓝 2)) {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (Z : ℕ → Ω → D 1 ℝ) (hZ : ∀ n, AEMeasurable (Z n) (P n))
    (hlaw : ∀ n, (P n).map (Z n) = (levyExcLaw (a n) : Measure (D 1 ℝ)))
    (K : ℕ → Ω → NonemptyCompacts ClosedDisk) (hK : ∀ n, AEMeasurable (K n) (P n))
    (hgraph : ∀ n, ∀ᵐ ω ∂P n, (Z n ω, K n ω) ∈ codingGraph) :
    ConvergesInLaw (fun n => (P n).map (K n)) atTop (uniformTriangulationLaw 2) := by
  let : OpensMeasurableSpace (D 1 ℝ) :=
    @BorelSpace.opensMeasurable (D 1 ℝ) _ _ BGW.Skorokhod.instBorelSpace
  let ν (n : ℕ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
    ⟨(P n).map (K n), ⟨by
      rw [Measure.map_apply_of_aemeasurable (hK n) MeasurableSet.univ, preimage_univ,
        ← preimage_univ (f := Z n), ← Measure.map_apply_of_aemeasurable (hZ n) MeasurableSet.univ,
        hlaw n, measure_univ]⟩⟩
  have hpaths : Tendsto (fun n => levyExcLaw (a n)) atTop (𝓝 (levyExcLaw 2)) :=
    BGW.Looptrees.tendsto_levyExcLaw_at_two.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall ha⟩)
  have hweak : Tendsto ν atTop (𝓝 (stableLaminationLaw 2)) := by
    apply tendsto_of_forall_isClosed_limsup_le'
    intro F hF
    -- The projection is closed because the space of nonempty disk compacts is compact.
    let A : Set (D 1 ℝ) := Prod.fst '' (closure codingGraph ∩ Prod.snd ⁻¹' F)
    have hA : IsClosed A :=
      isClosedMap_fst_of_compactSpace _ (isClosed_closure.inter (hF.preimage continuous_snd))
    have hνA (n : ℕ) : (ν n : Measure (NonemptyCompacts ClosedDisk)) F ≤
        (levyExcLaw (a n) : Measure (D 1 ℝ)) A := by
      change ((P n).map (K n)) F ≤ _
      rw [← hlaw n, Measure.map_apply_of_aemeasurable (hK n) hF.measurableSet,
        Measure.map_apply_of_aemeasurable (hZ n) hA.measurableSet]
      apply measure_mono_ae
      filter_upwards [hgraph n] with ω hω hmem
      exact ⟨(Z n ω, K n ω), ⟨subset_closure hω, hmem⟩, rfl⟩
    refine (limsup_le_limsup (Eventually.of_forall hνA)).trans
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hpaths hA).trans ?_)
    rw [stableLaminationLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply_of_aemeasurable aemeasurable_cadlagCompacts_levyExcLaw_two hF.measurableSet]
    obtain ⟨g, -, -, hg⟩ := ConditionedDissection.exists_brownian_path_section
    apply measure_mono_ae
    filter_upwards [hg] with z hz hzA
    obtain ⟨⟨p, k⟩, ⟨hpk, hkF⟩, hpz⟩ := hzA
    change p = z at hpz
    subst p
    rw [hz.1] at hpk ⊢
    change cadlagCompacts (ofContinuous (T := 1) (Real.sqrt 2 • g z)) ∈ F
    rw [← brownian_graph_fiber _ hz.2.1.1 hz.2.2.1 hz.2.2.2 hpk]
    exact hkF
  simp only [uniformTriangulationLaw, lt_self_iff_false, ite_false]
  rw [stableLaminationLaw_two] at hweak
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak

/-- Remark 3.5, convergence of stable laminations to the Brownian triangulation. -/
theorem remark3_5_stable {a : ℕ → ℝ} (ha : ∀ k, 1 < a k ∧ a k < 2)
    (hlim : Tendsto a atTop (𝓝 2)) :
    ConvergesInLaw (fun k => (stableLaminationLaw (a k) : Measure (NonemptyCompacts ClosedDisk)))
      atTop (uniformTriangulationLaw 2) := by
  simp only [stableLaminationLaw, ProbabilityMeasure.toMeasure_map]
  apply convergence_of_codingGraph (fun k => (ha k).2) hlim
    (fun k => (levyExcLaw (a k) : Measure (D 1 ℝ))) (fun _ => id)
    (fun _ => measurable_id.aemeasurable) (fun _ => Measure.map_id)
    (fun _ => cadlagCompacts) (fun k => aemeasurable_cadlagCompacts_levyExcLaw (ha k))
  intro k
  filter_upwards [ae_isCodingPath (ha k)] with z hz
  exact ⟨hz, cadlagChordRelation z, Subset.rfl,
    nonCrossingFamily_cadlagChordRelation z hz.jump_nonneg, rfl⟩

/-- Remark 3.5, convergence of labelled stable triangulations to the Brownian triangulation. -/
theorem remark3_5_triangulated {a : ℕ → ℝ} (ha : ∀ k, 1 < a k ∧ a k < 2)
    (hlim : Tendsto a atTop (𝓝 2)) {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (Z : ℕ → Ω → D 1 ℝ) (hZ : ∀ k, AEMeasurable (Z k) (P k))
    (hlaw : ∀ k, (P k).map (Z k) = (levyExcLaw (a k) : Measure (D 1 ℝ)))
    (ℓ : ℕ → Ω → unitInterval → unitInterval)
    (hmeas : ∀ k, AEMeasurable (fun ω => triangulatedCompacts (Z k ω) (ℓ k ω)) (P k)) :
    ConvergesInLaw (fun k => (P k).map fun ω => triangulatedCompacts (Z k ω) (ℓ k ω))
      atTop (uniformTriangulationLaw 2) := by
  apply convergence_of_codingGraph (fun k => (ha k).2) hlim P Z hZ hlaw _ hmeas
  intro k
  have hgood := ae_isCodingPath (ha k)
  rw [← hlaw k] at hgood
  filter_upwards [ae_of_ae_map (hZ k) hgood] with ω hω
  exact ⟨hω, triangulatedChordRelation (Z k ω) (ℓ k ω), subset_union_left,
    nonCrossingFamily_triangulatedChordRelation (Z k ω) hω.one hω.pos hω.jump_nonneg (ℓ k ω),
    rfl⟩

end TriangulatingStableLaminations.Proofs
