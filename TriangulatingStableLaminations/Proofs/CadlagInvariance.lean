/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.CadlagInvarianceAux
import BGW.Laminations.CadlagApproximationAux

/-!
# Proofs: Proposition 4.6
-/

public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal BigOperators BGW.Laminations
open BGW BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree

namespace TriangulatingStableLaminations.Proofs

noncomputable section

open N10

private theorem le_leftLim_from_window (Z : D 1 ℝ) {a u : unitInterval}
    (hau : a < u) {L : ℝ} (h : ∀ v ∈ Ioo a u, L ≤ Z v) :
    L ≤ Function.leftLim Z u := by
  let _ : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hau⟩
  exact ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim u)
    (Filter.Eventually.mono (Ioo_mem_nhdsLT hau) h)

private theorem interval_lower_bound (Z : D 1 ℝ) (hZ : IsCodingPath Z)
    {s t a b : unitInterval} {h : ℝ} (hsa : s < a) (hab : a ≤ b) (hbt : b < t)
    (hmid : ∀ v ∈ Ioo s t, h < Z v) :
    ∃ L > h, ∀ v ∈ Icc a b, L ≤ Z v := by
  obtain ⟨v, hv, he⟩ := exists_eq_cadlagWindowInf Z hZ.one hZ.pos hZ.jump_nonneg hZ.h3
    (a := (a : ℝ)) (b := (b : ℝ)) ⟨a, le_rfl, hab⟩
  exact ⟨Z v, hmid v ⟨hsa.trans_le hv.1, hv.2.trans_lt hbt⟩, fun u hu =>
    he.trans_le (cadlagWindowInf_le Z hu)⟩

private theorem return_continuousAt (Z : D 1 ℝ) (hZ : IsCodingPath Z)
    {s t : unitInterval} (hst : s < t) (ht : Z t = Function.leftLim Z s)
    (hmid : ∀ v ∈ Ioo s t, Function.leftLim Z s < Z v) : ContinuousAt Z t := by
  apply continuousAt_of_cadlag_leftLim_eq
  apply le_antisymm (hZ.jump_nonneg t)
  by_contra! h
  rcases t.2.2.lt_or_eq with ht1 | ht1
  · obtain ⟨v, hv, hvl⟩ := exists_lt_leftLim_of_dropsBefore Z hZ.h3 hst ht1 (sub_pos.mpr h)
    have hh := hmid v hv
    linarith
  · have he : t = 1 := Subtype.ext ht1
    subst t
    exact h.ne (cadlag_leftLim_one_eq Z hZ.one hZ.pos hZ.jump_nonneg)

private theorem endpoint_bands {s t : unitInterval} (hst : s < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ b c : unitInterval, s < b ∧ b < c ∧ c < t ∧
      dist s b < ε / 2 ∧ dist t c < ε / 2 := by
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hst
  obtain ⟨b₀, hb₀, hb⟩ := exists_Ico_subset_of_mem_nhds
    (Metric.ball_mem_nhds s (half_pos hε)) ⟨m, hm₁⟩
  obtain ⟨c₀, hc₀, hc⟩ := exists_Ioc_subset_of_mem_nhds
    (Metric.ball_mem_nhds t (half_pos hε)) ⟨m, hm₂⟩
  obtain ⟨b, hsb, hbm⟩ := exists_between (lt_min hm₁ hb₀)
  obtain ⟨c, hmc, hct⟩ := exists_between (max_lt hm₂ hc₀)
  refine ⟨b, c, hsb, ?_, hct, ?_, ?_⟩
  · exact (hbm.trans_le (min_le_left _ _)).trans ((le_max_left _ _).trans_lt hmc)
  · rw [dist_comm]; exact hb ⟨hsb.le, hbm.trans_le (min_le_right _ _)⟩
  · rw [dist_comm]; exact hc ⟨(le_max_right _ _).trans_lt hmc, hct.le⟩

private theorem nonempty_returnWindow_continuous (Z : D 1 ℝ) (hZ : IsCodingPath Z)
    {s t : unitInterval} (hst : s < t) (hs : ContinuousAt Z s) (ht : ContinuousAt Z t)
    (hval : Z t = Z s) (hmid : ∀ v ∈ Ioo s t, Z s < Z v)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (ReturnWindow Z s t ε) := by
  obtain ⟨b, c, hsb, hbc, hct, hb, hc⟩ := endpoint_bands hst hε
  obtain ⟨L, hL, hbar⟩ := interval_lower_bound Z hZ hsb hbc.le hct hmid
  let H := (Z s + L) / 2
  have hH : Z s < H := by dsimp [H]; linarith
  have hHL : H < L := by dsimp [H]; linarith
  let K := (Z s + H) / 2
  have hK : Z s < K := by dsimp [K]; linarith
  have hKH : K < H := by dsimp [K]; linarith
  obtain ⟨b₁, hb₁, hnearL⟩ := exists_Ico_subset_of_mem_nhds
    (hs (Iio_mem_nhds hK)) ⟨b, hsb⟩
  obtain ⟨c₁, hc₁, hnearR⟩ := exists_Ioc_subset_of_mem_nhds
    (ht (Iio_mem_nhds (hval.symm ▸ hK))) ⟨c, hct⟩
  obtain ⟨l, hsl, hl⟩ := exists_between (lt_min hsb hb₁)
  obtain ⟨r, hr, hrt⟩ := exists_between (max_lt hct hc₁)
  have hlb := hl.trans_le (min_le_left b b₁)
  have hcr := (le_max_left c c₁).trans_lt hr
  have hlr := hlb.trans (hbc.trans hcr)
  obtain ⟨l₀, hsl₀, hl₀l⟩ := exists_between hsl
  obtain ⟨P, hP, hp⟩ := interval_lower_bound Z hZ hsl₀ (hl₀l.le.trans hlr.le) hrt hmid
  let A := (Z s + P) / 2
  have hA : Z s < A := by dsimp [A]; linarith
  have hAP : A < P := by dsimp [A]; linarith
  obtain ⟨x₀, hx₀, hx⟩ := exists_Ico_subset_of_mem_nhds (hs (Iio_mem_nhds hA)) ⟨l, hsl⟩
  obtain ⟨y₀, hy₀, hy⟩ := exists_Ioc_subset_of_mem_nhds
    (ht (Iio_mem_nhds (show Z t < A by rwa [hval]))) ⟨r, hrt⟩
  obtain ⟨e, hse, he⟩ := exists_between (lt_min hsl hx₀)
  have hel := he.trans_le (min_le_left l x₀)
  obtain ⟨a, hsa, hae⟩ := exists_between hse
  obtain ⟨y, hry, hyt⟩ := exists_between (max_lt hrt hy₀)
  have hry' := (le_max_left r y₀).trans_lt hry
  have hay := (hae.trans hel).trans (hlr.trans hry')
  obtain ⟨Q, hQ, hq⟩ := interval_lower_bound Z hZ hsa hay.le hyt hmid
  let M := (Z s + Q) / 2
  have hM : Z s < M := by dsimp [M]; linarith
  have hMQ : M < Q := by dsimp [M]; linarith
  let U := (Z s + M) / 2
  have hU : Z s < U := by dsimp [U]; linarith
  have hUM : U < M := by dsimp [U]; linarith
  obtain ⟨a₁, ha₁, hau⟩ := exists_Ico_subset_of_mem_nhds (hs (Iio_mem_nhds hU)) ⟨a, hsa⟩
  obtain ⟨a₂, ha₂, ha₂'⟩ := exists_between (lt_min hsa ha₁)
  obtain ⟨a₃, ha₃, ha₃'⟩ := exists_between ha₂
  have ha₂a := ha₂'.trans_le (min_le_left a a₁)
  obtain ⟨V, hV, hv⟩ := interval_lower_bound Z hZ ha₃ (ha₃'.le.trans ha₂a.le)
    ((hae.trans hel).trans (hlr.trans hrt)) hmid
  let δ := min (M - U) (min (Q - M) (min (H - K) (min (L - H) (min (P - A) (V - Z s))))) / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have d₁ : 4 * δ ≤ M - U := by dsimp [δ]; grind
  have d₂ : 4 * δ ≤ Q - M := by dsimp [δ]; grind
  have d₃ : 4 * δ ≤ H - K := by dsimp [δ]; grind
  have d₄ : 4 * δ ≤ L - H := by dsimp [δ]; grind
  have d₅ : 4 * δ ≤ P - A := by dsimp [δ]; grind
  have d₆ : 4 * δ ≤ V - Z s := by dsimp [δ]; grind
  have hpost (u : unitInterval) (hu : u ∈ Ioc s t) (hlo : Function.leftLim Z u ≤ A + 2 * δ) :
      Z u ≤ H - δ := by
    by_cases hul : u < l
    · have hsmall : Z u < K := hnearL ⟨hu.1.le, hul.trans (hl.trans_le (min_le_right _ _))⟩
      linarith
    by_cases hru : r < u
    · have hsmall : Z u < K := hnearR ⟨((le_max_right c c₁).trans_lt hr).trans hru, hu.2⟩
      linarith
    have hpre : P ≤ Function.leftLim Z u :=
      le_leftLim_from_window Z (hl₀l.trans_le (le_of_not_gt hul))
        (fun v hv' => hp v ⟨hv'.1.le, hv'.2.le.trans (le_of_not_gt hru)⟩)
    linarith
  refine ⟨{ a₀ := s, a := a, e := e, b := b, c := c, y := y, d := t
            ha := hsa, hae := hae, heb := hel.trans hlb, hbc := hbc.le
            hcy := (hcr.trans hry').le, hyd := hyt
            leftStart := by simpa using half_pos hε, leftEnd := hb
            rightStart := hc, rightEnd := by simpa using half_pos hε
            δ := δ, M := M, H := H, A := A, C := A, δpos := hδ
            before := by linarith
            above := fun u hu => by linarith [hq u hu]
            after := ?_
            barrier := fun u hu => by linarith [hbar u hu]
            lowLeft := fun u hu => (hx ⟨hsa.le.trans hu.1,
              hu.2.trans_lt (he.trans_le (min_le_right _ _))⟩).le
            lowRight := (hy ⟨(le_max_right _ _).trans_lt hry, hyt.le⟩).le
            postLeft := fun u hu => hpost u ⟨hu.1, hu.2.trans (hel.trans (hlr.trans hrt)).le⟩
            postRight := hpost }⟩
  intro u hu hzu
  have hua₂ : a₂ < u := by
    by_contra! hh
    have hsmall : Z u < U := hau ⟨hu.1.le, hh.trans_lt (ha₂'.trans_le (min_le_right _ _))⟩
    linarith
  have hpre : V ≤ Function.leftLim Z u := le_leftLim_from_window Z (ha₃'.trans hua₂)
    (fun v h' => hv v ⟨h'.1.le, h'.2.le.trans hu.2⟩)
  linarith

private theorem rightContinuousWithinAt_Ici (Z : D 1 ℝ) (t : unitInterval) :
    ContinuousWithinAt Z (Ici t) t := by
  rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton t, tendsto_sup]
  exact ⟨(isCadlag Z).isRightContinuous t,
    by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z t⟩

private theorem first_downcrossing (Z : D 1 ℝ)
    (hj : ∀ u, Function.leftLim Z u ≤ Z u) {t d : unitInterval} {C : ℝ}
    (htd : t < d) (ht : C < Z t) (hd : Z d < C) :
    ∃ y ∈ Ioo t d, Z y = C ∧ ∀ u ∈ Icc t y, C ≤ Z u := by
  let S := {u ∈ Icc t d | Z u ≤ C}
  have hdS : d ∈ S := ⟨⟨htd.le, le_rfl⟩, hd.le⟩
  let y := sInf S
  have hy : t ≤ y := le_sInf fun _ hu => hu.1.1
  have hyd : y ≤ d := sInf_le hdS
  have hright : Tendsto Z (𝓝[Ici y] y) (𝓝 (Z y)) :=
    (rightContinuousWithinAt_Ici Z y).tendsto
  have hyC : Z y ≤ C := by
    by_contra! h
    have hnear : {u | C < Z u} ∈ 𝓝[Ici y] y := hright (Ioi_mem_nhds h)
    obtain ⟨U, hU, hyU, hsub⟩ := mem_nhdsWithin.1 hnear
    have hS : y ∈ closure S := csInf_mem_closure ⟨d, hdS⟩ (OrderBot.bddBelow S)
    obtain ⟨u, huU, huS⟩ := mem_closure_iff.1 hS U hU hyU
    exact (hsub ⟨huU, sInf_le huS⟩).not_ge huS.2
  have hty : t < y := hy.lt_of_ne (fun he => ht.not_ge (by simpa only [← he] using hyC))
  have hopen (u : unitInterval) (hu : u ∈ Ioo t y) : C ≤ Z u := by
    by_contra! h
    exact hu.2.not_ge (sInf_le (show u ∈ S from ⟨⟨hu.1.le, hu.2.le.trans hyd⟩, h.le⟩))
  have hCy := (le_leftLim_from_window Z hty hopen).trans (hj y)
  have hyEq := le_antisymm hyC hCy
  refine ⟨y, ⟨hty, hyd.lt_of_ne (fun he => hd.ne (he ▸ hyEq))⟩, hyEq, ?_⟩
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hu₁
  · exact ht.le
  rcases hu.2.eq_or_lt with rfl | hu₂
  · exact hCy
  · exact hopen u ⟨hu₁, hu₂⟩

private theorem nonempty_returnWindow_jump (Z : D 1 ℝ) (hZ : IsCodingPath Z)
    {s t : unitInterval} (hst : s < t) (hs : 0 < pathJump Z s)
    (hval : Z t = Function.leftLim Z s)
    (hmid : ∀ v ∈ Ioo s t, Function.leftLim Z s < Z v)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (ReturnWindow Z s t ε) := by
  have hs0 := pos_of_pathJump_pos Z hs
  obtain ⟨z, hz, hzval⟩ := exists_lt_leftLim_of_dropsBefore Z hZ.h3 hs0 (hst.trans_le le_top) hs
  have ht1 : t < 1 := by
    by_contra! h
    have he : t = 1 := top_unique h
    rw [he, hZ.one] at hval
    linarith [hZ.pos z hz.1 (hz.2.trans (hst.trans_le le_top))]
  obtain ⟨b, c, hsb, hbc, hct, hb, hc⟩ := endpoint_bands hst hε
  obtain ⟨L, hL, hbar⟩ := interval_lower_bound Z hZ hsb hbc.le hct hmid
  let H := (Function.leftLim Z s + L) / 2
  let K := (Function.leftLim Z s + H) / 2
  have hH : Function.leftLim Z s < H := by dsimp [H]; linarith
  have hHL : H < L := by dsimp [H]; linarith
  have hK : Function.leftLim Z s < K := by dsimp [K]; linarith
  have hKH : K < H := by dsimp [K]; linarith
  have hnear : Metric.ball t (ε / 2) ∩ {u | Z u < K} ∈ 𝓝[Ici t] t := by
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t (half_pos hε)))
      ((rightContinuousWithinAt_Ici Z t).tendsto (Iio_mem_nhds (hval.trans_lt hK)))
  have htnear : Metric.ball t (ε / 2) ∩ {u | Z u < K} ∈ 𝓝[>] t :=
    nhdsWithin_mono _ Ioi_subset_Ici_self hnear
  obtain ⟨d₀, hd₀, hdnear⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht1).1 htnear
  obtain ⟨d, hd, hdrop⟩ := exists_lt_value_after_jump_return Z hZ.h3 hZ.h4 hst hd₀ hs hval
    (fun u hu => hval.trans_le (hmid u hu).le)
  let J := (Z d + Function.leftLim Z s) / 2
  have hJ : Z d < J := by dsimp [J]; linarith
  have hJs : J < Function.leftLim Z s := by dsimp [J]; linarith
  have hleft := (isCadlag Z).tendsto_nhdsLT_leftLim s
  have hleftnear : Metric.ball s (ε / 2) ∩ {u | J < Z u ∧ Z u < K} ∈ 𝓝[<] s :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s (half_pos hε)))
      (hleft (Ioo_mem_nhds hJs hK))
  obtain ⟨a₁, ha₁, hanear⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs0).1 hleftnear
  obtain ⟨a₀, ha₀, ha₀low⟩ := exists_lt_leftLim_of_dropsBefore Z hZ.h3 ha₁
    (hst.trans_le le_top) hs
  obtain ⟨C, hC, hCs⟩ := exists_between ha₀low
  obtain ⟨y, hy, hyC, hright⟩ := first_downcrossing Z hZ.jump_nonneg hd.1
    (hCs.trans_eq hval.symm) (hJ.trans ((hanear ha₀).2.1.trans hC))
  obtain ⟨a₂, ha₂, hleftLow⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs0).1
    (hleft (Ioi_mem_nhds hCs))
  obtain ⟨a, ha, has⟩ := exists_between (max_lt ha₀.2 ha₂)
  obtain ⟨e, hae, hes⟩ := exists_between has
  have ha₀a := (le_max_left a₀ a₂).trans_lt ha
  have ha₂a := (le_max_right a₀ a₂).trans_lt ha
  let M := (Z a₀ + C) / 2
  have ha₀M : Z a₀ < M := by dsimp [M]; linarith
  have hMC : M < C := by dsimp [M]; linarith
  let δ := min (M - Z a₀) (min (C - M) (min (H - K)
    (min (L - H) (min (Function.leftLim Z s - C) (J - Z d))))) / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have d₁ : 4 * δ ≤ M - Z a₀ := by dsimp [δ]; grind
  have d₂ : 4 * δ ≤ C - M := by dsimp [δ]; grind
  have d₃ : 4 * δ ≤ H - K := by dsimp [δ]; grind
  have d₄ : 4 * δ ≤ L - H := by dsimp [δ]; grind
  have d₅ : 4 * δ ≤ Function.leftLim Z s - C := by dsimp [δ]; grind
  have d₆ : 4 * δ ≤ J - Z d := by dsimp [δ]; grind
  have hleftHigh (u : unitInterval) (hu₁ : a₀ ≤ u) (hu₂ : u < s) : Z u < K :=
    (hanear ⟨ha₀.1.trans_le hu₁, hu₂⟩).2.2
  refine ⟨{ a₀ := a₀, a := a, e := e, b := b, c := c, y := y, d := d
            ha := ha₀a, hae := hae, heb := hes.trans hsb, hbc := hbc.le
            hcy := (hct.trans hy.1).le, hyd := hy.2
            leftStart := by rw [dist_comm]; exact (hanear ha₀).1
            leftEnd := hb, rightStart := hc
            rightEnd := by rw [dist_comm]; exact (hdnear hd).1
            δ := δ, M := M, H := H, A := K, C := C, δpos := hδ
            before := by linarith
            above := ?_
            after := ?_
            barrier := fun u hu => by linarith [hbar u hu]
            lowLeft := fun u hu => (hleftHigh u (ha₀a.le.trans hu.1) (hu.2.trans_lt hes)).le
            lowRight := hyC.le
            postLeft := fun u hu _ => by linarith [hleftHigh u hu.1.le (hu.2.trans_lt hes)]
            postRight := ?_ }⟩
  · intro u hu
    rcases lt_trichotomy u s with hus | rfl | hsu
    · have hlow : C < Z u := hleftLow ⟨ha₂a.trans_le hu.1, hus⟩
      linarith
    · simp only [pathJump] at hs
      linarith
    · by_cases hut : u < t
      · linarith [hmid u ⟨hsu, hut⟩]
      · linarith [hright u ⟨le_of_not_gt hut, hu.2⟩]
  · intro u hu _
    have hpre : J ≤ Function.leftLim Z u := le_leftLim_from_window Z hu.1
      (fun v hv => (hanear ⟨ha₀.1.trans hv.1, hv.2.trans (hu.2.trans_lt has)⟩).2.1.le)
    linarith
  · intro u hu hpre
    rcases lt_trichotomy u s with hus | rfl | hsu
    · linarith [hleftHigh u hu.1.le hus]
    · linarith
    · by_cases hut : u ≤ t
      · have : Function.leftLim Z s ≤ Function.leftLim Z u :=
          le_leftLim_from_window Z hsu (fun v hv => (hmid v ⟨hv.1, hv.2.trans_le hut⟩).le)
        linarith
      · have hlow : Z u < K := (hdnear ⟨lt_of_not_ge hut, hu.2.trans_lt hd.2⟩).2
        linarith

/-- Approximate an ordered first-return pair using a parent edge between the endpoint bands. -/
private theorem eventually_edge_of_firstReturn {Z : D 1 ℝ} (hZ : IsCodingPath Z)
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (hqtop : Tendsto q atTop atTop)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ) (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    {σ : ℕ → TimeChange 1}
    (hσ : JumpAligned (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) Z σ)
    {s t : unitInterval} (hfr : IsFirstReturn Z s t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ z ∈ noncrossingTreeChordRelation (θ k), dist (s, t) z < ε := by
  obtain ⟨hst, hval, hmid⟩ := (isFirstReturn_iff Z hZ.jump_nonneg).mp hfr
  suffices Nonempty (ReturnWindow Z s t ε) by
    obtain ⟨w⟩ := this
    exact eventually_edge_of_returnWindow hq hqtop θ B hB hheight hσ hε w
  by_cases hs : 0 < pathJump Z s
  · exact nonempty_returnWindow_jump Z hZ hst hs hval hmid hε
  · have hsEq : Function.leftLim Z s = Z s :=
      le_antisymm (hZ.jump_nonneg s) (sub_nonpos.mp (le_of_not_gt hs))
    have ht := return_continuousAt Z hZ hst hval hmid
    rw [hsEq] at hval hmid
    exact nonempty_returnWindow_continuous Z hZ hst (continuousAt_of_cadlag_leftLim_eq Z s hsEq)
      ht hval hmid hε

/-- Proposition 4.6. -/
theorem proposition4_6 {Z : D 1 ℝ} (hZ : IsCodingPath Z) (ℓ : unitInterval → unitInterval)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (θ : (k : ℕ) → NoncrossingTree (N k))
    (hheight : Tendsto (fun k => ((treeShape (θ k)).treeHeight : ℝ) / N k) atTop (𝓝 0))
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hwalk : Tendsto (fun k => lukPath (treeShape (θ k)) (B k)) atTop (𝓝 Z))
    (hleft : ∀ s : unitInterval, 0 < s → s < 1 →
      ∀ (i : (k : ℕ) → Fin (N k)) (c : ℝ), 0 < c →
        Tendsto (fun k => (numChildren (θ k) (i k) : ℝ) / B k) atTop (𝓝 c) →
        Tendsto (fun k => ((i k : ℕ) : ℝ) / N k) atTop (𝓝 (s : ℝ)) →
        Tendsto (fun k => (numLeft (θ k) (i k) : ℝ) / numChildren (θ k) (i k)) atTop
          (𝓝 (ℓ s : ℝ)))
    (hspecial : ∀ s, 0 < pathJump Z s → ¬ IsLocalMin Z (jumpLabelPoint Z s (ℓ s))) :
    Tendsto (fun k => noncrossingTreeCompacts (θ k)) atTop (𝓝 (triangulatedCompacts Z ℓ)) := by
  let B' (k : ℕ) := max (B k) 1
  have hB' (k : ℕ) : 0 < B' k := zero_lt_one.trans_le (le_max_right _ _)
  have he : ∀ᶠ k in atTop, B k = B' k :=
    (hB.eventually_ge_atTop 1).mono fun _ hk => (max_eq_left hk).symm
  have hBtop : Tendsto B' atTop atTop := hB.congr' he
  let hq (k : ℕ) := size_pos (θ k)
  have hw : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B' k)) atTop (𝓝 Z) := by
    apply hwalk.congr'
    exact he.mono fun k hk => by dsimp only; rw [← hk]; rfl
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hw
  refine tendsto_of_ordered_returns hZ ℓ hq hN θ B' hB' hBtop hheight hw ?_ hspecial ?_
  · intro s hs hs' i c hc hi hdeg
    apply hleft s hs hs' i c hc ?_ hi
    apply hdeg.congr'
    exact he.mono fun k hk => by dsimp only; rw [hk]; rfl
  · intro s t hfr _ ε hε
    exact eventually_edge_of_firstReturn hZ hq hN θ B' hB' hheight hσ hfr hε

end

end TriangulatingStableLaminations.Proofs
