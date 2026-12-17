/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.StepPathLimit
import BGW.Laminations.CadlagApproximationAux
import BGW.Laminations.NoncrossingTreeCodingAuxConvergence
import BGW.Skorokhod.JumpEnumeration
import BGW.MetricMeasure.WeakPerturbation
import BGW.Probability.SkorokhodLift
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Data.List.GetD

/-!
# Uniform embedding along convergent sequences of shape laws
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations.Proofs.MainTheorem

noncomputable section

/- The jump matching and corner coupling adapt BGW.Laminations.UniformlyEmbeddedTree
   to sequences of arbitrary size-supported shape laws. -/
private def IsEnumeratedPositiveJump (Z : D 1 ℝ) (r : ℕ) : Prop :=
  let u := unitJumpTimeCover r Z
  0 < u ∧ u < 1 ∧ 0 < pathJump Z u ∧ ∀ m < r, unitJumpTimeCover m Z ≠ u

/-- The walk jump time of the vertex with depth-first index `i`. -/
private def matchedVertexTime {n : ℕ} (i : Fin n) : unitInterval :=
  ⟨((i.1 : ℝ) + 1) / n, by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    exact ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩⟩

open scoped Classical in
/-- Among walk jumps above half the limit jump height, take the nearest in time, breaking
ties by depth-first index. -/
private noncomputable def nearestJumpCandidate {n : ℕ} (Z w : D 1 ℝ) (r : ℕ) :
    Option (Fin n) :=
  let u := unitJumpTimeCover r Z
  let eligible := (Finset.univ : Finset (Fin n)).filter
    (fun i => pathJump Z u / 2 < pathJump w (matchedVertexTime i))
  let nearest := eligible.filter (fun i =>
    ∀ j ∈ eligible, dist (matchedVertexTime i) u ≤ dist (matchedVertexTime j) u)
  if h : IsEnumeratedPositiveJump Z r ∧ nearest.Nonempty then some (nearest.min' h.2) else none

open scoped Classical in
/-- Match each enumerated jump to its nearest eligible vertex when no earlier jump has the
same candidate. -/
private noncomputable def matchedJumpSelection {q : ℕ → ℕ}
    (p : D 1 ℝ × ((k : ℕ) → D 1 ℝ)) (r k : ℕ) : Option (Fin (q k)) :=
  match nearestJumpCandidate p.1 (p.2 k) r with
  | none => none
  | some i =>
    if ∃ m < r, nearestJumpCandidate p.1 (p.2 k) m = some i then none else some i

private theorem measurable_coverJump (r : ℕ) :
    Measurable (fun Z : D 1 ℝ => pathJump Z (unitJumpTimeCover r Z)) := by
  have h := measurable_id.prodMk (unitJumpTimeCover_spec.1 r)
  exact (measurable_eval₂.comp h).sub (measurable_unitLeftLim.comp h)

private theorem measurableSet_isEnumeratedPositiveJump (r : ℕ) :
    MeasurableSet {Z | IsEnumeratedPositiveJump Z r} := by
  have hu := unitJumpTimeCover_spec.1 r
  have hnew : MeasurableSet {Z : D 1 ℝ |
      ∀ m < r, unitJumpTimeCover m Z ≠ unitJumpTimeCover r Z} := by
    rw [show {Z : D 1 ℝ | ∀ m < r, unitJumpTimeCover m Z ≠ unitJumpTimeCover r Z} =
        ⋂ m : ℕ, {Z | m < r → unitJumpTimeCover m Z ≠ unitJumpTimeCover r Z} by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
    apply MeasurableSet.iInter
    intro m
    by_cases hm : m < r
    · simp only [hm, true_implies]
      change MeasurableSet ({Z | unitJumpTimeCover m Z = unitJumpTimeCover r Z}ᶜ)
      exact (measurableSet_eq_fun (unitJumpTimeCover_spec.1 m) hu).compl
    · simp [hm]
  exact (measurableSet_lt measurable_const hu).inter
    ((measurableSet_lt hu measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_coverJump r)).inter hnew))

private theorem existsUnique_enumeratedJump (Z : D 1 ℝ) (s : unitInterval)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hs : 0 < pathJump Z s) :
    ∃! r, IsEnumeratedPositiveJump Z r ∧ unitJumpTimeCover r Z = s := by
  classical
  have hex := unitJumpTimeCover_spec.2 Z s (sub_pos.mp hs).ne'
  let r := Nat.find hex
  have hr : unitJumpTimeCover r Z = s := Nat.find_spec hex
  refine ⟨r, ⟨?_, hr⟩, ?_⟩
  · unfold IsEnumeratedPositiveJump
    rw [hr]
    exact ⟨hs₀, hs₁, hs, fun m hm h => Nat.find_min hex hm h⟩
  · rintro m ⟨hm, hms⟩
    have hrm := Nat.find_min' hex hms
    refine le_antisymm ?_ hrm
    by_contra! hrm'
    exact hm.2.2.2 r hrm' (hr.trans hms.symm)

private theorem nearestJumpCandidate_eq_some_iff {n : ℕ} (Z w : D 1 ℝ)
    (r : ℕ) (i : Fin n) :
    nearestJumpCandidate Z w r = some i ↔
      let u := unitJumpTimeCover r Z
      let eligible (j : Fin n) := pathJump Z u / 2 < pathJump w (matchedVertexTime j)
      let nearest (j : Fin n) := eligible j ∧
        ∀ m, eligible m → dist (matchedVertexTime j) u ≤ dist (matchedVertexTime m) u
      IsEnumeratedPositiveJump Z r ∧ nearest i ∧ ∀ j < i, ¬ nearest j := by
  classical
  let u := unitJumpTimeCover r Z
  let eligible (j : Fin n) := pathJump Z u / 2 < pathJump w (matchedVertexTime j)
  let nearest (j : Fin n) := eligible j ∧
    ∀ m, eligible m → dist (matchedVertexTime j) u ≤ dist (matchedVertexTime m) u
  let E := (Finset.univ : Finset (Fin n)).filter eligible
  let S := E.filter (fun j =>
    ∀ m ∈ E, dist (matchedVertexTime j) u ≤ dist (matchedVertexTime m) u)
  have hS (j : Fin n) : j ∈ S ↔ nearest j := by simp [S, E, nearest]
  change (if h : IsEnumeratedPositiveJump Z r ∧ S.Nonempty then
    some (S.min' h.2) else none) = some i ↔
      IsEnumeratedPositiveJump Z r ∧ nearest i ∧ ∀ j < i, ¬ nearest j
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨h.1, (hS _).mp (S.min'_mem h.2), fun j hj hj' =>
        hj.not_ge (S.min'_le j ((hS j).mpr hj'))⟩
    · rintro ⟨_, hi, hleast⟩
      apply le_antisymm (S.min'_le i ((hS i).mpr hi))
      exact le_of_not_gt (fun hlt => hleast _ hlt ((hS _).mp (S.min'_mem h.2)))
  · constructor
    · simp
    · rintro ⟨hr, hi, -⟩
      exact (h ⟨hr, ⟨i, (hS i).mpr hi⟩⟩).elim

private theorem measurableSet_nearestJumpCandidate_eq_some {n : ℕ} (r : ℕ) (i : Fin n) :
    MeasurableSet {p : D 1 ℝ × D 1 ℝ | nearestJumpCandidate p.1 p.2 r = some i} := by
  let u (p : D 1 ℝ × D 1 ℝ) := unitJumpTimeCover r p.1
  let eligible (j : Fin n) (p : D 1 ℝ × D 1 ℝ) :=
    pathJump p.1 (u p) / 2 < pathJump p.2 (matchedVertexTime j)
  let nearest (j : Fin n) (p : D 1 ℝ × D 1 ℝ) := eligible j p ∧
    ∀ m, eligible m p → dist (matchedVertexTime j) (u p) ≤ dist (matchedVertexTime m) (u p)
  have hu : Measurable u := (unitJumpTimeCover_spec.1 r).comp measurable_fst
  have he (j : Fin n) : MeasurableSet {p | eligible j p} :=
    measurableSet_lt ((measurable_coverJump r).comp measurable_fst |>.div_const 2)
      (((measurable_eval (matchedVertexTime j)).sub (measurable_leftLim_eval _)).comp
        measurable_snd)
  have hd (j : Fin n) : Measurable (fun p => dist (matchedVertexTime j) (u p)) :=
    measurable_const.dist hu
  have hn (j : Fin n) : MeasurableSet {p | nearest j p} := by
    rw [show {p | nearest j p} = {p | eligible j p} ∩
        ⋂ m, ({p | eligible m p}ᶜ ∪
          {p | dist (matchedVertexTime j) (u p) ≤ dist (matchedVertexTime m) (u p)}) by
      ext p
      simp only [nearest, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
        Set.mem_compl_iff]
      refine and_congr_right fun _ => forall_congr' fun m => ?_
      by_cases hm : eligible m p <;> simp [hm]]
    exact (he j).inter (MeasurableSet.iInter fun m =>
      (he m).compl.union (measurableSet_le (hd j) (hd m)))
  rw [show {p : D 1 ℝ × D 1 ℝ | nearestJumpCandidate p.1 p.2 r = some i} =
      {p | IsEnumeratedPositiveJump p.1 r} ∩ ({p | nearest i p} ∩
        ⋂ j, {p | j < i → ¬ nearest j p}) by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact nearestJumpCandidate_eq_some_iff p.1 p.2 r i]
  refine (measurable_fst (measurableSet_isEnumeratedPositiveJump r)).inter
    ((hn i).inter (MeasurableSet.iInter fun j => ?_))
  by_cases hj : j < i
  · simp only [hj, true_implies]
    change MeasurableSet ({p | nearest j p}ᶜ)
    exact (hn j).compl
  · simp [hj]

private theorem matchedJumpSelection_eq_some_iff {q : ℕ → ℕ}
    (p : D 1 ℝ × (ℕ → D 1 ℝ)) (r k : ℕ) (j : Fin (q k)) :
    matchedJumpSelection (q := q) p r k = some j ↔
      nearestJumpCandidate p.1 (p.2 k) r = some j ∧
        ∀ m < r, nearestJumpCandidate p.1 (p.2 k) m ≠ some j := by
  cases h : nearestJumpCandidate p.1 (p.2 k) r with
  | none => simp [matchedJumpSelection, h]
  | some i =>
    by_cases hij : i = j
    · subst i
      simp [matchedJumpSelection, h, not_exists, not_and]
    · simp [matchedJumpSelection, h, hij]

private theorem measurable_matchedJumpSelection (q : ℕ → ℕ) (r k : ℕ) :
    @Measurable _ _ _ (⊤ : MeasurableSpace (Option (Fin (q k))))
      (fun p => matchedJumpSelection (q := q) p r k) := by
  let f := fun p => matchedJumpSelection (q := q) p r k
  let proj : D 1 ℝ × (ℕ → D 1 ℝ) → D 1 ℝ × D 1 ℝ := fun p => (p.1, p.2 k)
  have hproj : Measurable proj :=
    measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
  have h (m : ℕ) (j : Fin (q k)) : MeasurableSet
      {p : D 1 ℝ × (ℕ → D 1 ℝ) | nearestJumpCandidate p.1 (p.2 k) m = some j} := by
    change MeasurableSet (proj ⁻¹' {p | nearestJumpCandidate p.1 p.2 m = some j})
    exact hproj (measurableSet_nearestJumpCandidate_eq_some m j)
  have hs (j : Fin (q k)) : MeasurableSet {p | f p = some j} := by
    rw [show {p | f p = some j} = {p | nearestJumpCandidate p.1 (p.2 k) r = some j} ∩
        ⋂ m : ℕ, {p | m < r → nearestJumpCandidate p.1 (p.2 k) m ≠ some j} by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, f]
      exact matchedJumpSelection_eq_some_iff p r k j]
    refine (h r j).inter (MeasurableSet.iInter fun m => ?_)
    by_cases hm : m < r
    · simp only [hm, true_implies]
      change MeasurableSet
        ({p : D 1 ℝ × (ℕ → D 1 ℝ) | nearestJumpCandidate p.1 (p.2 k) m = some j}ᶜ)
      exact (h m j).compl
    · simp [hm]
  refine @measurable_to_countable' (Option (Fin (q k))) (D 1 ℝ × (ℕ → D 1 ℝ))
    ⊤ inferInstance inferInstance f ?_
  intro j
  cases j with
  | some j => exact hs j
  | none =>
    rw [show f ⁻¹' ({none} : Set (Option (Fin (q k)))) =
        (⋃ i : Fin (q k), {p | f p = some i})ᶜ by
      ext p
      cases h : f p <;> simp [h]]
    exact (MeasurableSet.iUnion hs).compl

private theorem matchedJumpSelection_inj {q : ℕ → ℕ}
    (p : D 1 ℝ × (ℕ → D 1 ℝ)) (k r r' : ℕ) (j : Fin (q k))
    (hr : matchedJumpSelection (q := q) p r k = some j)
    (hr' : matchedJumpSelection (q := q) p r' k = some j) : r = r' := by
  obtain ⟨hr, hn⟩ := (matchedJumpSelection_eq_some_iff p r k j).mp hr
  obtain ⟨hr', hn'⟩ := (matchedJumpSelection_eq_some_iff p r' k j).mp hr'
  exact le_antisymm (le_of_not_gt fun h => hn r' h hr')
    (le_of_not_gt fun h => hn' r h hr)

private theorem matchedVertexTime_pos {n : ℕ} (i : Fin n) : 0 < matchedVertexTime i := by
  change 0 < ((i.1 : ℝ) + 1) / n
  have : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  positivity

private theorem matchedVertexTime_injective {n : ℕ} :
    Function.Injective (matchedVertexTime (n := n)) := by
  intro i j hij
  have h := congrArg Subtype.val hij
  change ((i.1 : ℝ) + 1) / n = ((j.1 : ℝ) + 1) / n at h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  field_simp [hn] at h
  apply Fin.ext
  exact_mod_cast (show (i.1 : ℝ) = j.1 by linarith)

private theorem exists_matchedVertexTime_of_jump {x : List ℤ} {n : ℕ} (hx : x.length = n)
    (hn : 0 < n) {B : ℝ} {u : unitInterval} (hu : 0 < pathJump (stepPath x B) u) :
    ∃ i : Fin n, matchedVertexTime i = u := by
  let a := (n : ℝ) * (u : ℝ)
  have hpos : 0 < u := pos_of_pathJump_pos (stepPath x B) hu
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hn) hpos
  have hleft := leftLim_stepPath_at_positive_time x B (by rwa [hx]) hpos
  rw [hx] at hleft
  have hgap : (⌈a⌉ - 1).toNat ≠ ⌊a⌋₊ := by
    intro heq
    have hp : stepPath x B u = ((x.take ⌊a⌋₊).sum : ℝ) / B := by
      change ((x.take ⌊(x.length : ℝ) * (u : ℝ)⌋₊).sum : ℝ) / B = _
      rw [hx]
    rw [pathJump, hleft, hp] at hu
    change 0 < ((x.take ⌊a⌋₊).sum : ℝ) / B -
      ((x.take (⌈a⌉ - 1).toNat).sum : ℝ) / B at hu
    rw [heq, sub_self] at hu
    exact (lt_irrefl _) hu
  have hceil : ⌈a⌉ = ⌊a⌋ := by
    by_contra hne
    have hle := Int.floor_le_ceil a
    have hlt : (⌈a⌉ : ℝ) < (⌊a⌋ : ℝ) + 2 := by
      linarith [Int.ceil_lt_add_one a, Int.lt_floor_add_one a]
    have hlt' : ⌈a⌉ < ⌊a⌋ + 2 := by exact_mod_cast hlt
    have heq : ⌈a⌉ - 1 = ⌊a⌋ := by omega
    exact hgap (heq ▸ Int.floor_toNat a)
  have hval : a = (⌊a⌋₊ : ℝ) := by
    have hlo := Int.floor_le a
    have hhi := Int.le_ceil a
    rw [hceil, ← Int.natCast_floor_eq_floor ha.le] at hhi
    rw [← Int.natCast_floor_eq_floor ha.le] at hlo
    exact le_antisymm hhi hlo
  have hi : 0 < ⌊a⌋₊ := by rw [hval] at ha; exact_mod_cast ha
  have hj : ⌊a⌋₊ ≤ n := by
    exact Nat.floor_le_of_le (by
      simpa [a] using mul_le_mul_of_nonneg_left u.2.2 (Nat.cast_nonneg n))
  refine ⟨⟨⌊a⌋₊ - 1, by omega⟩, Subtype.ext ?_⟩
  change ((↑(⌊a⌋₊ - 1) : ℝ) + 1) / n = (u : ℝ)
  have hsucc : (⌊a⌋₊ - 1).succ = ⌊a⌋₊ := by omega
  rw [← Nat.cast_succ, hsucc, ← hval]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

private theorem stepPath_jump_at_matchedVertexTime (t : PlaneTree) {n : ℕ}
    (ht : t.size = n) (B : ℝ) (i : Fin n) :
    pathJump (stepPath t.increments B) (matchedVertexTime i) =
      ((t.degrees.getD i.1 0 : ℝ) - 1) / B := by
  have hlen : t.increments.length = n := t.length_increments.trans ht
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hgrid : (t.increments.length : ℝ) * (matchedVertexTime i : ℝ) = (i.1 + 1 : ℕ) := by
    rw [hlen]
    change (n : ℝ) * (((i.1 : ℝ) + 1) / n) = (i.1 + 1 : ℕ)
    rw [mul_div_cancel₀ _ hn.ne', Nat.cast_add, Nat.cast_one]
  have hleft := leftLim_stepPath_at_positive_time t.increments B
    (by rw [hlen]; exact Nat.zero_lt_of_lt i.isLt) (matchedVertexTime_pos i)
  rw [pathJump, hleft]
  change ((t.increments.take ⌊(t.increments.length : ℝ) *
      (matchedVertexTime i : ℝ)⌋₊).sum : ℝ) / B -
      ((t.increments.take (⌈(t.increments.length : ℝ) *
        (matchedVertexTime i : ℝ)⌉ - 1).toNat).sum : ℝ) / B = _
  rw [hgrid, Nat.floor_natCast, Int.ceil_natCast]
  have hj : (((i.1 + 1 : ℕ) : ℤ) - 1).toNat = i.1 := by omega
  rw [hj, List.sum_take_succ t.increments i.1 (by simpa only [hlen] using i.isLt)]
  have hd : i.1 < t.degrees.length := by
    simpa only [PlaneTree.length_degrees, ht] using i.isLt
  have hi : t.increments[i.1]'(by simpa only [hlen] using i.isLt) =
      (t.degrees.getD i.1 0 : ℤ) - 1 := by
    simp only [PlaneTree.increments, List.getElem_map, List.getD_eq_getElem _ _ hd]
  rw [hi]
  push_cast
  ring

private theorem eventually_nearestJumpCandidate_of_alignment
    {q : ℕ → ℕ} (Z : D 1 ℝ) (t : ℕ → PlaneTree) (B : ℕ → ℝ)
    (ht : ∀ k, (t k).size = q k) (σ : ℕ → TimeChange 1)
    (hσ : JumpAligned (fun k => stepPath (t k).increments (B k)) Z σ)
    (r : ℕ) (hr : IsEnumeratedPositiveJump Z r) :
    let u := unitJumpTimeCover r Z
    ∃ i : (k : ℕ) → Fin (q k),
      (∀ᶠ k in atTop, matchedVertexTime (i k) = σ k u) ∧
      ∀ᶠ k in atTop,
        nearestJumpCandidate Z (stepPath (t k).increments (B k)) r = some (i k) := by
  classical
  let u := unitJumpTimeCover r Z
  let w := fun k => stepPath (t k).increments (B k)
  have hu : 0 < pathJump Z u := hr.2.2.1
  have hm := (finite_jump_matching hσ {u} (by simpa using hu.ne')).2.1 u (by simp)
  let Eligible (k : ℕ) (j : Fin (q k)) :=
    pathJump Z u / 2 < pathJump (w k) (matchedVertexTime j)
  have hE : ∀ᶠ k in atTop, ∃ j, matchedVertexTime j = σ k u ∧ Eligible k j := by
    filter_upwards [hm.2.2.2.eventually (Ioi_mem_nhds (half_lt_self hu))] with k hk
    obtain ⟨j, hj⟩ := exists_matchedVertexTime_of_jump
      ((t k).length_increments.trans (ht k)) (by rw [← ht k]; exact (t k).size_pos)
      ((half_pos hu).trans hk)
    refine ⟨j, hj, ?_⟩
    change pathJump Z u / 2 < pathJump (w k) (matchedVertexTime j)
    rwa [hj]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hE
  let i (k : ℕ) : Fin (q k) :=
    if hk : N ≤ k then (hN k hk).choose else ⟨0, by rw [← ht k]; exact (t k).size_pos⟩
  have hispec : ∀ᶠ k in atTop, matchedVertexTime (i k) = σ k u ∧ Eligible k (i k) := by
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa only [i, dite_eq_left hk] using (hN k hk).choose_spec
  have hitime : Tendsto (fun k => matchedVertexTime (i k)) atTop (𝓝 u) :=
    hm.1.congr' (hispec.mono fun _ h => h.1.symm)
  have hnone : ¬ ∃ᶠ k in atTop, ∃ j, Eligible k j ∧
      dist (matchedVertexTime j) u ≤ dist (matchedVertexTime (i k)) u ∧ j ≠ i k := by
    intro hfail
    obtain ⟨φ, hφ, hφfail⟩ := extraction_of_frequently_atTop hfail
    choose j hj hnear hne using hφfail
    have hφσ : JumpAligned (fun k => w (φ k)) Z (fun k => σ (φ k)) :=
      ⟨hσ.1.comp hφ.tendsto_atTop, hσ.2.comp hφ.tendsto_atTop⟩
    have hjtime : Tendsto (fun k => matchedVertexTime (j k)) atTop (𝓝 u) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hitime.comp hφ.tendsto_atTop) ε hε] with k hk
      exact (hnear k).trans_lt hk
    have hjlarge : ∀ᶠ k in atTop,
        pathJump Z u / 2 ≤ |pathJump (w (φ k)) (matchedVertexTime (j k))| :=
      Eventually.of_forall fun k => (hj k).le.trans (le_abs_self _)
    have hjmatch := (macroscopic_jump_eventually_matched hφσ _ u _
      (half_pos hu) hjtime hjlarge).2
    have hnevent : ∀ᶠ k : ℕ in atTop, False := by
      filter_upwards [hjmatch, hφ.tendsto_atTop.eventually hispec] with k hk hki
      exact hne k (matchedVertexTime_injective (hk.trans hki.1.symm))
    obtain ⟨_, hf⟩ := hnevent.exists
    exact hf
  refine ⟨i, hispec.mono (fun _ h => h.1), ?_⟩
  filter_upwards [hispec, not_frequently.mp hnone] with k hk hnear
  have hunique (j : Fin (q k)) (hj : Eligible k j)
      (hd : dist (matchedVertexTime j) u ≤ dist (matchedVertexTime (i k)) u) : j = i k := by
    by_contra h
    exact hnear ⟨j, hj, hd, h⟩
  refine (nearestJumpCandidate_eq_some_iff Z (w k) r (i k)).mpr ⟨hr, ⟨hk.2, ?_⟩, ?_⟩
  · intro j hj
    by_contra! h
    exact (ne_of_lt h) (congrArg (fun j => dist (matchedVertexTime j) u)
      (hunique j hj h.le))
  · rintro j hj ⟨he, hclosest⟩
    exact hj.ne (hunique j he (hclosest (i k) hk.2))

/-- One measurable enumeration and selector serve all limit paths and walk sequences.
For convergent Łukasiewicz walks, each interior positive jump has a macroscopic index sequence,
and every such sequence at that jump is eventually selected. The positivity of the norming
sequence `B` is not used by the proof; it is kept as the positive-scaling domain of the
walk normalization. -/
private theorem eventuallyMatchedJumpSelection (q : ℕ → ℕ) :
    (∀ r, Measurable (unitJumpTimeCover r) ∧
      MeasurableSet {Z | IsEnumeratedPositiveJump Z r}) ∧
    (∀ Z s, 0 < s → s < 1 → 0 < pathJump Z s →
      ∃! r, IsEnumeratedPositiveJump Z r ∧ unitJumpTimeCover r Z = s) ∧
    (∀ r k, @Measurable _ _ _ (⊤ : MeasurableSpace (Option (Fin (q k))))
      (fun p => matchedJumpSelection (q := q) p r k)) ∧
    (∀ p k r r' j, matchedJumpSelection (q := q) p r k = some j →
      matchedJumpSelection (q := q) p r' k = some j → r = r') ∧
    ∀ (Z : D 1 ℝ) (t : ℕ → PlaneTree) (B : ℕ → ℝ), (∀ k, (t k).size = q k) →
      Tendsto q atTop atTop → (_hB : ∀ k, 0 < B k) → Tendsto B atTop atTop →
      let w := fun k => stepPath (t k).increments (B k)
      Tendsto w atTop (𝓝 Z) → ∀ r, IsEnumeratedPositiveJump Z r →
        let u := unitJumpTimeCover r Z
        let degreeRatio := fun (i : (k : ℕ) → Fin (q k)) k =>
          ((t k).degrees.getD (i k).1 0 : ℝ) / B k
        (∃ i : (k : ℕ) → Fin (q k),
          Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) ∧
          Tendsto (degreeRatio i) atTop (𝓝 (pathJump Z u))) ∧
        ∀ (i : (k : ℕ) → Fin (q k)) (c : ℝ), 0 < c →
          Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) →
          Tendsto (degreeRatio i) atTop (𝓝 c) →
          ∀ᶠ k in atTop, matchedJumpSelection (Z, w) r k = some (i k) := by
  refine ⟨fun r => ⟨unitJumpTimeCover_spec.1 r, measurableSet_isEnumeratedPositiveJump r⟩,
    existsUnique_enumeratedJump, measurable_matchedJumpSelection q,
    matchedJumpSelection_inj, ?_⟩
  intro Z t B ht hqtop hB hBtop
  dsimp only
  intro hwalk r hr
  let u := unitJumpTimeCover r Z
  let w := fun k => stepPath (t k).increments (B k)
  have hu : 0 < pathJump Z u := hr.2.2.1
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  obtain ⟨i, hi, hnearest⟩ := eventually_nearestJumpCandidate_of_alignment Z t B ht σ hσ r hr
  have htend := (finite_jump_matching hσ {u} (by simpa using hu.ne')).2.1 u (by simp)
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqtop
  have hmesh : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  have hinv : Tendsto (fun k => (1 : ℝ) / B k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  have htime : Tendsto (fun k => matchedVertexTime (i k)) atTop (𝓝 u) :=
    htend.1.congr' (hi.mono fun _ h => h.symm)
  have hbefore : Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) := by
    have h := (tendsto_subtype_rng.mp htime).sub hmesh
    simp only [sub_zero] at h
    apply h.congr
    intro k
    change (((i k).1 : ℝ) + 1) / q k - 1 / q k = _
    rw [add_div, add_sub_cancel_right]
  have hjump (j : (k : ℕ) → Fin (q k)) (k : ℕ) :
      pathJump (w k) (matchedVertexTime (j k)) =
        ((t k).degrees.getD (j k).1 0 : ℝ) / B k - 1 / B k := by
    rw [stepPath_jump_at_matchedVertexTime (t k) (ht k), sub_div]
  have hratio : Tendsto (fun k => ((t k).degrees.getD (i k).1 0 : ℝ) / B k)
      atTop (𝓝 (pathJump Z u)) := by
    have h := htend.2.2.2.add hinv
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [hi] with k hk
    rw [← hk, hjump, sub_add_cancel]
  have hnoEarlier (m : Fin r) :
      ∀ᶠ k in atTop, nearestJumpCandidate Z (w k) m.1 ≠ some (i k) := by
    by_cases hm : IsEnumeratedPositiveJump Z m.1
    · obtain ⟨j, hj, hjnearest⟩ :=
        eventually_nearestJumpCandidate_of_alignment Z t B ht σ hσ m.1 hm
      filter_upwards [hi, hj, hjnearest] with k hik hjk hnk heq
      rw [hnk] at heq
      have hij := Option.some.inj heq
      rw [hij] at hjk
      exact hr.2.2.2 m.1 m.2 ((σ k).injective (hjk.symm.trans hik))
    · exact Eventually.of_forall fun k hk =>
        hm ((nearestJumpCandidate_eq_some_iff Z (w k) m.1 (i k)).mp hk).1
  have hsel : ∀ᶠ k in atTop, matchedJumpSelection (Z, w) r k = some (i k) := by
    filter_upwards [hnearest, Filter.eventually_all.mpr hnoEarlier] with k hk hno
    exact (matchedJumpSelection_eq_some_iff (Z, w) r k (i k)).mpr
      ⟨hk, fun m hm => hno ⟨m, hm⟩⟩
  refine ⟨⟨i, hbefore, hratio⟩, ?_⟩
  intro j c hc hjtime hjratio
  have hjtime' : Tendsto (fun k => matchedVertexTime (j k)) atTop (𝓝 u) := by
    apply tendsto_subtype_rng.mpr
    have h := hjtime.add hmesh
    simp only [add_zero] at h
    apply h.congr
    intro k
    change ((j k).1 : ℝ) / q k + 1 / q k = (((j k).1 : ℝ) + 1) / q k
    rw [add_div]
  have hjumps : Tendsto (fun k => pathJump (w k) (matchedVertexTime (j k))) atTop (𝓝 c) := by
    simpa only [hjump, sub_zero] using hjratio.sub hinv
  have hjlarge : ∀ᶠ k in atTop, c / 2 ≤ |pathJump (w k) (matchedVertexTime (j k))| := by
    filter_upwards [hjumps.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hk
    exact hk.le.trans (le_abs_self _)
  have hjmatch := (macroscopic_jump_eventually_matched hσ _ u _ (half_pos hc)
    hjtime' hjlarge).2
  filter_upwards [hsel, hi, hjmatch] with k hk hik hjk
  rw [hk, matchedVertexTime_injective (hik.trans hjk.symm)]
private theorem map_sumElim_unitInterval_uniform {n : ℕ} :
    ((Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
      (Measure.pi fun _ : Fin n => (volume : Measure unitInterval))).map
        (fun p (i : ℕ ⊕ Fin n) => Sum.elim p.1 p.2 i) =
      Measure.infinitePi (fun _ : ℕ ⊕ Fin n => (volume : Measure unitInterval)) := by
  classical
  rw [← Measure.infinitePi_eq_pi]
  let combine : ((ℕ → unitInterval) × (Fin n → unitInterval)) →
      (ℕ ⊕ Fin n → unitInterval) := fun p i => Sum.elim p.1 p.2 i
  have hcombine : Measurable combine := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | inl r => exact (measurable_pi_apply r).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  apply Measure.eq_infinitePi
  intro s t ht
  change Measure.map combine _ _ = _
  rw [Measure.map_apply hcombine (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have hpre : combine ⁻¹' (Set.pi s t) =
      (Set.pi s.toLeft (fun r => t (Sum.inl r))) ×ˢ
        (Set.pi s.toRight (fun j => t (Sum.inr j))) := by
    ext p
    constructor
    · intro hp
      constructor
      · intro r hr
        exact hp (Sum.inl r) (Finset.mem_toLeft.mp hr)
      · intro j hj
        exact hp (Sum.inr j) (Finset.mem_toRight.mp hj)
    · rintro ⟨hL, hR⟩ i hi
      change Sum.elim p.1 p.2 i ∈ t i
      cases i with
      | inl r => exact hL r (Finset.mem_toLeft.mpr hi)
      | inr j => exact hR j (Finset.mem_toRight.mpr hi)
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun r _ => ht (Sum.inl r)),
    Measure.infinitePi_pi _ (fun j _ => ht (Sum.inr j)),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]

open scoped Classical in
private theorem map_mixed_unitInterval_uniform {n : ℕ} (M : ℕ → Option (Fin n)) :
    ((Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
      (Measure.pi fun _ : Fin n => (volume : Measure unitInterval))).map
        (fun p j => if h : ∃ r, M r = some j then p.1 (Classical.choose h) else p.2 j) =
      Measure.pi (fun _ : Fin n => (volume : Measure unitInterval)) := by
  classical
  let ι : Fin n → ℕ ⊕ Fin n := fun j =>
    if h : ∃ r, M r = some j then Sum.inl (Classical.choose h) else Sum.inr j
  have hι : Function.Injective ι := by
    intro j j' heq
    dsimp only [ι] at heq
    split at heq <;> split at heq
    · next hj hj' =>
      have hs := Classical.choose_spec hj
      have hs' := Classical.choose_spec hj'
      rw [Sum.inl.inj heq] at hs
      exact Option.some.inj (hs.symm.trans hs')
    · contradiction
    · contradiction
    · exact Sum.inr.inj heq
  let combine : ((ℕ → unitInterval) × (Fin n → unitInterval)) →
      (ℕ ⊕ Fin n → unitInterval) := fun p i => Sum.elim p.1 p.2 i
  let project : (ℕ ⊕ Fin n → unitInterval) → (Fin n → unitInterval) :=
    fun ω j => ω (ι j)
  have hcombine : Measurable combine := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | inl r => exact (measurable_pi_apply r).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hproject : Measurable project := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hmap := congrArg (Measure.map project) (map_sumElim_unitInterval_uniform (n := n))
  rw [Measure.map_map hproject hcombine, Measure.map_infinitePi_infinitePi_of_inj hι,
    Measure.infinitePi_eq_pi (μ := fun _ : Fin n =>
      (volume : Measure unitInterval))] at hmap
  have hfun : (fun p j => if h : ∃ r, M r = some j then p.1 h.choose else p.2 j) =
      project ∘ combine := by
    funext p j
    change (if h : ∃ r, M r = some j then p.1 h.choose else p.2 j) =
      Sum.elim p.1 p.2 (if h : ∃ r, M r = some j then Sum.inl h.choose else Sum.inr j)
    split <;> rfl
  rw [hfun]
  exact hmap
private noncomputable def matchedJumpUniformLaw (q : ℕ → ℕ) :
    Measure ((ℕ → unitInterval) × ((k : ℕ) → Fin (q k) → unitInterval)) :=
  (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
    (Measure.infinitePi fun k : ℕ =>
      Measure.pi fun _ : Fin (q k) => (volume : Measure unitInterval))

open scoped Classical in
/-- Reuse the uniform of the unique matched jump at a matched vertex and use a fresh coordinate
at every unmatched vertex. -/
private noncomputable def matchedCornerTimes {q : ℕ → ℕ}
    (matching : ℕ → (k : ℕ) → Option (Fin (q k))) (jumpUniform : ℕ → unitInterval)
    (fresh : (k : ℕ) → Fin (q k) → unitInterval) (k : ℕ) (j : Fin (q k)) : unitInterval :=
  if h : ∃ r, matching r k = some j then jumpUniform h.choose else fresh k j

private theorem measurable_matchedCornerTimes {Ω : Type*} [MeasurableSpace Ω]
    {q : ℕ → ℕ} (k : ℕ) (M : Ω → ℕ → (m : ℕ) → Option (Fin (q m)))
    (hM : ∀ r j, MeasurableSet {p | M p r k = some j})
    (hinj : ∀ p r r' j, M p r k = some j → M p r' k = some j → r = r') :
    Measurable (fun p : Ω ×
        ((ℕ → unitInterval) × ((m : ℕ) → Fin (q m) → unitInterval)) =>
      matchedCornerTimes (M p.1) p.2.1 p.2.2 k) := by
  classical
  let U := (ℕ → unitInterval) × ((m : ℕ) → Fin (q m) → unitInterval)
  apply measurable_pi_iff.mpr
  intro j
  let E (r : ℕ) : Set (Ω × U) := {p | M p.1 r k = some j}
  have hE (r : ℕ) : MeasurableSet (E r) := measurable_fst (hM r j)
  let C : ℕ → Ω × U → unitInterval
    | 0 => fun p => p.2.2 k j
    | r + 1 => fun p => p.2.1 r
  let A : ℕ → Set (Ω × U)
    | 0 => (⋃ r, E r)ᶜ
    | r + 1 => E r
  let _ (r : ℕ) : DecidablePred (fun p => p ∈ A r) := Classical.decPred _
  have hC (r : ℕ) : Measurable (C r) := by
    cases r with
    | zero =>
      have hV : Measurable (fun p : Ω × U => p.2.2) :=
        measurable_snd.comp measurable_snd
      have hkV : Measurable (fun p : Ω × U => p.2.2 k) :=
        (measurable_pi_apply k).comp hV
      exact (measurable_pi_apply j).comp hkV
    | succ r =>
      exact (measurable_pi_apply r).comp (measurable_fst.comp measurable_snd)
  have hA (r : ℕ) : MeasurableSet (A r) := by
    cases r with
    | zero => exact (MeasurableSet.iUnion hE).compl
    | succ r => exact hE r
  have hcover (p : Ω × U) : ∃ r, p ∈ A r := by
    by_cases h : ∃ r, M p.1 r k = some j
    · obtain ⟨r, hr⟩ := h
      exact ⟨r + 1, hr⟩
    · refine ⟨0, fun hp => h ?_⟩
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hp
      exact ⟨r, hr⟩
  have hEq : (fun p : Ω × U => matchedCornerTimes (M p.1) p.2.1 p.2.2 k j) =
      fun p => C (Nat.find (hcover p)) p := by
    funext p
    cases hr : Nat.find (hcover p) with
    | zero =>
      have hp : p ∈ A 0 := by simpa only [hr] using Nat.find_spec (hcover p)
      have hn : ¬ ∃ r, M p.1 r k = some j := fun ⟨r, h⟩ =>
        hp (Set.mem_iUnion.mpr ⟨r, h⟩)
      simp [C, matchedCornerTimes, hn]
    | succ r =>
      have hp : p ∈ A (r + 1) := by simpa only [hr] using Nat.find_spec (hcover p)
      have hrmatch : M p.1 r k = some j := hp
      have h : ∃ r, M p.1 r k = some j := ⟨r, hrmatch⟩
      have heq : h.choose = r :=
        hinj p.1 _ _ _ h.choose_spec hrmatch
      simp [C, matchedCornerTimes, h, heq]
  rw [hEq]
  exact Measurable.find (p := fun r p => p ∈ A r) hC hA hcover

private theorem measurable_quantileCorner (k : ℕ) : Measurable (quantileCorner k) := by
  have h : Measurable (fun u : unitInterval => (u : ℝ) * (k + 1)) :=
    (continuous_subtype_val.mul continuous_const).measurable
  exact measurable_const.min h.nat_floor

private theorem map_matchedCornerTimes_quantileCorners {q : ℕ → ℕ}
    {X : Type*} [MeasurableSpace X] (obs : PlaneTree → X)
    (P : Measure (D 1 ℝ × (ℕ → PlaneTree)))
    (B : ℕ → ℝ) (k : ℕ) :
    Measurable (fun p : (D 1 ℝ × (ℕ → PlaneTree)) ×
        ((ℕ → unitInterval) × ((k : ℕ) → Fin (q k) → unitInterval)) =>
      let w := fun m => stepPath (p.1.2 m).increments (B m)
      (obs (p.1.2 k), quantileCorners (p.1.2 k)
        (matchedCornerTimes (matchedJumpSelection (p.1.1, w)) p.2.1 p.2.2 k))) ∧
    (P.prod (matchedJumpUniformLaw q)).map (fun p =>
      let w := fun m => stepPath (p.1.2 m).increments (B m)
      (obs (p.1.2 k), quantileCorners (p.1.2 k)
        (matchedCornerTimes (matchedJumpSelection (p.1.1, w)) p.2.1 p.2.2 k))) =
      (P.map (fun p => p.2 k)).bind (fun t =>
        (uniformLeftCornerLaw t (q k)).map (fun corners =>
          (obs t, corners))) := by
  classical
  let Ω := D 1 ℝ × (ℕ → PlaneTree)
  let U := (ℕ → unitInterval) × ((m : ℕ) → Fin (q m) → unitInterval)
  let ν := matchedJumpUniformLaw q
  let trees : Ω → PlaneTree := fun p => p.2 k
  let walk (m : ℕ) (t : PlaneTree) := stepPath t.increments (B m)
  let paths : Ω → D 1 ℝ × (ℕ → D 1 ℝ) :=
    fun p => (p.1, fun m => walk m (p.2 m))
  let M (p : Ω) := matchedJumpSelection (q := q) (paths p)
  let times (p : Ω) (u : U) := matchedCornerTimes (M p) u.1 u.2 k
  let G (t : PlaneTree) (c : Fin (q k) → ℕ) := (obs t, c)
  let Q (t : PlaneTree) (u : Fin (q k) → unitInterval) := quantileCorners t u
  let kernel (t : PlaneTree) := (uniformLeftCornerLaw t (q k)).map (G t)
  let F : Ω × U → X × (Fin (q k) → ℕ) :=
    fun p => G (trees p.1) (Q (trees p.1) (times p.1 p.2))
  let _ : IsProbabilityMeasure ν := by dsimp [ν, matchedJumpUniformLaw]; infer_instance
  have htrees : Measurable trees := (measurable_pi_apply k).comp measurable_snd
  have hwalk (m : ℕ) : Measurable (walk m) := measurable_from_top
  have hpaths : Measurable paths :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun m =>
      (hwalk m).comp ((measurable_pi_apply m).comp measurable_snd))
  have htimes : Measurable (fun p : Ω × U => times p.1 p.2) :=
    measurable_matchedCornerTimes k M
      (fun r j => hpaths (measurable_matchedJumpSelection q r k
        (show @MeasurableSet _ ⊤ {some j} from trivial)))
      (fun p => matchedJumpSelection_inj (paths p) k)
  have hQ : Measurable (fun z : PlaneTree × (Fin (q k) → unitInterval) => Q z.1 z.2) := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j.1 = 0
    · simpa only [Q, quantileCorners, hj, ite_true] using
        (measurable_const : Measurable
          (fun _ : PlaneTree × (Fin (q k) → unitInterval) => (0 : ℕ)))
    · simp only [Q, quantileCorners, hj, ite_false]
      have hJ : Measurable (fun z : ℕ × unitInterval => quantileCorner z.1 z.2) :=
        measurable_from_prod_countable_right measurable_quantileCorner
      have hd : Measurable (fun t : PlaneTree => t.degrees.getD j.1 0) := measurable_from_top
      exact hJ.comp ((hd.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  have hF : Measurable F :=
    ((show Measurable obs from measurable_from_top).comp (htrees.comp measurable_fst)).prodMk
      (hQ.comp ((htrees.comp measurable_fst).prodMk htimes))
  let project : U → (ℕ → unitInterval) × (Fin (q k) → unitInterval) :=
    Prod.map id (fun u => u k)
  have hproj : Measurable project := measurable_fst.prodMk
    ((measurable_pi_apply k).comp measurable_snd)
  have hprojLaw : ν.map project =
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : Fin (q k) => (volume : Measure unitInterval)) := by
    dsimp only [ν, matchedJumpUniformLaw, project]
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply k),
      Measure.map_id, Measure.infinitePi_map_eval]
  have htimeLaw (p : Ω) :
      Measurable (times p) ∧
        ν.map (times p) = Measure.pi (fun _ : Fin (q k) => (volume : Measure unitInterval)) := by
    let f : (ℕ → unitInterval) × (Fin (q k) → unitInterval) →
        (Fin (q k) → unitInterval) :=
      fun z j => if h : ∃ r, M p r k = some j then z.1 h.choose else z.2 j
    have hf : Measurable f := by
      apply measurable_pi_iff.mpr
      intro j
      dsimp only [f]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
    refine ⟨hf.comp hproj, ?_⟩
    change ν.map (f ∘ project) = _
    rw [← Measure.map_map hf hproj, hprojLaw]
    exact map_mixed_unitInterval_uniform (fun r => M p r k)
  have hsection (p : Ω) : ν.map (fun u => F (p, u)) = kernel (trees p) := by
    have hG : Measurable (G (trees p)) := measurable_const.prodMk measurable_id
    have hQt : Measurable (Q (trees p)) := hQ.comp measurable_prodMk_left
    have hT := (htimeLaw p).1
    change ν.map (G (trees p) ∘ Q (trees p) ∘ times p) = _
    rw [← Measure.map_map hG (hQt.comp hT), ← Measure.map_map hQt hT, (htimeLaw p).2,
      map_quantileCorners_volume]
  have hkernel : Measurable kernel := measurable_from_top
  refine ⟨hF, ?_⟩
  change (P.prod ν).map F = (P.map trees).bind kernel
  ext1 S hS
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS),
    Measure.bind_apply hS hkernel.aemeasurable,
    lintegral_map (f := fun t : PlaneTree => kernel t S)
      ((Measure.measurable_coe hS).comp hkernel) htrees]
  apply lintegral_congr
  intro p
  have hFp : Measurable (fun (u : U) => F (p, u)) :=
    Measurable.of_uncurry_left (f := fun p u => F (p, u)) (x := p) hF
  change ν ((fun u => F (p, u)) ⁻¹' S) = kernel (trees p) S
  rw [← Measure.map_apply hFp hS, hsection p]

private theorem quantileCorners_mem_choices (t : PlaneTree) {n : ℕ}
    (u : Fin n → unitInterval) : quantileCorners t u ∈ leftCornerChoices t n := by
  apply mem_leftCornerChoices_iff.mpr
  refine ⟨fun i => ?_, fun h => by simp [quantileCorners]⟩
  by_cases hi : i.1 = 0
  · simp [quantileCorners, hi]
  · simp only [quantileCorners, ite_eq_right hi, quantileCorner]
    exact min_le_left _ _

private def treeCornerCompacts {n : ℕ} (hn : 0 < n)
    (p : PlaneTree × (Fin n → ℕ)) : NonemptyCompacts ClosedDisk :=
  if h : p.1.size = n ∧ p.2 ∈ leftCornerChoices p.1 n then
    noncrossingTreeCompacts (leftCornerInverse hn
      ⟨⟨p.1, h.1⟩, ⟨p.2, mem_leftCornerChoices_iff.mp h.2⟩⟩)
  else codedCompactsOfRelation ∅

private theorem measurable_treeCornerCompacts {n : ℕ} (hn : 0 < n) :
    Measurable (treeCornerCompacts hn) := by
  let _ : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩
  exact measurable_of_countable _

private theorem map_treeCornerCompacts_uniformLeftCornerLaw {n : ℕ} (hn : 0 < n)
    (t : PlaneTree) (ht : t.size = n) :
    (uniformLeftCornerLaw t n).map (fun c => treeCornerCompacts hn (t, c)) =
      uniformEmbeddingCompacts n t := by
  classical
  have hm : Measurable (fun c => treeCornerCompacts hn (t, c)) :=
    (measurable_treeCornerCompacts hn).comp measurable_prodMk_left
  rw [← map_leftCorners_uniformEmbeddingLaw hn ht, Measure.map_map hm measurable_from_top,
    uniformEmbeddingCompacts, dite_eq_left ⟨hn, ht⟩]
  apply Measure.map_congr
  have ha : ∀ᵐ θ ∂uniformEmbeddingLaw hn t, θ ∈ shapeFiber hn t := by
    change (uniformEmbeddingLaw hn t) {θ | θ ∉ shapeFiber hn t} = 0
    rw [uniformEmbeddingLaw, Measure.uniformOfFinset_apply]
    have hempty : (shapeFiber hn t).filter (fun θ => θ ∉ shapeFiber hn t) = ∅ := by
      ext θ
      simp
    simp [hempty]
  filter_upwards [ha] with θ hθ
  have hshape : shape hn θ = t := by simpa [shapeFiber] using hθ
  have hsz := size_shape hn θ
  change treeCornerCompacts hn (t, (leftCorners hn θ).1) = noncrossingTreeCompacts θ
  subst t
  have hc : (leftCorners hn θ).1 ∈ leftCornerChoices (shape hn θ) n :=
    mem_leftCornerChoices_iff.mpr (leftCorners hn θ).2
  rw [treeCornerCompacts, dite_eq_left ⟨hsz, hc⟩]
  exact congrArg noncrossingTreeCompacts (leftCornerInverse_noncrossingTreeEquiv hn θ)

private theorem exists_coupled_walk_height {α : ℝ} {q : ℕ → ℕ}
    (P : ℕ → ProbabilityMeasure PlaneTree) (b : ℕ → ℝ)
    (hsize : ∀ k, ∀ᵐ t ∂(P k : Measure PlaneTree), t.size = q k)
    (hW : Tendsto (fun k => (P k).map (fun t => stepPath t.increments (b k))) atTop
      (𝓝 (levyExcLaw α)))
    (hH : ∀ ε > 0, Tendsto (fun k => (P k : Measure PlaneTree).real
      {t | ε < (t.treeHeight : ℝ) / q k}) atTop (𝓝 0)) :
    ∃ (T : ℕ → unitInterval → PlaneTree) (Z : unitInterval → D 1 ℝ),
      (∀ k, Measurable (T k)) ∧ Measurable Z ∧
      (∀ k, (volume : Measure unitInterval).map (T k) = (P k : Measure PlaneTree)) ∧
      (volume : Measure unitInterval).map Z = (levyExcLaw α : Measure (D 1 ℝ)) ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ k, (T k ω).size = q k) ∧
        Tendsto (fun k => stepPath (T k ω).increments (b k)) atTop (𝓝 (Z ω)) ∧
        Tendsto (fun k => ((T k ω).treeHeight : ℝ) / q k) atTop (𝓝 0) := by
  let w (k : ℕ) (τ : PlaneTree) := stepPath τ.increments (b k)
  let F (k : ℕ) (τ : PlaneTree) := (w k τ, (τ.treeHeight : ℝ) / q k)
  let G (k : ℕ) (τ : PlaneTree) := (w k τ, (0 : ℝ))
  let g : D 1 ℝ → D 1 ℝ × ℝ := fun z => (z, 0)
  let Q := (levyExcLaw α).map g
  have hF (k : ℕ) : Measurable (F k) := measurable_from_top
  have hG (k : ℕ) : Measurable (G k) := measurable_from_top
  have hg : Continuous g := continuous_id.prodMk continuous_const
  have hcomp (k : ℕ) : ((P k).map (w k)).map g = (P k).map (G k) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hg.measurable measurable_from_top
  have hGlim : Tendsto (fun k => (P k).map (G k)) atTop (𝓝 Q) := by
    have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (hW) hg
    simpa only [w, hcomp] using hlim
  have hdist (k : ℕ) (τ : PlaneTree) :
      dist (F k τ) (G k τ) = (τ.treeHeight : ℝ) / q k := by
    dsimp only [F, G]
    have hpos : 0 ≤ (τ.treeHeight : ℝ) / q k := by positivity
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hpos, max_eq_right hpos]
  have herr : ∀ ε > 0,
      Tendsto (fun k => (P k : Measure PlaneTree).real {τ | ε < dist (F k τ) (G k τ)})
        atTop (𝓝 0) := by
    intro ε hε
    simpa only [hdist] using hH ε hε
  have hlim := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    P hF hG herr hGlim
  obtain ⟨T, X, Y, hT, hX, hY, hJ, hYL, hae⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P F hF Q hlim
  have hTL (k : ℕ) : (volume : Measure unitInterval).map (T k) = (P k : Measure PlaneTree) := by
    have h := congrArg (Measure.map Prod.fst) (hJ k)
    have hgraph : Measurable (fun c : PlaneTree => (c, F k c)) :=
      measurable_id.prodMk (hF k)
    rw [Measure.map_map measurable_fst ((hT k).prodMk (hX k)),
      Measure.map_map measurable_fst hgraph] at h
    change (volume : Measure unitInterval).map (T k) = (P k : Measure PlaneTree).map id at h
    rwa [Measure.map_id] at h
  have hsize : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ k, (T k ω).size = q k := by
    apply ae_all_iff.mpr
    intro k
    apply ae_of_ae_map (hT k).aemeasurable (p := fun t => t.size = q k)
    rw [hTL k]
    exact hsize k
  have hYzero : ∀ᵐ ω ∂(volume : Measure unitInterval), (Y ω).2 = 0 := by
    apply ae_of_ae_map hY.aemeasurable (p := fun x => x.2 = (0 : ℝ))
    rw [hYL]
    change ∀ᵐ x ∂((levyExcLaw α : Measure (D 1 ℝ)).map g), x.2 = 0
    exact (MeasureTheory.ae_map_iff hg.measurable.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mpr
        (Eventually.of_forall fun _ => rfl)
  have hZL : (volume : Measure unitInterval).map (fun ω => (Y ω).1) =
      (levyExcLaw α : Measure (D 1 ℝ)) := by
    change (volume : Measure unitInterval).map (Prod.fst ∘ Y) = _
    rw [← Measure.map_map measurable_fst hY, hYL]
    change ((levyExcLaw α : Measure (D 1 ℝ)).map g).map Prod.fst = _
    rw [Measure.map_map measurable_fst hg.measurable]
    exact Measure.map_id
  refine ⟨T, fun ω => (Y ω).1, hT, hY.fst, hTL, hZL, ?_⟩
  filter_upwards [hae, hsize, hYzero] with ω hω hs hz
  have hobs : Tendsto (fun k => F k (T k ω)) atTop (𝓝 (Y ω)) :=
    hω.2.congr (fun k => hω.1 k)
  have hp := (continuous_fst.tendsto (Y ω)).comp hobs
  change Tendsto (fun k => stepPath (T k ω).increments (b k)) atTop (𝓝 (Y ω).1) at hp
  refine ⟨hs, hp, ?_⟩
  have hh := (continuous_snd.tendsto (Y ω)).comp hobs
  change Tendsto (fun k => ((T k ω).treeHeight : ℝ) / q k) atTop (𝓝 (Y ω).2) at hh
  rw [hz] at hh
  exact hh

private theorem measurableSet_pointwise_tendsto {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F : ℕ → Ω → E} {G : Ω → E} (hF : ∀ k, Measurable (F k)) (hG : Measurable G) :
    MeasurableSet {p | Tendsto (fun k => F k p) atTop (𝓝 (G p))} := by
  let rad (m : ℕ) := (1 : ℝ) / (m + 1)
  have heq : {p | Tendsto (fun k => F k p) atTop (𝓝 (G p))} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, {p | N ≤ k → dist (F k p) (G p) < rad m} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop]
    constructor
    · intro h m
      exact h (rad m) (by dsimp [rad]; positivity)
    · intro h δ hδ
      obtain ⟨m, hm⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds hδ)).exists
      obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun k hk => (hN k hk).trans hm⟩
  rw [heq]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro k
  by_cases hk : N ≤ k
  · simpa only [hk, true_implies] using measurableSet_lt ((hF k).dist hG)
      (measurable_const (a := rad m))
  · simp [hk]

/-- The uniform shape-fibre embedding transfers walk convergence and negligible height to
convergence in law toward the uniform stable triangulation. -/
theorem stable_of_walk_height {α : ℝ} (hα : 1 < α ∧ α < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hqpos : ∀ k, 0 < q k)
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (hbtop : Tendsto b atTop atTop)
    (Q : ℕ → ProbabilityMeasure PlaneTree)
    (Ptree : (k : ℕ) → ProbabilityMeasure (NoncrossingTree (q k)))
    (hPtree : ∀ k, (Ptree k : Measure (NoncrossingTree (q k))) =
      (Q k : Measure PlaneTree).bind (uniformEmbeddingLaw (hqpos k)))
    (hsize : ∀ k, ∀ᵐ t ∂(Q k : Measure PlaneTree), t.size = q k)
    (hW : Tendsto (fun k => (Q k).map (fun t => stepPath t.increments (b k))) atTop
      (𝓝 (levyExcLaw α)))
    (hH : ∀ ε > 0, Tendsto (fun k => (Q k : Measure PlaneTree).real
      {t | ε < (t.treeHeight : ℝ) / q k}) atTop (𝓝 0)) :
    Tendsto (fun k => (Ptree k).map noncrossingTreeCompacts) atTop
      (𝓝 (uniformStableTriangulationLaw α)) := by
  obtain ⟨T, Z, hT, hZ, hTL, hZL, hconv⟩ := exists_coupled_walk_height Q b hsize hW hH
  classical
  let Ω := D 1 ℝ × (ℕ → PlaneTree)
  let U := (ℕ → unitInterval) × ((k : ℕ) → Fin (q k) → unitInterval)
  let P₀ : unitInterval → Ω := fun ω => (Z ω, fun k => T k ω)
  let P : Measure Ω := (volume : Measure unitInterval).map P₀
  let ν := matchedJumpUniformLaw q
  let μ₀ := P.prod ν
  
  let w (p : Ω) (k : ℕ) := stepPath (p.2 k).increments (b k)
  let M (p : Ω) := matchedJumpSelection (q := q) (p.1, w p)
  let times (k : ℕ) (p : Ω × U) :=
    matchedCornerTimes (M p.1) p.2.1 p.2.2 k
  let C (k : ℕ) (p : Ω × U) := quantileCorners (p.1.2 k) (times k p)
  let ξ (k : ℕ) (p : Ω × U) := (p.1.2 k, C k p)
  let proj : Ω × U → D 1 ℝ × (ℕ → unitInterval) := Prod.map Prod.fst Prod.fst
  let ℓ (p : Ω × U) := seqJumpLabelling p.1.1 p.2.1
  let K (k : ℕ) (p : Ω × U) := treeCornerCompacts (hqpos k) (ξ k p)
  let Klim (p : Ω × U) := triangulatedCompacts p.1.1 (ℓ p)
  have hα' : 1 < α ∧ α < 2 := hα
  have hP₀ : Measurable P₀ := hZ.prodMk (measurable_pi_iff.mpr hT)
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let _ : IsProbabilityMeasure ν := by dsimp [ν, matchedJumpUniformLaw]; infer_instance
  have hproj : Measurable proj :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hPZ : P.map Prod.fst = (levyExcLaw α : Measure (D 1 ℝ)) := by
    rw [show P = (volume : Measure unitInterval).map P₀ from rfl,
      Measure.map_map measurable_fst hP₀]
    exact hZL
  have hPT (k : ℕ) : P.map (fun p => p.2 k) =
      (Q k : Measure PlaneTree) := by
    have heval : Measurable (fun p : Ω => p.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    rw [show P = (volume : Measure unitInterval).map P₀ from rfl,
      Measure.map_map heval hP₀]
    exact hTL k
  have hprojLaw : μ₀.map proj = (levyExcLaw α : Measure (D 1 ℝ)).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)) := by
    change (P.prod ν).map (Prod.map Prod.fst Prod.fst) = _
    rw [← Measure.map_prod_map P ν measurable_fst measurable_fst, hPZ]
    simp [ν, matchedJumpUniformLaw]
  have hKlim : AEMeasurable Klim μ₀ := by
    have hm := aemeasurable_triangulatedCompacts_levyExcLaw hα'
    rw [← hprojLaw] at hm
    exact hm.comp_measurable hproj
  have hξ (k : ℕ) := map_matchedCornerTimes_quantileCorners (q := q)
    (id : PlaneTree → PlaneTree) P b k
  have hK (k : ℕ) : Measurable (K k) :=
    (measurable_treeCornerCompacts _).comp (hξ k).1
  have hLaw (k : ℕ) : μ₀.map (K k) =
      (Ptree k).map noncrossingTreeCompacts := by
    let G (t : PlaneTree) := (uniformLeftCornerLaw t (q k)).map (fun c => (t, c))
    have hG : Measurable G := measurable_from_top
    have hxiLaw : μ₀.map (ξ k) = (P.map (fun p => p.2 k)).bind G := (hξ k).2
    have hxiMeas : Measurable (ξ k) := (hξ k).1
    change μ₀.map (treeCornerCompacts (hqpos k) ∘ ξ k) = _
    rw [← Measure.map_map (measurable_treeCornerCompacts _) hxiMeas, hxiLaw,
      Measure.map_bind hG.aemeasurable (measurable_treeCornerCompacts _).aemeasurable,
      hPT, ProbabilityMeasure.toMeasure_map, hPtree k, Measure.map_bind measurable_from_top.aemeasurable measurable_from_top.aemeasurable]
    apply Measure.bind_congr_right
    filter_upwards [hsize k] with t ht
    rw [show G t = (uniformLeftCornerLaw t (q k)).map (fun c => (t, c)) from rfl,
      Measure.map_map (measurable_treeCornerCompacts _) measurable_prodMk_left]
    change (uniformLeftCornerLaw t (q k)).map (fun c => treeCornerCompacts (hqpos k) (t, c)) =
      (uniformEmbeddingLaw (hqpos k) t).map noncrossingTreeCompacts
    rw [map_treeCornerCompacts_uniformLeftCornerLaw _ t ht, uniformEmbeddingCompacts,
      dite_eq_left ⟨hqpos k, ht⟩]
  have hLawLim : μ₀.map Klim = (uniformStableTriangulationLaw α :
      Measure (NonemptyCompacts ClosedDisk)) := by
    let f := fun p : D 1 ℝ × (ℕ → unitInterval) =>
      triangulatedCompacts p.1 (seqJumpLabelling p.1 p.2)
    have hm := aemeasurable_triangulatedCompacts_levyExcLaw hα'
    rw [← hprojLaw] at hm
    change μ₀.map (f ∘ proj) = _
    rw [← hm.map_map_of_aemeasurable hproj.aemeasurable, hprojLaw]
    rfl
  have hTrees : ∀ᵐ p ∂P, (∀ k, (p.2 k).size = q k) ∧
      Tendsto (w p) atTop (𝓝 p.1) ∧
      Tendsto (fun k => ((p.2 k).treeHeight : ℝ) / q k) atTop (𝓝 0) := by
    have hEval (k : ℕ) : Measurable (fun p : Ω => p.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    have hSize : MeasurableSet {p : Ω | ∀ k, (p.2 k).size = q k} := by
      rw [show {p : Ω | ∀ k, (p.2 k).size = q k} =
          ⋂ k, {p : Ω | (p.2 k).size = q k} by ext p; simp]
      exact MeasurableSet.iInter fun k => measurableSet_eq_fun
        ((show Measurable PlaneTree.size from measurable_from_top).comp (hEval k))
        measurable_const
    have hWalk : MeasurableSet {p : Ω | Tendsto (w p) atTop (𝓝 p.1)} :=
      measurableSet_pointwise_tendsto (fun k =>
        (show Measurable (fun t : PlaneTree => stepPath t.increments (b k))
          from measurable_from_top).comp (hEval k)) measurable_fst
    have hHeight : MeasurableSet {p : Ω |
        Tendsto (fun k => ((p.2 k).treeHeight : ℝ) / q k) atTop (𝓝 0)} :=
      measurableSet_pointwise_tendsto (fun k =>
        (show Measurable (fun t : PlaneTree => (t.treeHeight : ℝ) / q k)
          from measurable_from_top).comp (hEval k)) measurable_const
    exact (MeasureTheory.ae_map_iff hP₀.aemeasurable
      (hSize.inter (hWalk.inter hHeight))).mpr hconv
  have hTrees' : ∀ᵐ p : Ω × U ∂μ₀, (∀ k, (p.1.2 k).size = q k) ∧
      Tendsto (w p.1) atTop (𝓝 p.1.1) ∧
      Tendsto (fun k => ((p.1.2 k).treeHeight : ℝ) / q k) atTop (𝓝 0) := by
    apply ae_of_ae_map measurable_fst.aemeasurable (p := fun p : Ω =>
      (∀ k, (p.2 k).size = q k) ∧ Tendsto (w p) atTop (𝓝 p.1) ∧
        Tendsto (fun k => ((p.2 k).treeHeight : ℝ) / q k) atTop (𝓝 0))
    change ∀ᵐ p ∂(P.prod ν).map Prod.fst, _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact hTrees
  have hGeom0 := levyExcLaw_endpoints_pos ⟨hα'.1, hα'.2.le⟩
  have hJumps0 := ae_leftLim_le_levyExcLaw ⟨hα'.1, hα'.2.le⟩
  have hReg0 := ae_stableLaminationRegularity_levyExcLaw hα'
  have hfstLaw : μ₀.map (Prod.fst ∘ Prod.fst) = (levyExcLaw α : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_fst measurable_fst, show μ₀ = P.prod ν from rfl,
      Measure.map_fst_prod, measure_univ, one_smul, hPZ]
  have hGeom' := hGeom0.and (hJumps0.and hReg0)
  rw [← hfstLaw] at hGeom'
  have hGeom := ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable hGeom'
  have hLabel' := ae_stable_not_isLocalMin_jumpLabelPoint hα'
  rw [← hprojLaw] at hLabel'
  have hLabel := ae_of_ae_map hproj.aemeasurable hLabel'
  have hKconv : ∀ᵐ p ∂μ₀, Tendsto (fun k => K k p) atTop (𝓝 (Klim p)) := by
    filter_upwards [hTrees', hGeom, hLabel] with p hp hg hl
    obtain ⟨hsz, hw, hh⟩ := hp
    obtain ⟨he, hjump, hdense, hmin, hafter, hbefore, hlocal⟩ := hg
    let D (k : ℕ) : DecoratedPlaneTree (q k) :=
      ⟨⟨p.1.2 k, hsz k⟩, ⟨C k p, mem_leftCornerChoices_iff.mp
        (quantileCorners_mem_choices (p.1.2 k) (times k p))⟩⟩
    let θ (k : ℕ) := leftCornerInverse (hqpos k) (D k)
    have hshape (k : ℕ) : shape (hqpos k) (θ k) = p.1.2 k :=
      shape_leftCornerInverse _ _
    have hcorner (k : ℕ) (j : Fin (q k)) :
        leftCount (hqpos k) (θ k) j = C k p j := by
      change (noncrossingTreeEquiv_decoratedPlaneTree _ (leftCornerInverse _ (D k))).2.1 j = _
      rw [noncrossingTreeEquiv_leftCornerInverse]
    have hleft (s : unitInterval) (hs0 : 0 < s) (hs1 : s < 1)
        (j : (k : ℕ) → Fin (q k)) (c : ℝ) (hc : 0 < c)
        (hj : Tendsto (fun k => ((j k).1 : ℝ) / q k) atTop (𝓝 (s : ℝ)))
        (hchild : Tendsto (fun k =>
          (childCount (hqpos k) (θ k) (j k) : ℝ) / b k) atTop (𝓝 c)) :
        Tendsto (fun k => (leftCount (hqpos k) (θ k) (j k) : ℝ) /
          childCount (hqpos k) (θ k) (j k)) atTop (𝓝 (ℓ p s : ℝ)) := by
      let deg (k : ℕ) := (p.1.2 k).degrees.getD (j k).1 0
      have hdeg : Tendsto (fun k => (deg k : ℝ) / b k) atTop (𝓝 c) := by
        simpa only [childCount, hshape, deg] using hchild
      have hBInv : Tendsto (fun k => (1 : ℝ) / b k) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hbtop
      have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hqtop
      have hQInv : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
      have hjtime : Tendsto (fun k => matchedVertexTime (j k)) atTop (𝓝 s) := by
        apply tendsto_subtype_rng.mpr
        simpa only [matchedVertexTime, add_div, add_zero] using hj.add hQInv
      have hjump' : Tendsto (fun k => pathJump (w p.1 k) (matchedVertexTime (j k)))
          atTop (𝓝 c) := by
        have hd := hdeg.sub hBInv
        rw [sub_zero] at hd
        apply hd.congr'
        filter_upwards [] with k
        rw [stepPath_jump_at_matchedVertexTime (p.1.2 k) (hsz k), sub_div]
      have hjlarge : ∀ᶠ k in atTop, c / 2 ≤
          |pathJump (w p.1 k) (matchedVertexTime (j k))| := by
        filter_upwards [hjump'.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hk
        exact hk.le.trans (le_abs_self _)
      obtain ⟨σ, hσ⟩ := exists_jumpAligned hw
      have hsne := (macroscopic_jump_eventually_matched hσ _ s _ (half_pos hc)
        hjtime hjlarge).1
      have hspos := lt_of_le_of_ne (sub_nonneg.mpr (hjump s)) hsne.symm
      obtain ⟨r, ⟨hr, hru⟩, _⟩ := existsUnique_enumeratedJump p.1.1 s hs0 hs1 hspos
      have htime := ((eventuallyMatchedJumpSelection q).2.2.2.2
        p.1.1 p.1.2 b hsz hqtop hb hbtop hw r hr).2
      have hmatch : ∀ᶠ k in atTop, M p.1 r k = some (j k) := by
        apply htime j c hc _ hdeg
        rwa [hru]
      have hlabelValue : ℓ p s = p.2.1 r := by
        let hcover : ∃ m, unitJumpTimeCover m p.1.1 = s := ⟨r, hru⟩
        have hh : Nat.find hcover = r := by
          refine le_antisymm (Nat.find_min' hcover hru) ?_
          by_contra! hlt
          exact hr.2.2.2 _ hlt ((Nat.find_spec hcover).trans hru.symm)
        change seqJumpLabellingOf unitJumpTimeCover p.1.1 p.2.1 s = _
        rw [seqJumpLabellingOf, dite_eq_left ⟨hspos, hcover⟩, hh]
      have hdegTop : Tendsto deg atTop atTop := by
        apply tendsto_atTop.mpr
        intro N
        filter_upwards [hbtop.eventually_ge_atTop ((N : ℝ) / (c / 2)),
          hdeg.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hB hD
        have hN := (div_le_iff₀ (half_pos hc)).mp hB
        have hD' := (lt_div_iff₀ (hb k)).mp hD
        exact_mod_cast (show (N : ℝ) ≤ deg k by linarith [mul_comm (b k) (c / 2)])
      rw [hlabelValue]
      apply (tendsto_quantileCorner_div hdegTop (p.2.1 r)).congr'
      filter_upwards [hmatch, hj.eventually (Ioi_mem_nhds hs0)] with k hmk hjk
      have hne : (j k).1 ≠ 0 := by
        intro heq
        simp [heq] at hjk
      have hsM : ∃ a, M p.1 a k = some (j k) := ⟨r, hmk⟩
      have heq : hsM.choose = r :=
        matchedJumpSelection_inj (p.1.1, w p.1) k _ _ _ hsM.choose_spec hmk
      simp [hcorner, childCount, hshape, C, times, matchedCornerTimes, quantileCorners,
        hsM, heq, hne, deg]
    have hlimit := tendsto_noncrossingTreeCompacts_cadlag p.1.1 (ℓ p)
      hqpos θ b hb
      (by simpa only [hshape] using hh) (by simpa only [hshape] using hw)
      hleft hl he.1 he.2.2.1 he.2.1 hjump hdense hmin hafter hbefore hlocal
    apply hlimit.congr
    intro k
    have hvalid := quantileCorners_mem_choices (p.1.2 k) (times k p)
    change noncrossingTreeCompacts (θ k) = treeCornerCompacts _ (p.1.2 k, C k p)
    rw [treeCornerCompacts, dite_eq_left ⟨hsz k, hvalid⟩]
  have hd := tendstoInDistribution_of_ae_tendsto
    (fun k => (hK k).aemeasurable) hKlim hKconv
  have hn (k : ℕ) : (⟨μ₀.map (K k), inferInstance⟩ :
      ProbabilityMeasure (NonemptyCompacts ClosedDisk)) = (Ptree k).map noncrossingTreeCompacts :=
    ProbabilityMeasure.toMeasure_injective (hLaw k)
  have hlim : (⟨μ₀.map Klim, inferInstance⟩ :
      ProbabilityMeasure (NonemptyCompacts ClosedDisk)) = uniformStableTriangulationLaw α :=
    ProbabilityMeasure.toMeasure_injective hLawLim
  simpa only [hn, hlim] using hd.tendsto


end

end TriangulatingStableLaminations.Proofs.MainTheorem
