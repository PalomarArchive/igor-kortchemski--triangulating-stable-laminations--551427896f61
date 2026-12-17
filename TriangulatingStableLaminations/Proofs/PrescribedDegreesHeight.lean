/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import TriangulatingStableLaminations.Proofs.PrescribedDegreesAuxShape
import BGW.Tree.Height
import BGW.Tree.Width
import Mathlib.Data.List.Permutation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import BGW.Skorokhod.ExchangeableBlockBridgeAuxMaximal

/-!
# Corollary 4.3: the height is negligible
-/

public section

open BGW BGW.Combinatorics.NonCrossingTree
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
open BGW.Skorokhod.ExchangeableBlockBridge

namespace TriangulatingStableLaminations.Proofs
namespace PrescribedDegreesHeight

/-- The ancestors before a vertex are the weak record minima of the Łukasiewicz path read
backwards from that vertex. -/
noncomputable def weakAncestors (t : PlaneTree) (i : Fin t.size) : Finset ℕ := by
  classical
  exact (Finset.range i.val).filter fun j =>
    ∀ k, j ≤ k → k ≤ i.val → t.lukasiewicz j ≤ t.lukasiewicz k

/-- The strict version of `weakAncestors`. -/
noncomputable def strictAncestors (t : PlaneTree) (i : Fin t.size) : Finset ℕ := by
  classical
  exact (Finset.range i.val).filter fun j =>
    ∀ k, j < k → k ≤ i.val → t.lukasiewicz j < t.lukasiewicz k

private theorem card_weakAncestors (t : PlaneTree) (i : Fin t.size) :
    (weakAncestors t i).card = t.height i := by
  classical
  exact (t.height_eq_card_recordMin i).symm

/-- A maximizing DFS vertex has height equal to its number of weak ancestral records. -/
theorem exists_vertex_card_weakAncestors (t : PlaneTree) :
    ∃ i : Fin t.size, (weakAncestors t i).card = t.treeHeight := by
  classical
  have hne : (Finset.univ : Finset (Fin t.size)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp t.size_pos
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne t.height
  exact ⟨i, (card_weakAncestors t i).trans hi.symm⟩

/-- Strict ancestral records lying in an integer interval are at most its cardinality plus one. -/
theorem card_strictAncestors_le {t : PlaneTree} {i : Fin t.size} {a b : ℤ}
    (ha : ∀ j ∈ strictAncestors t i, a ≤ t.lukasiewicz j)
    (hb : ∀ j ∈ strictAncestors t i, t.lukasiewicz j ≤ b) :
    (strictAncestors t i).card ≤ (b + 1 - a).toNat := by
  classical
  have hmaps : Set.MapsTo t.lukasiewicz (strictAncestors t i : Set ℕ) (Finset.Icc a b) := by
    intro j hj
    exact Finset.mem_Icc.mpr ⟨ha j hj, hb j hj⟩
  have hinj : Set.InjOn t.lukasiewicz (strictAncestors t i : Set ℕ) := by
    intro j hj l hl hjl
    change j ∈ strictAncestors t i at hj
    change l ∈ strictAncestors t i at hl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hj' := hj
      rw [strictAncestors, Finset.mem_filter] at hj'
      have hlt' := hj'.2 l hlt (Finset.mem_range.mp (Finset.mem_filter.mp hl).1).le
      omega
    · have hl' := hl
      rw [strictAncestors, Finset.mem_filter] at hl'
      have hlt' := hl'.2 j hlt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le
      omega
  simpa only [Int.card_Icc] using
    Finset.card_le_card_of_injOn t.lukasiewicz hmaps hinj



/-- The centered real Łukasiewicz increments, at the bridge mean `-1 / t.size`. -/
noncomputable def centeredIncrement (t : PlaneTree) (i : Fin t.increments.length) : ℝ :=
  (t.increments.get i : ℝ) +
    1 / (t.size : ℝ)

private theorem sum_map_increments (t : PlaneTree) (f : ℤ → ℝ) :
    (∑ i : Fin t.increments.length, f (t.increments.get i)) = (t.increments.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ t.increments.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

private theorem sum_centeredIncrement (t : PlaneTree) :
    (∑ i, centeredIncrement t i) = 0 := by
  have hn : (t.size : ℝ) ≠ 0 := by exact_mod_cast t.size_pos.ne'
  have hs := sum_map_increments t (fun z : ℤ => (z : ℝ))
  rw [← Int.cast_list_sum, PlaneTree.sum_increments] at hs
  simp only [Int.cast_neg, Int.cast_one] at hs
  simp_rw [centeredIncrement, Finset.sum_add_distrib]
  rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    PlaneTree.length_increments]
  field_simp
  ring

private theorem sum_sq_centeredIncrement (t : PlaneTree) :
    (∑ i, centeredIncrement t i ^ 2) =
      (t.increments.map fun z : ℤ => (z : ℝ) ^ 2).sum - 1 / (t.size : ℝ) := by
  have hn : (t.size : ℝ) ≠ 0 := by exact_mod_cast t.size_pos.ne'
  have hs := sum_map_increments t (fun z : ℤ => (z : ℝ))
  rw [← Int.cast_list_sum, PlaneTree.sum_increments] at hs
  simp only [Int.cast_neg, Int.cast_one] at hs
  have hsq := sum_map_increments t (fun z : ℤ => (z : ℝ) ^ 2)
  simp_rw [centeredIncrement, add_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hs, hsq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    PlaneTree.length_increments]
  field_simp
  ring

/-- Second-moment maximal inequality for a uniformly shuffled row, normalized by the number of
permutations. -/
theorem badPrefixes_probability_le {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    {r : ℝ} (hr : 0 < r) :
    ((badPrefixes a r n).card : ℝ) / (n.factorial : ℝ) ≤
      4 * (∑ i, a i ^ 2) / r ^ 2 := by
  classical
  have hhalf := shuffledPrefix_firstHalf_bound a ha hr
  rw [Fintype.card_perm, Fintype.card_fin] at hhalf
  have hdouble : ((badPrefixes a r n).card : ℝ) ≤
      2 * (badPrefixes a r (n / 2)).card := by
    exact_mod_cast badPrefixes_card_le_twice_half a ha r
  have hdouble' := mul_le_mul_of_nonneg_left hdouble (sq_nonneg r)
  have hbound : r ^ 2 * ((badPrefixes a r n).card : ℝ) ≤
      4 * (n.factorial : ℝ) * ∑ i, a i ^ 2 := by
    nlinarith
  have hfact : (0 : ℝ) < n.factorial := by
    exact_mod_cast n.factorial_pos
  rw [le_div_iff₀ (sq_pos_of_pos hr), div_mul_eq_mul_div, div_le_iff₀ hfact]
  convert hbound using 1 <;> ring


/-- The centered energy of a prescribed-degree word is bounded by its prescribed second moment. -/
theorem sum_sq_centeredIncrement_le {t : PlaneTree} {d : ℕ →₀ ℕ} {C : ℝ}
    (hd : ∀ i, t.degrees.count i = d i)
    (hC : d.sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C * t.size) :
    (∑ i, centeredIncrement t i ^ 2) ≤ (C - 1) * t.size + 2 := by
  let D := d.sum (fun i m => (i : ℝ) ^ 2 * m)
  let S := (t.increments.map fun z : ℤ => (z : ℝ) ^ 2).sum
  have hn : (t.size : ℝ) ≠ 0 := by exact_mod_cast t.size_pos.ne'
  have hform := PrescribedDegrees.sum_sq_increments_div_size t hd
  have hD : d.sum (fun i m => (i : ℝ) ^ 2 * ((m : ℝ) / t.size)) = D / t.size := by
    dsimp only [D]
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hD] at hform
  have hraw : S = D - t.size + 2 := by
    calc
      S = S / t.size * t.size := (div_mul_cancel₀ _ hn).symm
      _ = (D / t.size - 1 + 2 / t.size) * t.size := by rw [hform]
      _ = D - t.size + 2 := by field_simp
  rw [sum_sq_centeredIncrement]
  change S - 1 / (t.size : ℝ) ≤ (C - 1) * t.size + 2
  have hinv : 0 ≤ 1 / (t.size : ℝ) := by positivity
  change D ≤ C * (t.size : ℝ) at hC
  linarith

/-- The second-moment shuffle bound specialized to a prescribed-degree tree. -/
theorem badPrefixes_centeredIncrement_probability_le {t : PlaneTree} {d : ℕ →₀ ℕ} {C r : ℝ}
    (hd : ∀ i, t.degrees.count i = d i)
    (hC : d.sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C * t.size) (hr : 0 < r) :
    ((badPrefixes (centeredIncrement t) r t.increments.length).card : ℝ) /
        (t.increments.length.factorial : ℝ) ≤
      4 * ((C - 1) * t.size + 2) / r ^ 2 := by
  refine (badPrefixes_probability_le (centeredIncrement t) (sum_centeredIncrement t) hr).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_sq_centeredIncrement_le hd hC) (by norm_num))
    (sq_nonneg r)


/- The gap is the current Łukasiewicz value minus its minimum so far,
when the word is read backwards. -/
private def recordCounts (gap : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | i :: is =>
    let rest := recordCounts (gap + 1 - i) is
    (rest.1 + (if gap = 0 then 1 else 0),
      rest.2 + (if gap + 1 < i then 1 else 0))

private def branchPatterns : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 => (branchPatterns m).image (List.cons true) ∪
      (branchPatterns m).image (List.cons false)

private theorem mem_branchPatterns {m : ℕ} {w : List Bool} :
    w ∈ branchPatterns m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [branchPatterns]
  | succ m ih =>
    cases w with
    | nil => simp [branchPatterns]
    | cons b w => cases b <;> simp [branchPatterns, ih]

private theorem sum_branchPatterns_succ (m : ℕ) (f : List Bool → ℝ) :
    ∑ w ∈ branchPatterns (m + 1), f w =
      (∑ w ∈ branchPatterns m, f (true :: w)) + ∑ w ∈ branchPatterns m, f (false :: w) := by
  rw [branchPatterns, Finset.sum_union]
  · rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
  · simp [Finset.disjoint_left]

private def patternWeight (q : ℝ) : List Bool → ℝ
  | [] => 1
  | b :: w => (if b then q else 1 - q) * patternWeight q w

private theorem patternWeight_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (w : List Bool) :
    0 ≤ patternWeight q w := by
  induction w with
  | nil => simp [patternWeight]
  | cons b w ih =>
    cases b <;> simp only [patternWeight, Bool.false_eq_true, ite_false, ite_true] <;> positivity

private theorem patternWeight_eq (q : ℝ) (w : List Bool) :
    patternWeight q w = q ^ w.count true * (1 - q) ^ (w.length - w.count true) := by
  induction w with
  | nil => simp [patternWeight]
  | cons b w ih =>
    have h := List.count_le_length (a := true) (l := w)
    cases b <;> simp [patternWeight, ih]
    · rw [show w.length + 1 - w.count true = w.length - w.count true + 1 by omega, pow_succ]
      ring
    · ring

private def decodeBranches : List Bool → List ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | true :: w, ds, es => max 2 (ds.headD 2) :: decodeBranches w ds.tail es
  | false :: w, ds, es => min 1 (es.headD 1) :: decodeBranches w ds es.tail

/- At a weak record the expected multiplier is one. Away from a weak record
only a strict record can change the weight, and it decreases the weight. -/
private noncomputable def recordWeight (q : ℝ) (counts : ℕ × ℕ) : ℝ :=
  (1 - q / 2)⁻¹ ^ counts.1 * (1 / 2 : ℝ) ^ counts.2

private theorem sum_weighted_records {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (m k gap : ℕ) (ds es : List ℕ) :
    ∑ w ∈ branchPatterns m, patternWeight q w *
      recordWeight q (recordCounts gap ((decodeBranches w ds es).take k)) ≤ 1 := by
  induction m generalizing k gap ds es with
  | zero => simp [branchPatterns, patternWeight, decodeBranches, recordCounts, recordWeight]
  | succ m ih =>
    rw [sum_branchPatterns_succ]
    cases k with
    | zero =>
      simp only [List.take_zero, patternWeight, ite_true, Bool.false_eq_true, ite_false,
        recordCounts, recordWeight, pow_zero, mul_one, ← Finset.mul_sum]
      have h := ih 0 gap ds es
      simp only [List.take_zero, recordCounts, recordWeight, pow_zero, mul_one] at h
      nlinarith
    | succ k =>
      let d := max 2 (ds.headD 2)
      let e := min 1 (es.headD 1)
      let b := if gap = 0 then (1 - q / 2)⁻¹ else (1 : ℝ)
      let a := if gap + 1 < d then (1 / 2 : ℝ) else 1
      have hd : 2 ≤ d := le_max_left _ _
      have he : e ≤ 1 := min_le_left _ _
      have hb₀ : 0 < 1 - q / 2 := by linarith
      have hb : 0 ≤ b := by dsimp [b]; split <;> positivity
      have ha : 0 ≤ a := by dsimp [a]; split <;> norm_num
      have hex : q * b * a + (1 - q) * b ≤ 1 := by
        by_cases hg : gap = 0
        · have hs : gap + 1 < d := by omega
          have ha' : a = 1 / 2 := ite_eq_left hs
          have hb' : b = (1 - q / 2)⁻¹ := ite_eq_left hg
          rw [ha', hb']
          calc
            _ = (1 - q / 2) * (1 - q / 2)⁻¹ := by ring
            _ = 1 := mul_inv_cancel₀ hb₀.ne'
            _ ≤ 1 := le_rfl
        · have ha' : a ≤ 1 := by dsimp [a]; split <;> norm_num
          simp only [b, hg, ite_false, mul_one]
          nlinarith [mul_le_mul_of_nonneg_left ha' hq]
      have hassoc (x p v a b : ℝ) : x * p * (v * b * a) = (x * b * a) * (p * v) := by ring
      have htrue (w : List Bool) :
          recordWeight q (recordCounts gap ((decodeBranches (true :: w) ds es).take (k + 1))) =
            recordWeight q (recordCounts (gap + 1 - d) ((decodeBranches w ds.tail es).take k)) *
              b * a := by
        simp only [decodeBranches, List.take_succ_cons, recordCounts, recordWeight, pow_add, d]
        have hcast (p : Prop) [Decidable p] (x : ℝ) :
            x ^ (if p then 1 else 0 : ℕ) = if p then x else 1 := by split <;> simp
        simp only [hcast, a, b, d]
        ring
      have hfalse (w : List Bool) :
          recordWeight q (recordCounts gap ((decodeBranches (false :: w) ds es).take (k + 1))) =
            recordWeight q (recordCounts (gap + 1 - e) ((decodeBranches w ds es.tail).take k)) *
              b * 1 := by
        have hne : ¬ gap + 1 < e := by omega
        change recordWeight q (recordCounts gap (e :: (decodeBranches w ds es.tail).take k)) = _
        simp only [recordCounts, recordWeight, hne, ite_false, Nat.add_zero, pow_add, mul_one]
        by_cases hg : gap = 0 <;> simp [b, hg]; ring
      have hassoc' (x p v b : ℝ) : x * p * (v * b) = (x * b) * (p * v) := by ring
      simp only [htrue, hfalse, patternWeight, ite_true, Bool.false_eq_true, ite_false, hassoc,
        mul_one, hassoc', ← Finset.mul_sum]
      have ht := mul_le_mul_of_nonneg_left (ih k (gap + 1 - d) ds.tail es)
        (show 0 ≤ q * b * a by positivity)
      have hf := mul_le_mul_of_nonneg_left (ih k (gap + 1 - e) ds es.tail)
        (show 0 ≤ (1 - q) * b by positivity)
      exact (add_le_add ht hf).trans (by simpa only [mul_one] using hex)

private theorem card_patterns_count (m l : ℕ) :
    ((branchPatterns m).filter fun w => w.count true = l).card = m.choose l := by
  induction m generalizing l with
  | zero => cases l <;> simp [branchPatterns, Finset.filter_singleton, List.count_nil]
  | succ m ih =>
    let f : List Bool → ℝ := fun w => if w.count true = l then 1 else 0
    have hs (b : Bool) (a : ℕ) (h : ∀ w : List Bool, (b :: w).count true = l ↔ w.count true = a) :
        (∑ w ∈ branchPatterns m, f (b :: w)) = (m.choose a : ℝ) := by
      simp only [f, h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ih]
    have he : (((branchPatterns (m + 1)).filter fun w => w.count true = l).card : ℝ) =
        ∑ w ∈ branchPatterns (m + 1), f w := by simp [f]
    rw [sum_branchPatterns_succ] at he
    rw [hs false l (by simp)] at he
    cases l with
    | zero =>
      have hz : (∑ w ∈ branchPatterns m, f (true :: w)) = 0 := by simp [f]
      rw [hz, zero_add] at he
      simpa using he
    | succ l =>
      rw [hs true l (by simp)] at he
      rw [Nat.choose_succ_succ]
      norm_cast at he

private noncomputable def binomialMass (m : ℕ) (q : ℝ) (l : ℕ) : ℝ :=
  (m.choose l : ℝ) * (q ^ l * (1 - q) ^ (m - l))

private theorem sum_binomialMass (m : ℕ) (q : ℝ) :
    ∑ l ∈ Finset.range (m + 1), binomialMass m q l = 1 := by
  convert (add_pow q (1 - q) m).symm using 1
  · apply Finset.sum_congr rfl
    intro l _
    unfold binomialMass
    ring
  · ring

private theorem binomialMass_adjacent {m k : ℕ} (hk : k < m) (q : ℝ) :
    binomialMass m q (k + 1) * ((k + 1 : ℝ) * (1 - q)) =
      binomialMass m q k * ((m - k : ℝ) * q) := by
  have hc : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [← Nat.add_one_mul_choose_eq, mul_comm (j + 1), Nat.choose_mul_succ_eq]
  have hc' : (m.choose (k + 1) : ℝ) * (k + 1) = (m.choose k : ℝ) * (m - k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast hc
  rw [binomialMass, binomialMass, show m - k = m - (k + 1) + 1 by omega, pow_succ q,
    pow_succ (1 - q)]
  linear_combination (q ^ k * q * (1 - q) ^ (m - (k + 1)) * (1 - q)) * hc'

private theorem empirical_binomialMass_lower {m l : ℕ} (hl : 0 < l) (hlm : l < m) :
    1 ≤ (m + 1 : ℝ) * binomialMass m ((l : ℝ) / m) l := by
  let q : ℝ := (l : ℝ) / m
  have hm : (0 : ℝ) < m := by exact_mod_cast (hl.trans hlm)
  have hq : 0 < q := by positivity
  have hq' : q < 1 := (div_lt_one hm).mpr (by exact_mod_cast hlm)
  have hsum := sum_binomialMass m q
  have hadj {k : ℕ} (hk : k < m) :
      (binomialMass m q k ≤ binomialMass m q (k + 1) ↔ k < l) := by
    have hpos : 0 < binomialMass m q k := by
      have hc : 0 < m.choose k := Nat.choose_pos hk.le
      unfold binomialMass
      positivity
    have hfac : 0 < (k + 1 : ℝ) * (1 - q) := by positivity
    rw [← mul_le_mul_iff_left₀ hfac, binomialMass_adjacent hk,
      mul_le_mul_iff_right₀ hpos]
    have hqm : q * (m : ℝ) = l := div_mul_cancel₀ _ hm.ne'
    have hkl : ((k : ℝ) + 1) * (1 - q) ≤ (m - k : ℝ) * q ↔
        (k : ℝ) + 1 ≤ l + q := by constructor <;> intro h <;> nlinarith
    rw [hkl]
    constructor
    · intro h
      by_contra! hkl'
      have h' : (l : ℝ) ≤ k := by exact_mod_cast hkl'
      linarith
    · intro h
      have h' : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
      linarith
  have hmode (k : ℕ) (hk : k ≤ m) : binomialMass m q k ≤ binomialMass m q l := by
    rcases le_total k l with h | h
    · have hleft (a : ℕ) (ha : k ≤ a) : a ≤ l →
          binomialMass m q k ≤ binomialMass m q a := by
        induction a, ha using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ a ha ih =>
          intro hal
          exact (ih (by omega)).trans ((hadj (by omega)).mpr (by omega))
      exact hleft l h le_rfl
    · induction k, h using Nat.le_induction with
      | base => exact le_rfl
      | succ k h ih =>
        exact (le_of_not_ge (fun hh => (not_lt_of_ge h) ((hadj (by omega)).mp hh))).trans
          (ih (by omega))
  calc
    1 = ∑ k ∈ Finset.range (m + 1), binomialMass m q k := hsum.symm
    _ ≤ ∑ _ ∈ Finset.range (m + 1), binomialMass m q l :=
      Finset.sum_le_sum fun k hk => hmode k (by simpa using hk)
    _ = _ := by simp [q]

private theorem recordWeight_lower {q : ℝ} (_hq : 0 ≤ q) (hq' : q ≤ 1) (counts : ℕ × ℕ) :
    Real.exp (q * counts.1 / 2 - counts.2) ≤ recordWeight q counts := by
  have hb : 0 < 1 - q / 2 := by linarith
  have hbase : Real.exp (q / 2) ≤ (1 - q / 2)⁻¹ := by
    have h := Real.add_one_le_exp (-(q / 2))
    rw [le_inv_comm₀ (Real.exp_pos _) hb, ← Real.exp_neg]
    linarith
  have hhalf : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp 1]
  rw [recordWeight, show q * (counts.1 : ℝ) / 2 - counts.2 =
    (counts.1 : ℝ) * (q / 2) + (counts.2 : ℝ) * (-1) by ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hbase _)
    (pow_le_pow_left₀ (Real.exp_pos _).le hhalf _) (by positivity) (by positivity)

private noncomputable def badPatterns (m l : ℕ) (ds es : List ℕ) (k : ℕ) (r s : ℝ) :
    Finset (List Bool) :=
  (branchPatterns m).filter fun w => w.count true = l ∧
    r ≤ (recordCounts 0 ((decodeBranches w ds es).take k)).1 ∧
    (recordCounts 0 ((decodeBranches w ds es).take k)).2 ≤ s

private theorem bad_pattern_card_le {m l : ℕ} (hl : 0 < l) (hlm : l < m)
    (ds es : List ℕ) (k : ℕ) (r s : ℝ) :
    let q := (l : ℝ) / m
    ((badPatterns m l ds es k r s).card : ℝ) ≤
      (m.choose l : ℝ) * ((m + 1 : ℝ) * Real.exp (s - q * r / 2)) := by
  classical
  intro q
  let w₀ := q ^ l * (1 - q) ^ (m - l)
  have hm : (0 : ℝ) < m := by exact_mod_cast hl.trans hlm
  have hq : 0 < q := by positivity
  have hq' : q < 1 := (div_lt_one hm).mpr (by exact_mod_cast hlm)
  have hw₀ : 0 < w₀ := by dsimp [w₀]; positivity
  let f := fun w => patternWeight q w * recordWeight q (recordCounts 0 ((decodeBranches w ds es).take k))
  let B := badPatterns m l ds es k r s
  change (B.card : ℝ) ≤ _
  have hbound : (B.card : ℝ) * (w₀ * Real.exp (q * r / 2 - s)) ≤ 1 := calc
    _ = ∑ _ ∈ B, w₀ * Real.exp (q * r / 2 - s) := by simp
    _ ≤ ∑ w ∈ B, f w := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨hw, hc, hr, hs⟩ := Finset.mem_filter.mp hw
      have hwlen := mem_branchPatterns.mp hw
      dsimp [f]
      rw [patternWeight_eq, hc, hwlen]
      have hex : Real.exp (q * r / 2 - s) ≤ Real.exp
          (q * (recordCounts 0 ((decodeBranches w ds es).take k)).1 / 2 -
            (recordCounts 0 ((decodeBranches w ds es).take k)).2) := by
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left hr hq.le]
      exact mul_le_mul_of_nonneg_left (hex.trans (recordWeight_lower hq.le hq'.le _)) hw₀.le
    _ ≤ ∑ w ∈ branchPatterns m, f w := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro w _ _
      exact mul_nonneg (patternWeight_nonneg hq.le hq'.le w) (by
        unfold recordWeight
        have : 0 < 1 - q / 2 := by linarith
        positivity)
    _ ≤ 1 := sum_weighted_records hq.le hq'.le m k 0 ds es
  have hmass : 1 ≤ ((m + 1 : ℝ) * (m.choose l : ℝ)) * w₀ := by
    simpa [binomialMass, q, w₀, mul_assoc] using empirical_binomialMass_lower hl hlm
  have he : Real.exp (s - q * r / 2) * Real.exp (q * r / 2 - s) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  apply (mul_le_mul_iff_left₀ (show 0 < w₀ * Real.exp (q * r / 2 - s) by positivity)).mp
  calc
    _ ≤ 1 := hbound
    _ ≤ _ := by
      convert hmass using 1
      rw [show (m.choose l : ℝ) * ((m + 1 : ℝ) * Real.exp (s - q * r / 2)) *
        (w₀ * Real.exp (q * r / 2 - s)) =
        ((m + 1 : ℝ) * (m.choose l : ℝ)) * w₀ *
          (Real.exp (s - q * r / 2) * Real.exp (q * r / 2 - s)) by ring, he, mul_one]

private theorem prefixWalk_succ (t : PlaneTree) (j : ℕ) (hj : j < t.size) :
    t.lukasiewicz (j + 1) = t.lukasiewicz j +
      ((t.degrees[j]'(by simpa using hj) : ℕ) : ℤ) - 1 := by
  have hj' : j < t.increments.length := by simpa using hj
  rw [PlaneTree.lukasiewicz, PlaneTree.lukasiewicz, List.take_succ_eq_append_getElem hj',
    List.sum_append]
  simp [PlaneTree.increments]
  ring

private noncomputable def weakRecordsBetween (t : PlaneTree) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range i).filter fun l =>
    ∀ k, l < k → k ≤ i → t.lukasiewicz (l + 1) ≤ t.lukasiewicz k

private noncomputable def strictRecordsBetween (t : PlaneTree) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range i).filter fun l =>
    ∀ k, l < k → k ≤ i → t.lukasiewicz l < t.lukasiewicz k

private theorem counts_reverse_prefix (t : PlaneTree) {i j gap : ℕ} (hi : i ≤ t.size)
    (hj : j ≤ i)
    (hmin : ∀ l, j ≤ l → l ≤ i → t.lukasiewicz j - gap ≤ t.lukasiewicz l)
    (hatt : ∃ l, j ≤ l ∧ l ≤ i ∧ t.lukasiewicz j - gap = t.lukasiewicz l) :
    recordCounts gap ((t.degrees.take j).reverse) =
      ((weakRecordsBetween t i).filter (· < j) |>.card,
        (strictRecordsBetween t i).filter (· < j) |>.card) := by
  classical
  induction j generalizing gap with
  | zero => simp [recordCounts]
  | succ j ih =>
    let d := t.degrees[j]'(by simp; omega)
    have hstep : t.lukasiewicz (j + 1) = t.lukasiewicz j + (d : ℤ) - 1 :=
      prefixWalk_succ t j (by omega)
    let M := t.lukasiewicz (j + 1) - (gap : ℤ)
    let g := gap + 1 - d
    have hgap : t.lukasiewicz j - (g : ℤ) = min M (t.lukasiewicz j) := by
      dsimp only [M, g]
      rw [hstep, min_def]
      split <;> omega
    obtain ⟨l, hlj, hli, hl⟩ := hatt
    have hmin' (a : ℕ) (ha : j ≤ a) (hai : a ≤ i) :
        t.lukasiewicz j - (g : ℤ) ≤ t.lukasiewicz a := by
      rw [hgap]
      rcases eq_or_lt_of_le ha with rfl | ha
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hmin a ha hai)
    have hatt' : ∃ a, j ≤ a ∧ a ≤ i ∧ t.lukasiewicz j - (g : ℤ) = t.lukasiewicz a := by
      rw [hgap]
      by_cases hm : M ≤ t.lukasiewicz j
      · exact ⟨l, by omega, hli, (min_eq_left hm).trans hl⟩
      · exact ⟨j, le_rfl, by omega, min_eq_right (le_of_not_ge hm)⟩
    have hw : j ∈ weakRecordsBetween t i ↔ gap = 0 := by
      simp only [weakRecordsBetween, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h⟩
        have hle := h l (by omega) hli
        rw [← hl] at hle
        omega
      · intro hg
        exact ⟨by omega, fun a ha hai => by simpa [hg] using hmin a ha hai⟩
    have hs : j ∈ strictRecordsBetween t i ↔ gap + 1 < d := by
      simp only [strictRecordsBetween, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h⟩
        have hlt := h l (by omega) hli
        rw [← hl, hstep] at hlt
        omega
      · intro hd
        refine ⟨by omega, fun a ha hai => ?_⟩
        have hle := hmin a ha hai
        rw [hstep] at hle
        omega
    have hcard (S : Finset ℕ) :
        (S.filter (· < j + 1)).card = (S.filter (· < j)).card + if j ∈ S then 1 else 0 := by
      by_cases h : j ∈ S
      · have he : S.filter (· < j + 1) = insert j (S.filter (· < j)) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨ha, haj⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ haj) with hh | hh
            · exact Or.inr ⟨ha, hh⟩
            · exact Or.inl hh
          · rintro (rfl | ⟨ha, haj⟩)
            · exact ⟨h, Nat.lt_succ_self _⟩
            · exact ⟨ha, haj.trans (Nat.lt_succ_self _)⟩
        rw [he, Finset.card_insert_of_notMem]
        · simp [h]
        · simp
      · have he : S.filter (· < j + 1) = S.filter (· < j) := by
          ext a
          simp only [Finset.mem_filter]
          grind
        rw [he]
        simp [h]
    rw [List.take_succ_eq_append_getElem (show j < t.degrees.length by simp; omega),
      List.reverse_append, List.reverse_singleton, List.singleton_append, recordCounts]
    change ((recordCounts g (t.degrees.take j).reverse).1 + _,
      (recordCounts g (t.degrees.take j).reverse).2 + _) = _
    rw [ih (by omega) hmin' hatt', hcard, hcard]
    simp only [hw, hs, d]

private theorem counts_reverse (t : PlaneTree) (i : Fin t.size) :
    let b := recordCounts 0 ((t.degrees.take i.val).reverse)
    (weakAncestors t i).card ≤ b.1 + 1 ∧ b.2 = (strictAncestors t i).card := by
  classical
  intro b
  have he := counts_reverse_prefix t (i := i.val) i.isLt.le (j := i.val) (gap := 0) le_rfl
    (fun l hl hl' => by rw [le_antisymm hl' hl]; simp)
    ⟨i.val, le_rfl, le_rfl, by simp⟩
  have hweak : ((weakRecordsBetween t i.val).filter (· < i.val)) = weakRecordsBetween t i.val :=
    Finset.filter_true_of_mem fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  have hstrict : ((strictRecordsBetween t i.val).filter (· < i.val)) = strictAncestors t i := by
    exact Finset.filter_true_of_mem fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  change b = _ at he
  rw [hweak, hstrict] at he
  rw [he]
  refine ⟨?_, rfl⟩
  have hi : ((weakAncestors t i).erase 0).card ≤ (weakRecordsBetween t i.val).card := by
    apply Finset.card_le_card_of_injOn (fun a => a - 1)
    · intro a ha
      obtain ⟨ha0, ha⟩ := Finset.mem_erase.mp ha
      obtain ⟨hai, hp⟩ := Finset.mem_filter.mp ha
      have hai' := Finset.mem_range.mp hai
      change a - 1 ∈ weakRecordsBetween t i.val
      rw [weakRecordsBetween, Finset.mem_filter, Finset.mem_range]
      have ha' : a - 1 + 1 = a := by omega
      exact ⟨by omega, fun k hk hki => by rw [ha']; exact hp k (by omega) hki⟩
    · intro a ha c hc h
      have ha' := (Finset.mem_erase.mp ha).1
      have hc' := (Finset.mem_erase.mp hc).1
      change a - 1 = c - 1 at h
      omega
  by_cases h : 0 ∈ weakAncestors t i
  · have := Finset.card_erase_add_one h
    omega
  · simpa only [Finset.erase_eq_of_notMem h] using hi.trans (Nat.le_succ _)

private theorem strictAncestors_card_lt_of_small_range (t : PlaneTree) (i : Fin t.size)
    {r : ℝ} (h : ∀ a ≤ t.size, ∀ b ≤ t.size, (t.lukasiewicz a : ℝ) - t.lukasiewicz b < r) :
    ((strictAncestors t i).card : ℝ) < r + 1 := by
  classical
  let W := (Finset.range (t.size + 1)).image t.lukasiewicz
  have hn : W.Nonempty := ⟨t.lukasiewicz 0, Finset.mem_image_of_mem _ (by simp)⟩
  let a := W.min' hn
  let b := W.max' hn
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp (Finset.min'_mem W hn)
  obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp (Finset.max'_mem W hn)
  have hlo : ∀ l ∈ strictAncestors t i, t.lukasiewicz l ∈ W := by
    intro l hl
    have := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have hc := card_strictAncestors_le (t := t) (i := i) (a := a) (b := b) (fun l hl => Finset.min'_le W _ (hlo l hl))
    (fun l hl => Finset.le_max' W _ (hlo l hl))
  have hab : a ≤ b := Finset.min'_le W _ (Finset.max'_mem W hn)
  have hc' : ((strictAncestors t i).card : ℤ) ≤ b + 1 - a := by omega
  have hc'' : ((strictAncestors t i).card : ℝ) ≤ (b : ℝ) + 1 - a := by exact_mod_cast hc'
  have hr := h k (by simpa using hk) j (by simpa using hj)
  change t.lukasiewicz j = a at hj'
  change t.lukasiewicz k = b at hk'
  rw [hj', hk'] at hr
  linarith

private def isBranch (a : ℕ) : Bool := decide (2 ≤ a)

private def branchPattern (w : List ℕ) : List Bool := w.map isBranch

private def branchSplit (w : List ℕ) : List ℕ × List ℕ :=
  (w.filter isBranch, w.filter fun a => !isBranch a)

private theorem decode_branchPattern (w : List ℕ) :
    decodeBranches (branchPattern w) (branchSplit w).1 (branchSplit w).2 = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : 2 ≤ a
    · have hflag : isBranch a = true := decide_eq_true h
      simpa only [branchPattern, branchSplit, List.map_cons, hflag, List.filter_cons_of_pos,
        List.filter_cons_of_neg, Bool.not_true, Bool.false_eq_true, not_false_eq_true,
        decodeBranches, List.headD_cons, List.tail_cons, max_eq_right h, List.cons.injEq, true_and] using ih
    · have hflag : isBranch a = false := decide_eq_false h
      have ha : a ≤ 1 := by omega
      simpa only [branchPattern, branchSplit, List.map_cons, hflag, List.filter_cons_of_pos,
        List.filter_cons_of_neg, Bool.not_false, Bool.false_eq_true, not_false_eq_true,
        decodeBranches, List.headD_cons, List.tail_cons, min_eq_right ha, List.cons.injEq, true_and] using ih

private theorem branchPattern_decode (w : List Bool) (ds es : List ℕ) :
    branchPattern (decodeBranches w ds es) = w := by
  induction w generalizing ds es with
  | nil => rfl
  | cons b w ih =>
    have hd : isBranch (max 2 (ds.headD 2)) = true := decide_eq_true (le_max_left _ _)
    have he : isBranch (min 1 (es.headD 1)) = false := decide_eq_false
      (by have := min_le_left 1 (es.headD 1); omega)
    simp only [branchPattern] at ih
    cases b <;> simp only [branchPattern, decodeBranches, List.map_cons, hd, he, ih]

private theorem branchSplit_decode (w : List Bool) (ds es : List ℕ)
    (hd : ∀ a ∈ ds, 2 ≤ a) (he : ∀ a ∈ es, a ≤ 1)
    (hds : ds.length = w.count true) (hes : es.length = w.count false) :
    branchSplit (decodeBranches w ds es) = (ds, es) := by
  induction w generalizing ds es with
  | nil =>
    have hd' : ds = [] := List.length_eq_zero_iff.mp (by simpa using hds)
    have he' : es = [] := List.length_eq_zero_iff.mp (by simpa using hes)
    subst ds
    subst es
    rfl
  | cons b w ih =>
    cases b with
    | true =>
      cases ds with
      | nil => simp at hds
      | cons a ds =>
        have ha := hd a List.mem_cons_self
        have hflag : isBranch a = true := decide_eq_true ha
        have hrest := ih ds es (fun b hb => hd b (List.mem_cons_of_mem _ hb)) he
          (by simpa using hds) (by simpa using hes)
        simp only [branchSplit] at hrest
        simp only [decodeBranches, List.headD_cons, List.tail_cons, max_eq_right ha, branchSplit,
          List.filter_cons, hflag, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        rw [(Prod.mk.inj hrest).1, (Prod.mk.inj hrest).2]
    | false =>
      cases es with
      | nil => simp at hes
      | cons a es =>
        have ha := he a List.mem_cons_self
        have hflag : isBranch a = false := decide_eq_false (by omega)
        have hrest := ih ds es hd (fun b hb => he b (List.mem_cons_of_mem _ hb))
          (by simpa using hds) (by simpa using hes)
        simp only [branchSplit] at hrest
        simp only [decodeBranches, List.headD_cons, List.tail_cons, min_eq_right ha, branchSplit,
          List.filter_cons, hflag, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
        rw [(Prod.mk.inj hrest).1, (Prod.mk.inj hrest).2]

private theorem count_branchPattern_true (w : List ℕ) :
    (branchPattern w).count true = (branchSplit w).1.length := by
  rw [branchPattern, List.count_eq_countP, List.countP_map]
  simpa [Function.comp_def, branchSplit] using
    (List.countP_eq_length_filter (l := w) (p := isBranch))

private theorem count_branchPattern_false (w : List ℕ) :
    (branchPattern w).count false = (branchSplit w).2.length := by
  rw [branchPattern, List.count_eq_countP, List.countP_map]
  simpa [Function.comp_def, branchSplit] using
    (List.countP_eq_length_filter (l := w) (p := fun a => !isBranch a))

private theorem counts_bool_add (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

private def degreeWords (x : List ℕ) : Finset (List ℕ) := x.permutations.toFinset

private theorem mem_degreeWords {x y : List ℕ} : y ∈ degreeWords x ↔ y.Perm x := by
  simp only [degreeWords, List.mem_toFinset, List.mem_permutations]

private theorem branchSplit_perm {x y : List ℕ} (h : x.Perm y) :
    (branchSplit x).1.Perm (branchSplit y).1 ∧ (branchSplit x).2.Perm (branchSplit y).2 :=
  ⟨h.filter _, h.filter _⟩

private theorem perm_of_branchSplit {x y : List ℕ}
    (h₁ : (branchSplit x).1.Perm (branchSplit y).1)
    (h₂ : (branchSplit x).2.Perm (branchSplit y).2) : x.Perm y :=
  (List.filter_append_perm isBranch x).symm.trans
    ((h₁.append h₂).trans (List.filter_append_perm isBranch y))

private def splitWords (x : List ℕ) : Finset (List ℕ × List ℕ) :=
  (degreeWords (branchSplit x).1) ×ˢ (degreeWords (branchSplit x).2)

private theorem mem_splitWords {x : List ℕ} {z : List ℕ × List ℕ} :
    z ∈ splitWords x ↔ z.1.Perm (branchSplit x).1 ∧ z.2.Perm (branchSplit x).2 := by
  simp only [splitWords, Finset.mem_product, mem_degreeWords]

private theorem branchSplit_mapsTo (x : List ℕ) :
    Set.MapsTo branchSplit (degreeWords x : Set (List ℕ)) (splitWords x) :=
  fun _ hw => mem_splitWords.mpr (branchSplit_perm (mem_degreeWords.mp hw))

private theorem decode_mapsTo_fiber {x : List ℕ} {z : List ℕ × List ℕ} (hz : z ∈ splitWords x)
    {w : List Bool} (hl : w.length = x.length)
    (hc : w.count true = (branchSplit x).1.length) :
    (decodeBranches w z.1 z.2).Perm x ∧ branchSplit (decodeBranches w z.1 z.2) = z := by
  obtain ⟨h₁, h₂⟩ := mem_splitWords.mp hz
  have hd (a : ℕ) (ha : a ∈ z.1) : 2 ≤ a :=
    of_decide_eq_true (List.mem_filter.mp (h₁.mem_iff.mp ha)).2
  have he (a : ℕ) (ha : a ∈ z.2) : a ≤ 1 := by
    have := (List.mem_filter.mp (h₂.mem_iff.mp ha)).2
    change (!isBranch a) = true at this
    simp [isBranch] at this
    omega
  have hf : z.2.length = w.count false := by
    have hs := counts_bool_add (branchPattern x)
    rw [count_branchPattern_true, count_branchPattern_false] at hs
    simp only [branchPattern, List.length_map] at hs
    have := counts_bool_add w
    have := h₂.length_eq
    omega
  have hsplit := branchSplit_decode w z.1 z.2 hd he (h₁.length_eq.trans hc.symm) hf
  change branchSplit (decodeBranches w z.1 z.2) = z at hsplit
  refine ⟨perm_of_branchSplit ?_ ?_, hsplit⟩
  · rw [hsplit]; exact h₁
  · rw [hsplit]; exact h₂

/- With the order inside each of the two degree classes fixed, the only
choices are the positions of the branching vertices. -/
private theorem card_branch_fiber {x : List ℕ} {z : List ℕ × List ℕ} (hz : z ∈ splitWords x) :
    ((degreeWords x).filter fun w => branchSplit w = z).card =
      x.length.choose (branchSplit x).1.length := by
  let P := (branchPatterns x.length).filter fun w => w.count true = (branchSplit x).1.length
  have himage : ((degreeWords x).filter fun w => branchSplit w = z) =
      P.image (fun v => decodeBranches v z.1 z.2) := by
    ext w
    simp only [Finset.mem_filter, mem_degreeWords, Finset.mem_image, P, mem_branchPatterns]
    constructor
    · rintro ⟨hp, hpos⟩
      exact ⟨branchPattern w, ⟨by simpa [branchPattern] using hp.length_eq,
        by simpa only [count_branchPattern_true] using (branchSplit_perm hp).1.length_eq⟩, by
        rw [← hpos, decode_branchPattern]⟩
    · rintro ⟨v, ⟨hv, hc⟩, rfl⟩
      exact decode_mapsTo_fiber hz hv hc
  rw [himage, Finset.card_image_of_injective]
  · exact card_patterns_count _ _
  · intro a b hab
    simpa only [branchPattern_decode] using congrArg branchPattern hab

private def badWord (k : ℕ) (r s : ℝ) (w : List ℕ) : Prop :=
  r ≤ (recordCounts 0 (w.take k)).1 ∧ (recordCounts 0 (w.take k)).2 ≤ s

private noncomputable instance (k : ℕ) (r s : ℝ) : DecidablePred (badWord k r s) :=
  Classical.decPred _

private theorem bad_degreeWords_card_le (x : List ℕ) (h0 : 0 < (branchSplit x).1.length)
    (h1 : (branchSplit x).1.length < x.length) (k : ℕ) (r s : ℝ) :
    let q := ((branchSplit x).1.length : ℝ) / x.length
    (((degreeWords x).filter (badWord k r s)).card : ℝ) ≤
      ((degreeWords x).card : ℝ) * ((x.length + 1 : ℝ) * Real.exp (s - q * r / 2)) := by
  classical
  intro q
  let D := degreeWords x
  let Z := splitWords x
  let E := D.filter (badWord k r s)
  let bound := (x.length + 1 : ℝ) * Real.exp (s - q * r / 2)
  have hc : D.card = Z.card * x.length.choose (branchSplit x).1.length := by
    rw [Finset.card_eq_sum_card_fiberwise (branchSplit_mapsTo x)]
    exact Finset.sum_const_nat fun z hz => card_branch_fiber hz
  change (E.card : ℝ) ≤ (D.card : ℝ) * bound
  have hm : Set.MapsTo branchSplit (E : Set (List ℕ)) Z :=
    fun w hw => branchSplit_mapsTo x (Finset.mem_filter.mp hw).1
  rw [Finset.card_eq_sum_card_fiberwise hm, hc, Nat.cast_sum, Nat.cast_mul]
  calc
    _ ≤ ∑ _ ∈ Z, (x.length.choose (branchSplit x).1.length : ℝ) * bound := by
      apply Finset.sum_le_sum
      intro z _
      let B := badPatterns x.length (branchSplit x).1.length z.1 z.2 k r s
      have hi : ((E.filter fun w => branchSplit w = z).card : ℝ) ≤ B.card := by
        exact_mod_cast (Finset.card_le_card_of_injOn branchPattern (by
          intro w hw
          obtain ⟨hw, hz⟩ := Finset.mem_filter.mp hw
          obtain ⟨hw, hb⟩ := Finset.mem_filter.mp hw
          have hp := mem_degreeWords.mp hw
          change branchPattern w ∈ B
          refine Finset.mem_filter.mpr ⟨mem_branchPatterns.mpr ?_, ?_, ?_⟩
          · simpa [branchPattern] using hp.length_eq
          · simpa only [count_branchPattern_true] using (branchSplit_perm hp).1.length_eq
          · rwa [← hz, decode_branchPattern]) (by
          intro w hw v hv he
          have hw' := (Finset.mem_filter.mp hw).2
          have hv' := (Finset.mem_filter.mp hv).2
          rw [← decode_branchPattern w, ← decode_branchPattern v, hw', hv', he]))
      exact hi.trans (bad_pattern_card_le h0 h1 z.1 z.2 k r s)
    _ = _ := by simp [mul_assoc]

private theorem take_reverse_rotate (t : PlaneTree) (i : Fin t.size) :
    ((t.degrees.rotate i.val).reverse.take i.val) = (t.degrees.take i.val).reverse := by
  have hi : i.val ≤ t.degrees.length := by simp [i.isLt.le]
  rw [List.rotate_eq_drop_append_take hi, List.reverse_append, List.take_append_of_le_length,
    List.take_of_length_le]
  all_goals simp

private theorem degrees_injective : Function.Injective PlaneTree.degrees := by
  intro t u h
  apply PlaneTree.increments_injective
  simp only [PlaneTree.increments, h]

private def degreeShapes (t : PlaneTree) : Set PlaneTree := {u | u.degrees.Perm t.degrees}

private theorem finite_degreeShapes (t : PlaneTree) : (degreeShapes t).Finite :=
  ((degreeWords t.degrees).finite_toSet.preimage degrees_injective.injOn).subset
    (fun _ hu => mem_degreeWords.mpr hu)

private noncomputable def degreeRotationEquiv (t : PlaneTree) :
    (degreeShapes t × Fin t.size) ≃ {w // w ∈ degreeWords t.degrees} := by
  let f : degreeShapes t × Fin t.size → {w // w ∈ degreeWords t.degrees} := fun a =>
    ⟨a.1.1.degrees.rotate a.2, mem_degreeWords.mpr ((List.rotate_perm _ _).trans a.1.2)⟩
  let g : degreeShapes t → {u : PlaneTree // u.size = t.size} := fun u =>
    ⟨u.1, by simpa using u.2.length_eq⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have he := congrArg Subtype.val hab
    change a.1.1.degrees.rotate a.2 = b.1.1.degrees.rotate b.2 at he
    have h : PlaneTree.shiftMap t.size (g a.1, a.2) =
        PlaneTree.shiftMap t.size (g b.1, b.2) := by
      apply Subtype.ext
      simpa only [PlaneTree.shiftMap, g, PlaneTree.increments, List.map_rotate] using
        congrArg (List.map fun d : ℕ => (d : ℤ) - 1) he
    have hh := PlaneTree.shiftMap_injective _ h
    exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) hh)) (congrArg (fun z : {u : PlaneTree // u.size = t.size} × Fin t.size => z.2) hh)
  · intro w
    have hw := mem_degreeWords.mp w.2
    let y := w.1.map fun d : ℕ => (d : ℤ) - 1
    have hy : y ∈ bridgeWords t.size := by
      have hp := hw.map (fun d : ℕ => (d : ℤ) - 1)
      change y.Perm t.increments at hp
      refine ⟨hp.length_eq.trans t.length_increments, ?_, hp.sum_eq.trans t.sum_increments⟩
      intro a ha
      exact t.neg_one_le_increment (hp.mem_iff.mp ha)
    obtain ⟨⟨⟨u, _⟩, j⟩, h⟩ := PlaneTree.shiftMap_surjective _ ⟨y, hy⟩
    have he := congrArg Subtype.val h
    change u.increments.rotate j = y at he
    have hinj : Function.Injective (fun d : ℕ => (d : ℤ) - 1) := by
      intro a b hab
      dsimp at hab
      omega
    have hdeg : u.degrees.rotate j = w.1 := by
      apply List.map_injective_iff.mpr hinj
      simpa only [PlaneTree.increments, y, List.map_rotate] using he
    have hp : u ∈ degreeShapes t := (List.rotate_perm _ _).symm.trans (hdeg ▸ hw)
    exact ⟨(⟨u, hp⟩, j), Subtype.ext hdeg⟩

private theorem card_degreeWords_eq (t : PlaneTree) :
    (degreeWords t.degrees).card = (degreeShapes t).ncard * t.size := by
  simpa only [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq, Fintype.card_fin] using
    (Nat.card_congr (degreeRotationEquiv t)).symm

private theorem rootDegree_mem (t : PlaneTree) : t.rootDegree ∈ t.degrees := by
  cases t with
  | node ts => simp

private theorem rootDegree_le_size (t : PlaneTree) : t.rootDegree ≤ t.size := by
  have h := List.le_sum_of_mem (rootDegree_mem t)
  have hs := t.sum_degrees_add_one
  omega

private def hasBadRecords (r s : ℝ) (u : PlaneTree) : Prop :=
  ∃ k < u.size, badWord k r s (u.degrees.rotate k).reverse

private theorem badShapes_count (t : PlaneTree)
    (h0 : 0 < (branchSplit t.degrees).1.length)
    (h1 : (branchSplit t.degrees).1.length < t.size) (r s : ℝ) :
    let q := ((branchSplit t.degrees).1.length : ℝ) / t.size
    ((degreeShapes t ∩ {u | hasBadRecords r s u}).ncard : ℝ) ≤
      ((degreeShapes t).ncard : ℝ) * ((t.size : ℝ) ^ 2 *
        ((t.size + 1 : ℝ) * Real.exp (s - q * r / 2))) := by
  classical
  intro q
  let T := (finite_degreeShapes t).toFinset
  let D := degreeWords t.degrees
  let U := fun k : ℕ => T.filter fun u => badWord k r s (u.degrees.rotate k).reverse
  have hc : ((degreeShapes t ∩ {u | hasBadRecords r s u}).ncard : ℝ) ≤
      ∑ k ∈ Finset.range t.size, ((U k).card : ℝ) := by
    norm_cast
    refine (Set.ncard_le_ncard (t := (↑((Finset.range t.size).biUnion U) : Set PlaneTree))
      ?_ (Finset.finite_toSet _)).trans ?_
    · intro u hu
      obtain ⟨hu, k, hk, hb⟩ := hu
      have hs : u.size = t.size := by
        have := (show u.degrees.Perm t.degrees from hu).length_eq
        simpa using this
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (hs ▸ hk),
        Finset.mem_filter.mpr ⟨(finite_degreeShapes t).mem_toFinset.mpr hu, hb⟩⟩
    · rw [Set.ncard_coe_finset]
      exact Finset.card_biUnion_le
  have hk (k : ℕ) : ((U k).card : ℝ) ≤
      (D.card : ℝ) * ((t.size + 1 : ℝ) * Real.exp (s - q * r / 2)) := by
    have hu : (U k).card ≤ (D.filter (badWord k r s)).card := by
      apply Finset.card_le_card_of_injOn (fun u : PlaneTree => (u.degrees.rotate k).reverse)
      · intro u hu
        obtain ⟨ht, hb⟩ := Finset.mem_filter.mp hu
        have hp : u.degrees.Perm t.degrees := (finite_degreeShapes t).mem_toFinset.mp ht
        exact Finset.mem_filter.mpr ⟨mem_degreeWords.mpr
          ((List.reverse_perm _).trans ((List.rotate_perm _ _).trans hp)), hb⟩
      · intro u _ v _ h
        exact degrees_injective (List.rotate_injective k (List.reverse_injective h))
    exact (by exact_mod_cast hu : ((U k).card : ℝ) ≤ (D.filter (badWord k r s)).card).trans
      (by simpa only [PlaneTree.length_degrees] using
        bad_degreeWords_card_le t.degrees h0 (by simpa using h1) k r s)
  refine hc.trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  dsimp only [D]
  rw [card_degreeWords_eq, Nat.cast_mul]
  ring_nf
  exact le_rfl

private theorem degreeShapes_nonempty (t : PlaneTree) : (degreeShapes t).Nonempty :=
  ⟨t, List.Perm.refl _⟩

private theorem shape_measure_le (t : PlaneTree) {d : ℕ →₀ ℕ} {n : ℕ}
    (ht : t.size = n) (hd : ∀ i, t.degrees.count i = d i) (E : Set PlaneTree)
    {K : ℝ} (hK : ∀ u ∈ degreeShapes t, (u.rootDegree : ℝ) + 1 ≤ K) :
    (uniformOn (prescribedDegrees d n)).real (treeShape ⁻¹' E) ≤
      K * ((degreeShapes t ∩ E).ncard : ℝ) / ((degreeShapes t).ncard : ℝ) := by
  classical
  let S := (Set.toFinite (prescribedDegrees d n)).toFinset
  let T := (finite_degreeShapes t).toFinset
  let A := S.filter fun θ => treeShape θ ∈ E
  let TE := T.filter fun u => u ∈ E
  let P := d.prod fun i m => (i + 1) ^ m
  have hP : (0 : ℝ) < P := by
    exact_mod_cast (Finset.prod_pos (fun i (_ : i ∈ d.support) => pow_pos (Nat.succ_pos i) (d i)))
  have hmem (θ : NoncrossingTree n) : θ ∈ S ↔ treeShape θ ∈ T := by
    change θ ∈ S ↔ treeShape θ ∈ (finite_degreeShapes t).toFinset
    rw [(Set.toFinite (prescribedDegrees d n)).mem_toFinset,
      (finite_degreeShapes t).mem_toFinset]
    change (∀ i, (treeShape θ).degrees.count i = d i) ↔ _
    change _ ↔ (treeShape θ).degrees.Perm t.degrees
    rw [List.perm_iff_count]
    simp only [hd]
  have hcard (u : PlaneTree) (hu : u ∈ T) :
      (((S.filter fun θ => treeShape θ = u).card : ℝ) * ((u.rootDegree : ℝ) + 1)) = P := by
    have hp : u.degrees.Perm t.degrees := (finite_degreeShapes t).mem_toFinset.mp hu
    have hs : u.size = n := by
      have := hp.length_eq
      simpa only [PlaneTree.length_degrees, ht] using this
    have he : (↑(S.filter fun θ => treeShape θ = u) : Set (NoncrossingTree n)) =
        {θ | treeShape θ = u} := by
      ext θ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨(hmem θ).mpr (h.symm ▸ hu), h⟩⟩
    have hc := PrescribedDegrees.card_shapeFiber_mul_root hs (fun j => (hp.count_eq j).trans (hd j))
    change Nat.card (↑({θ : NoncrossingTree n | treeShape θ = u}) : Type) * (u.rootDegree + 1) = P at hc
    rw [Nat.card_coe_set_eq, ← he, Set.ncard_coe_finset] at hc
    exact_mod_cast hc
  have hsumS : (S.card : ℝ) = ∑ u ∈ T, ((S.filter fun θ => treeShape θ = u).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun θ hθ => (hmem θ).mp hθ))
  have hsumA : (A.card : ℝ) = ∑ u ∈ TE, ((S.filter fun θ => treeShape θ = u).card : ℝ) := by
    have hm : Set.MapsTo treeShape (A : Set (NoncrossingTree n)) TE := by
      intro θ hθ
      obtain ⟨hθ, he⟩ := Finset.mem_filter.mp hθ
      exact Finset.mem_filter.mpr ⟨(hmem θ).mp hθ, he⟩
    rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro u hu
    congr 2
    ext θ
    have he := (Finset.mem_filter.mp hu).2
    simp only [A, Finset.mem_filter]
    exact ⟨fun ⟨⟨hs, _⟩, h⟩ => ⟨hs, h⟩, fun ⟨hs, h⟩ => ⟨⟨hs, h.symm ▸ he⟩, h⟩⟩
  have hS : (T.card : ℝ) * P ≤ K * S.card := by
    rw [hsumS, Finset.mul_sum, show (T.card : ℝ) * P = ∑ _ ∈ T, (P : ℝ) by simp]
    apply Finset.sum_le_sum
    intro u hu
    rw [← hcard u hu, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK u ((finite_degreeShapes t).mem_toFinset.mp hu)) (by positivity)
  have hA : (A.card : ℝ) ≤ TE.card * P := by
    rw [hsumA, show (TE.card : ℝ) * P = ∑ _ ∈ TE, (P : ℝ) by simp]
    apply Finset.sum_le_sum
    intro u hu
    rw [← hcard u (Finset.mem_filter.mp hu).1]
    exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) u.rootDegree])
  have hT : (0 : ℝ) < T.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨t,
      (finite_degreeShapes t).mem_toFinset.mpr (List.Perm.refl _)⟩
  have hSpos : (0 : ℝ) < S.card := by
    by_contra! h
    have hz : (S.card : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hz, mul_zero] at hS
    exact (not_le_of_gt (mul_pos hT hP)) hS
  have hKS : (0 : ℝ) ≤ TE.card := by positivity
  have hmain : (A.card : ℝ) / S.card ≤ K * TE.card / T.card := by
    rw [div_le_div_iff₀ hSpos hT]
    calc
      _ ≤ ((TE.card : ℝ) * P) * T.card := mul_le_mul_of_nonneg_right hA hT.le
      _ = (TE.card : ℝ) * (T.card * P) := by ring
      _ ≤ (TE.card : ℝ) * (K * S.card) := mul_le_mul_of_nonneg_left hS hKS
      _ = _ := by ring
  have hreal : (uniformOn (prescribedDegrees d n)).real (treeShape ⁻¹' E) =
      (A.card : ℝ) / S.card := by
    let B := (Set.toFinite (treeShape ⁻¹' E : Set (NoncrossingTree n))).toFinset
    have hB : S ∩ B = A := by
      ext θ
      simp only [B, A, Finset.mem_inter, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage]
    have hSS : (↑S : Set (NoncrossingTree n)) = prescribedDegrees d n := Set.Finite.coe_toFinset _
    have hBB : (↑B : Set (NoncrossingTree n)) = treeShape ⁻¹' E := Set.Finite.coe_toFinset _
    rw [← hSS, ← hBB, measureReal_def, uniformOn_apply_finset, hB, ENNReal.toReal_div]
    simp
  have hTE : (↑TE : Set PlaneTree) = degreeShapes t ∩ E := by
    ext u
    simp [TE, T]
  rw [hreal, ← hTE, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ (finite_degreeShapes t)]
  exact hmain

private theorem sq_degree_sum_eq (t : PlaneTree) {d : ℕ →₀ ℕ}
    (hd : ∀ i, t.degrees.count i = d i) :
    (t.degrees.map fun i : ℕ => (i : ℝ) ^ 2).sum = d.sum fun i m => (i : ℝ) ^ 2 * m := by
  have hs : t.degrees.toFinset = d.support := by
    ext i
    simp only [List.mem_toFinset, Finsupp.mem_support_iff, ← hd, Ne, List.count_eq_zero, not_not]
  rw [Finset.sum_list_map_count, Finsupp.sum, hs]
  simp only [hd, nsmul_eq_mul, mul_comm]

private theorem branch_excess_eq (w : List ℕ) :
    ((w.filter isBranch).map fun a : ℕ => ((a : ℝ) - 1)).sum =
      (w.sum : ℝ) + w.count 0 - w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases a with
    | zero => simp [isBranch, ih]; ring
    | succ a =>
      cases a with
      | zero => simp [isBranch, ih]; ring
      | succ a => simp [isBranch, ih]; ring

private theorem branch_count_estimate (t : PlaneTree) {d : ℕ →₀ ℕ} {C η : ℝ}
    (hd : ∀ i, t.degrees.count i = d i)
    (hC : d.sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C * t.size) (hη : 0 < η) :
    (d 0 : ℝ) - 1 ≤ η * (C * t.size) + (1 / η) * (branchSplit t.degrees).1.length := by
  have hp (w : List ℕ) :
      ((w.filter isBranch).map fun a : ℕ => (a : ℝ) - 1).sum ≤
        η * (w.map fun a : ℕ => (a : ℝ) ^ 2).sum + (1 / η) * (w.filter isBranch).length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      by_cases ha : 2 ≤ a
      · have hb : (a : ℝ) ≤ η * (a : ℝ) ^ 2 + 1 / η := by
          have hηi : η * (1 / η) = 1 := by field_simp
          have hsq := sq_nonneg (η * (a : ℝ) - 1)
          have hnon : 0 ≤ η * (a : ℝ) := by positivity
          apply (mul_le_mul_iff_right₀ hη).mp
          nlinarith
        have hflag : isBranch a = true := decide_eq_true ha
        simp only [List.filter_cons_of_pos hflag, List.map_cons, List.sum_cons, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        linarith
      · have hflag : isBranch a = false := decide_eq_false ha
        simp only [List.filter_cons_of_neg (show ¬ (isBranch a : Prop) by simp [hflag]), List.map_cons, List.sum_cons]
        nlinarith [mul_nonneg hη.le (sq_nonneg (a : ℝ))]
  have hh := hp t.degrees
  rw [branch_excess_eq, hd, PlaneTree.length_degrees, sq_degree_sum_eq t hd] at hh
  have hsize : (t.degrees.sum : ℝ) + 1 = t.size := by exact_mod_cast t.sum_degrees_add_one
  have h := mul_le_mul_of_nonneg_left hC hη.le
  change _ ≤ _ + (1 / η) * ((t.degrees.filter isBranch).length : ℝ)
  linarith

private theorem branch_count_lt (t : PlaneTree) :
    (branchSplit t.degrees).1.length < t.size := by
  rw [← t.length_degrees]
  apply lt_of_le_of_ne (List.length_filter_le _ _)
  intro h
  have h' := List.length_filter_eq_length_iff.mp h
  have hs (w : List ℕ) (hw : ∀ a ∈ w, isBranch a) : 2 * w.length ≤ w.sum := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have ha := of_decide_eq_true (hw a List.mem_cons_self)
      have := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      simp only [List.length_cons, List.sum_cons]
      omega
  have hsum := hs _ h'
  rw [t.length_degrees] at hsum
  have := t.sum_degrees_add_one
  omega

private def hasLargeRange (n : ℕ) (c : ℝ) (u : PlaneTree) : Prop :=
  ∃ i ≤ n, ∃ j ≤ n, c * n ≤ (u.lukasiewicz i : ℝ) - u.lukasiewicz j

private theorem height_event_subset (n : ℕ) {ε c : ℝ} :
    {θ : NoncrossingTree n | ε < ((treeShape θ).treeHeight : ℝ) / n} ⊆
      {θ | hasLargeRange n c (treeShape θ)} ∪
        {θ | hasBadRecords (ε * n - 1) (c * n + 1) (treeShape θ)} := by
  intro θ hθ
  let t := treeShape θ
  have hn := size_pos θ
  have ht : t.size = n := size_shape hn θ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change ε < (t.treeHeight : ℝ) / n at hθ
  have hh := (lt_div_iff₀ hn').mp hθ
  by_cases hr : hasLargeRange n c t
  · exact Or.inl hr
  · right
    obtain ⟨i, hi⟩ := exists_vertex_card_weakAncestors t
    refine ⟨i.val, i.isLt, ?_⟩
    change badWord i.val _ _ (t.degrees.rotate i.val).reverse
    rw [badWord, take_reverse_rotate]
    have hcounts := counts_reverse t i
    have hc := strictAncestors_card_lt_of_small_range t i (r := c * n) (by
      intro j hj k hk
      exact lt_of_not_ge (fun h => hr ⟨j, ht ▸ hj, k, ht ▸ hk, h⟩))
    have hw : ((weakAncestors t i).card : ℝ) ≤
        (recordCounts 0 ((t.degrees.take i.val).reverse)).1 + 1 := by exact_mod_cast hcounts.1
    rw [hi] at hw
    exact ⟨by linarith, by rw [hcounts.2]; exact hc.le⟩

private theorem badRecords_measure_le (t : PlaneTree) {d : ℕ →₀ ℕ} {n : ℕ}
    (ht : t.size = n) (hd : ∀ i, t.degrees.count i = d i)
    (h0 : 0 < (branchSplit t.degrees).1.length) (h1 : (branchSplit t.degrees).1.length < n)
    (r s : ℝ) :
    let q := ((branchSplit t.degrees).1.length : ℝ) / n
    (uniformOn (prescribedDegrees d n)).real {θ | hasBadRecords r s (treeShape θ)} ≤
      (n : ℝ) ^ 2 * (n + 1) ^ 2 * Real.exp (s - q * r / 2) := by
  intro q
  have hK (u : PlaneTree) (hu : u ∈ degreeShapes t) : (u.rootDegree : ℝ) + 1 ≤ n + 1 := by
    have hp : u.degrees.Perm t.degrees := hu
    have hs : u.size = n := by simpa [ht] using hp.length_eq
    have hh : u.rootDegree ≤ n := (rootDegree_le_size u).trans hs.le
    exact add_le_add (show (u.rootDegree : ℝ) ≤ n by exact_mod_cast hh) le_rfl
  have htilt := shape_measure_le t ht hd {u | hasBadRecords r s u} hK
  have hc := badShapes_count t h0 (ht ▸ h1 : (branchSplit t.degrees).1.length < t.size) r s
  change _ ≤ _ at hc
  simp only [ht] at hc
  change _ ≤ ((degreeShapes t).ncard : ℝ) *
    ((n : ℝ) ^ 2 * ((n + 1 : ℝ) * Real.exp (s - q * r / 2))) at hc
  have hcard : (0 : ℝ) < (degreeShapes t).ncard := by
    exact_mod_cast (Set.ncard_pos (finite_degreeShapes t)).mpr (degreeShapes_nonempty t)
  refine htilt.trans ((div_le_iff₀ hcard).mpr ?_)
  calc
    _ ≤ (n + 1 : ℝ) * (((degreeShapes t).ncard : ℝ) *
        ((n : ℝ) ^ 2 * ((n + 1 : ℝ) * Real.exp (s - q * r / 2)))) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end PrescribedDegreesHeight

open PrescribedDegreesHeight

/-- Sublinear Łukasiewicz range implies sublinear height for prescribed-degree sampling. -/
theorem tendsto_height_prescribedDegrees_of_range (d : ℕ → ℕ →₀ ℕ) (N : ℕ → ℕ)
    (hsize : ∀ n, N n = (d n).sum fun _ m => m)
    (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m) (hN : Tendsto N atTop atTop)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : Tendsto (fun n => (d n 0 : ℝ) / N n) atTop (𝓝 p₀))
    {C : ℝ} (hC : ∀ n, (d n).sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C * N n)
    {ε : ℝ} (hε : 0 < ε)
    (hrange : ∀ c > 0, Tendsto (fun n => (uniformOn (prescribedDegrees (d n) (N n))).real
      {θ | ∃ i ≤ N n, ∃ j ≤ N n, c * N n ≤ (((treeShape θ).increments.take i).sum : ℝ) -
        ((treeShape θ).increments.take j).sum}) atTop (𝓝 0)) :
    Tendsto (fun n => (uniformOn (prescribedDegrees (d n) (N n))).real
      {θ | ε < ((treeShape θ).treeHeight : ℝ) / N n}) atTop (𝓝 0) := by
  let C' := max C 1
  let η := p₀ / (8 * C')
  let b := η * p₀ / 4
  let c := b * ε / 8
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη : 0 < η := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  let μ n := uniformOn (prescribedDegrees (d n) (N n))
  let R n : Set (NoncrossingTree (N n)) := {θ | hasLargeRange (N n) c (treeShape θ)}
  let A n : Set (NoncrossingTree (N n)) :=
    {θ | hasBadRecords (ε * N n - 1) (c * N n + 1) (treeShape θ)}
  have hrealN : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hR : Tendsto (fun n => (μ n).real (R n)) atTop (𝓝 0) := hrange c hc
  have hlim : Tendsto (fun n => 4 * Real.exp 2 * ((N n : ℝ) ^ 4 *
      Real.exp (-c * N n))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).comp hrealN
    simpa only [Function.comp_def, Real.rpow_ofNat, mul_zero] using
      h.const_mul (4 * Real.exp 2)
  have hbad : ∀ᶠ n in atTop, (μ n).real (A n) ≤
      4 * Real.exp 2 * ((N n : ℝ) ^ 4 * Real.exp (-c * N n)) := by
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hN
    filter_upwards [hp.eventually (Ioi_mem_nhds (show p₀ / 2 < p₀ by linarith)),
      hsmall.eventually_lt_const (show 0 < p₀ / 8 by positivity),
      hN.eventually_ge_atTop 1] with n hn0 hn1 hnsize
    obtain ⟨t, ht, hd⟩ := PrescribedDegrees.exists_planeTree (d n) (N n) (hsize n) (htree n)
    let L := (branchSplit t.degrees).1.length
    let x := (N n : ℝ)
    let q := (L : ℝ) / x
    have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hnsize
    have hx' : 0 < x := by positivity
    have hq₁ : q ≤ 1 := (div_le_one hx').mpr (by
      have hh := branch_count_lt t
      rw [ht] at hh
      dsimp [L, x]
      exact_mod_cast hh.le)
    have hq₂ : b ≤ q := by
      have hm : (d n).sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C' * t.size := by
        rw [ht]
        exact (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx'.le)
      have h := branch_count_estimate t hd (C := C') (η := η) hm hη
      rw [ht] at h
      change ((d n 0 : ℝ) - 1) ≤ η * (C' * x) + (1 / η) * L at h
      have hcη : η * C' = p₀ / 8 := by dsimp [η]; field_simp
      have hηi : η * (1 / η) = 1 := by field_simp
      have hl := (lt_div_iff₀ hx').mp (show p₀ / 2 < (d n 0 : ℝ) / x from hn0)
      have hinv := (div_lt_iff₀ hx').mp (show (1 : ℝ) / x < p₀ / 8 from hn1)
      apply (le_div_iff₀ hx').mpr
      dsimp only [b]
      nlinarith [mul_le_mul_of_nonneg_left h hη.le, mul_pos hη (sub_pos.mpr hl),
        mul_pos hη (sub_pos.mpr hinv), congrArg (· * x) hcη,
        congrArg (· * (L : ℝ)) hηi]
    have hL : 0 < L := by
      have := hb.trans_le hq₂
      exact_mod_cast (div_pos_iff_of_pos_right hx').mp this
    have h₁ : L < N n := ht ▸ branch_count_lt t
    have hM := badRecords_measure_le t ht hd hL h₁ (ε * N n - 1) (c * N n + 1)
    change (μ n).real (A n) ≤ x ^ 2 * (x + 1) ^ 2 *
      Real.exp ((c * x + 1) - q * (ε * x - 1) / 2) at hM
    have he : c * x + 1 - q * (ε * x - 1) / 2 ≤ 2 - c * x := by
      have h := mul_le_mul_of_nonneg_right hq₂ (mul_nonneg hε.le hx'.le)
      have hnon := mul_nonneg hb.le (mul_nonneg hε.le hx'.le)
      dsimp only [c]
      nlinarith
    have hpref : x ^ 2 * (x + 1) ^ 2 ≤ 4 * x ^ 4 := by
      calc
        _ ≤ x ^ 2 * (2 * x) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
        _ = _ := by ring
    exact hM.trans (calc
      _ ≤ (4 * x ^ 4) * Real.exp (2 - c * x) := mul_le_mul hpref
        (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
      _ = _ := by rw [sub_eq_add_neg, neg_mul, Real.exp_add]; ring)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    ?_ (by simpa only [add_zero] using hR.add hlim)
  filter_upwards [hbad] with n hn
  have hprob : IsProbabilityMeasure (μ n) := isProbabilityMeasure_uniformOn (Set.toFinite _)
    (PrescribedDegrees.prescribedDegrees_nonempty _ _ (hsize n) (htree n))
  have hsub := height_event_subset (N n) (ε := ε) (c := c)
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le (R n) (A n)).trans (add_le_add le_rfl hn))

namespace PrescribedDegreesHeight

private theorem count_ofFn_eq_card {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Fin m → α) (a : α) :
    (List.ofFn f).count a = Fintype.card {i // f i = a} := by
  let g (x : α) : ℕ := if x = a then 1 else 0
  have hc (w : List α) : w.count a = (w.map g).sum := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      by_cases h : x = a
      · subst x
        simp [g, ih, add_comm]
      · simp [g, h, ih]
  rw [hc, List.map_ofFn, List.sum_ofFn, Fintype.card_subtype, Finset.card_filter]
  rfl

private theorem ofFn_perm_exists {α : Type*} [DecidableEq α] {m : ℕ}
    (f g : Fin m → α) (h : (List.ofFn g).Perm (List.ofFn f)) :
    ∃ π : Equiv.Perm (Fin m), g = f ∘ π := by
  have hcard (a : α) : Fintype.card {i // g i = a} = Fintype.card {i // f i = a} :=
    (count_ofFn_eq_card g a).symm.trans ((h.count_eq a).trans (count_ofFn_eq_card f a))
  let e (a : α) := Fintype.equivOfCardEq (hcard a)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

private def wordRow (x : List ℕ) (π : Equiv.Perm (Fin x.length)) : List ℕ :=
  List.ofFn (x.get ∘ π)

private theorem wordRow_surj {x w : List ℕ} (hw : w.Perm x) :
    ∃ π, wordRow x π = w := by
  let g (i : Fin x.length) : ℕ := w.get (Fin.cast hw.length_eq.symm i)
  have he : List.ofFn g = w := by
    apply List.ext_getElem (by simp [hw.length_eq])
    intro j hj hj'
    simp [g]
  obtain ⟨π, hπ⟩ := ofFn_perm_exists x.get g (by simpa only [he, List.ofFn_get])
  exact ⟨π, by rw [wordRow, ← hπ, he]⟩

private theorem wordRow_perm (x : List ℕ) (π : Equiv.Perm (Fin x.length)) :
    (wordRow x π).Perm x := by
  simpa only [wordRow, List.ofFn_get] using π.ofFn_comp_perm x.get

/- Relabeling the input indices identifies the fibers over any two words
with the same degree counts. -/
private theorem card_wordRow_fiber {x u v : List ℕ} (hu : u.Perm x) (hv : v.Perm x) :
    ((Finset.univ : Finset (Equiv.Perm (Fin x.length))).filter (fun π => wordRow x π = u)).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin x.length))).filter (fun π => wordRow x π = v)).card := by
  obtain ⟨σ, hσ⟩ := wordRow_surj hu
  obtain ⟨τ, hτ⟩ := wordRow_surj hv
  let ρ := τ.trans σ.symm
  let e : Equiv.Perm (Equiv.Perm (Fin x.length)) :=
    ⟨fun π => ρ.trans π, fun π => ρ.symm.trans π,
      by intro π; ext j; simp, by intro π; ext j; simp⟩
  apply Finset.card_bijective e e.bijective
  intro π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hσ, ← hτ]
  have hcomp (π : Equiv.Perm (Fin x.length)) :
      wordRow x (ρ.trans π) = List.ofFn ((x.get ∘ π) ∘ ρ) := rfl
  change wordRow x π = wordRow x σ ↔ wordRow x (ρ.trans π) = wordRow x τ
  rw [hcomp]
  unfold wordRow
  constructor
  · intro h
    have hh := List.ofFn_injective h
    rw [hh]
    congr 1
    funext j
    simp [ρ]
  · intro h
    have hh := List.ofFn_injective h
    congr 1
    funext j
    have hj := congrFun hh (ρ.symm j)
    simpa [ρ, Function.comp_def] using hj

private theorem card_wordRow_preimage (x : List ℕ) (B : Finset (List ℕ))
    (hB : B ⊆ degreeWords x) :
    (((Finset.univ : Finset (Equiv.Perm (Fin x.length))).filter (fun π => wordRow x π ∈ B)).card : ℝ) /
        (x.length.factorial : ℝ) = (B.card : ℝ) / (degreeWords x).card := by
  classical
  let U := (Finset.univ : Finset (Equiv.Perm (Fin x.length)))
  let D := degreeWords x
  let V := U.filter fun π => wordRow x π ∈ B
  let M := (U.filter fun π => wordRow x π = x).card
  have hm : Set.MapsTo (wordRow x) (U : Set _) D := fun π _ => mem_degreeWords.mpr (wordRow_perm x π)
  have hU : U.card = D.card * M := by
    rw [Finset.card_eq_sum_card_fiberwise hm]
    exact Finset.sum_const_nat fun w hw => card_wordRow_fiber (mem_degreeWords.mp hw) (List.Perm.refl _)
  have hV : V.card = B.card * M := by
    have hmap : Set.MapsTo (wordRow x) (V : Set _) B := fun π hπ => (Finset.mem_filter.mp hπ).2
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_const_nat
    intro w hw
    have he : (V.filter fun π => wordRow x π = w) = U.filter fun π => wordRow x π = w := by
      ext π
      simp only [V, Finset.mem_filter]
      exact ⟨fun ⟨⟨hU, _⟩, h⟩ => ⟨hU, h⟩, fun ⟨hU, h⟩ => ⟨⟨hU, h ▸ hw⟩, h⟩⟩
    rw [he]
    exact card_wordRow_fiber (mem_degreeWords.mp (hB hw)) (List.Perm.refl _)
  have hfact : U.card = x.length.factorial := by simp [U, Fintype.card_perm]
  have hM : (0 : ℝ) < M := by
    have hs : 0 < U.card := hfact ▸ x.length.factorial_pos
    rw [hU] at hs
    exact_mod_cast (show 0 < M by by_contra! h; simp [show M = 0 by omega] at hs)
  change (V.card : ℝ) / _ = (B.card : ℝ) / D.card
  rw [← hfact, hU, hV, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hM.ne']

private def prefixSum (w : List ℤ) (i : ℕ) : ℤ := (w.take i).sum

private theorem abs_prefixSum_rotate_lt (w : List ℤ) {k : ℕ} (hk : k ≤ w.length)
    {r : ℝ} (h : ∀ i ≤ w.length, |(prefixSum w i : ℝ)| < r)
    (hs : w.sum = -1) (j : ℕ) (hj : j ≤ w.length) :
    |(prefixSum (w.rotate k) j : ℝ)| < 2 * r + 1 := by
  let m := w.length - k
  have hm : (w.drop k).length = m := List.length_drop
  rw [prefixSum, List.rotate_eq_drop_append_take hk]
  by_cases hjm : j ≤ m
  · rw [List.take_append_of_le_length (hm.symm ▸ hjm)]
    have he : prefixSum w (k + j) = prefixSum w k + ((w.drop k).take j).sum := by
      simp only [prefixSum, List.take_add, List.sum_append]
    have he' : (prefixSum w (k + j) : ℝ) = (prefixSum w k : ℝ) + (((w.drop k).take j).sum : ℝ) :=
      by exact_mod_cast he
    have h₁ := abs_lt.mp (h k hk)
    have h₂ := abs_lt.mp (h (k + j) (by omega))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [List.take_append, List.take_of_length_le (show (w.drop k).length ≤ j by omega),
      hm, List.take_take, Nat.min_eq_left (show j - m ≤ k by omega), List.sum_append]
    have hsum : prefixSum w k + (w.drop k).sum = -1 := by
      rw [prefixSum, ← List.sum_append, List.take_append_drop, hs]
    have hsum' : (prefixSum w k : ℝ) + ((w.drop k).sum : ℝ) = -1 := by exact_mod_cast hsum
    have h₁ := abs_lt.mp (h k hk)
    have h₂ := abs_lt.mp (h (j - m) (by omega))
    rw [Int.cast_add]
    change |((w.drop k).sum : ℝ) + (prefixSum w (j - m) : ℝ)| < _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private def wordIncrements (w : List ℕ) : List ℤ := w.map fun d : ℕ => (d : ℤ) - 1

private noncomputable def rangeWords (t : PlaneTree) (c : ℝ) : Finset (List ℕ) := by
  classical
  exact (degreeWords t.degrees).filter fun w =>
    ∃ j ≤ t.size, c * t.size / 8 ≤ |(prefixSum (wordIncrements w) j : ℝ)|

private theorem card_rangeShapes (t : PlaneTree) {c : ℝ} (hc : 4 ≤ c * t.size) :
    (degreeShapes t ∩ {u | hasLargeRange t.size c u}).ncard * t.size ≤
      (rangeWords t c).card := by
  classical
  let A := degreeShapes t ∩ {u | hasLargeRange t.size c u}
  let B := rangeWords t c
  have hm : Set.MapsTo (fun z : PlaneTree × Fin t.size => z.1.degrees.rotate z.2)
      (A ×ˢ (Set.univ : Set (Fin t.size))) B := by
    rintro ⟨u, k⟩ ⟨⟨hu, hR⟩, _⟩
    have hp : u.degrees.Perm t.degrees := hu
    have hus : u.size = t.size := by simpa using hp.length_eq
    change u.degrees.rotate k ∈ rangeWords t c
    rw [rangeWords, Finset.mem_filter]
    refine ⟨mem_degreeWords.mpr ((List.rotate_perm _ _).trans hp), ?_⟩
    by_contra! h
    obtain ⟨i, hi, j, hj, hR⟩ := hR
    let x := u.increments.rotate k
    have hx : x.length = t.size := by simp [x, hus]
    have hxu : x.rotate (t.size - k.val) = u.increments := by
      rw [List.rotate_rotate, Nat.add_sub_of_le k.isLt.le, ← hus, ← u.length_increments,
        List.rotate_length]
    have h₀ : ∀ i ≤ x.length, |(prefixSum x i : ℝ)| < c * t.size / 8 := by
      intro i hi
      have hh := h i (hx ▸ hi)
      simpa only [x, wordIncrements, PlaneTree.increments, List.map_rotate] using hh
    have hsum : x.sum = -1 := by
      have hh := (List.rotate_perm u.increments k.val).sum_eq
      exact hh.trans u.sum_increments
    have hloc (l : ℕ) (hl : l ≤ t.size) :
        |(u.lukasiewicz l : ℝ)| < 2 * (c * t.size / 8) + 1 := by
      have hb := abs_prefixSum_rotate_lt x (k := t.size - k.val) (by rw [hx]; omega)
        h₀ hsum l (hx.symm ▸ hl)
      rw [hxu] at hb
      exact hb
    have hi' := (abs_lt.mp (hloc i hi)).2
    have hj' := (abs_lt.mp (hloc j hj)).1
    linarith
  have hinj : Set.InjOn (fun z : PlaneTree × Fin t.size => z.1.degrees.rotate z.2)
      (A ×ˢ (Set.univ : Set (Fin t.size))) := by
    rintro ⟨u, i⟩ ⟨⟨hu, _⟩, _⟩ ⟨v, j⟩ ⟨⟨hv, _⟩, _⟩ h
    have hh : degreeRotationEquiv t (⟨u, hu⟩, i) = degreeRotationEquiv t (⟨v, hv⟩, j) :=
      Subtype.ext h
    have h' := (degreeRotationEquiv t).injective hh
    exact congrArg (fun z : degreeShapes t × Fin t.size => (z.1.1, z.2)) h'
  simpa only [Set.ncard_prod, Set.ncard_univ, Nat.card_fin, Set.ncard_coe_finset] using
    Set.ncard_le_ncard_of_injOn _ hm hinj B.finite_toSet

private theorem centeredPrefix_eq (t : PlaneTree) (π : Equiv.Perm (Fin t.degrees.length))
    (j : ℕ) :
    let e := (finCongr (t.length_degrees.trans t.length_increments.symm))
    let σ := e.symm.trans (π.trans e)
    shuffledPrefix (centeredIncrement t) σ j =
      (prefixSum (wordIncrements (wordRow t.degrees π)) j : ℝ) +
        ((Finset.univ.filter fun i : Fin t.increments.length => i.val < j).card : ℝ) / t.size := by
  classical
  intro e σ
  have hsum : (prefixSum (wordIncrements (wordRow t.degrees π)) j : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin t.degrees.length => i.val < j),
        (((t.degrees.get (π i) : ℕ) : ℝ) - 1) := by
    rw [prefixSum, wordIncrements, wordRow, List.map_ofFn, List.sum_take_ofFn, Int.cast_sum]
    simp only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [hsum, shuffledPrefix]
  simp only [centeredIncrement, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  congr 1
  apply Finset.sum_bij (fun i _ => e.symm i)
  · intro i hi
    simpa [e] using hi
  · intro i _ j _ h
    exact e.symm.injective h
  · intro i hi
    exact ⟨e i, by simpa [e] using hi, e.symm_apply_apply i⟩
  · intro i _
    change (t.increments.get (e (π (e.symm i))) : ℝ) = _
    simp [e, PlaneTree.increments]
    rfl

private theorem preimage_rangeWords_le (t : PlaneTree) {c : ℝ} (hc : 16 ≤ c * t.size) :
    (((Finset.univ : Finset (Equiv.Perm (Fin t.degrees.length))).filter
      (fun π => wordRow t.degrees π ∈ rangeWords t c)).card) ≤
      (badPrefixes (centeredIncrement t) (c * t.size / 16) t.increments.length).card := by
  classical
  let e := finCongr (t.length_degrees.trans t.length_increments.symm)
  let f (π : Equiv.Perm (Fin t.degrees.length)) := e.symm.trans (π.trans e)
  apply Finset.card_le_card_of_injOn f
  · intro π hπ
    have h := (Finset.mem_filter.mp hπ).2
    change wordRow t.degrees π ∈ rangeWords t c at h
    rw [rangeWords] at h
    obtain ⟨j, hj, hj'⟩ := (Finset.mem_filter.mp h).2
    change f π ∈ badPrefixes _ _ _
    rw [badPrefixes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨j, by simp; omega⟩, by simpa, ?_⟩
    change c * t.size / 16 ≤ |shuffledPrefix (centeredIncrement t) (f π) j|
    have hshift := centeredPrefix_eq t π j
    change shuffledPrefix (centeredIncrement t) (f π) j = _ at hshift
    let K := (Finset.univ.filter fun i : Fin t.increments.length => i.val < j).card
    have hK : K ≤ t.size := by
      simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin t.increments.length)))
        (p := fun i => i.val < j))
    have ht : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
    have hupper : (K : ℝ) / t.size ≤ 1 := (div_le_one ht).mpr (by exact_mod_cast hK)
    have hnon : 0 ≤ (K : ℝ) / t.size := by positivity
    rw [hshift]
    rw [le_abs] at hj' ⊢
    change _ ≤ (prefixSum _ _ : ℝ) + K / (t.size : ℝ) ∨ _ ≤ -((prefixSum _ _ : ℝ) + K / (t.size : ℝ))
    rcases hj' with h | h
    · left; linarith
    · right; linarith
  · intro π _ τ _ h
    apply Equiv.ext
    intro j
    have hh := congrArg (fun g : Equiv.Perm (Fin t.increments.length) => g (e j)) h
    exact e.injective (by simpa [f] using hh)

private theorem prob_largeRange_le (t : PlaneTree) {n : ℕ} {d : ℕ →₀ ℕ}
    (ht : t.size = n) (hd : ∀ i, t.degrees.count i = d i)
    {C c : ℝ} (hC₀ : 1 ≤ C) (hC : d.sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C * n)
    (hc : 0 < c) (hcn : 16 ≤ c * n) :
    (uniformOn (prescribedDegrees d n)).real {θ | hasLargeRange n c (treeShape θ)} ≤
      ((Real.sqrt C + 1) * (1024 * (C + 2) / c ^ 2)) * (Real.sqrt n)⁻¹ := by
  classical
  let T := degreeShapes t
  let A := T ∩ {u | hasLargeRange n c u}
  let D := degreeWords t.degrees
  let B := rangeWords t c
  let K := Real.sqrt (C * n) + 1
  have hn := ht ▸ t.size_pos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hK (u : PlaneTree) (hu : u ∈ T) : (u.rootDegree : ℝ) + 1 ≤ K := by
    have hp : u.degrees.Perm t.degrees := hu
    have he := hp.mem_iff.mp (rootDegree_mem u)
    have hm : (u.rootDegree : ℝ) ^ 2 ≤
        (t.degrees.map fun i : ℕ => (i : ℝ) ^ 2).sum :=
      List.single_le_sum (by rintro _ hh; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hh; positivity)
        _ (List.mem_map_of_mem he)
    rw [sq_degree_sum_eq t hd] at hm
    have hCpos : 0 ≤ C := by linarith
    have h := Real.sq_sqrt (show 0 ≤ C * (n : ℝ) from mul_nonneg hCpos hn'.le)
    dsimp [K]
    have h₀ : (u.rootDegree : ℝ) ≤ Real.sqrt (C * n) := by
      by_contra! hh
      have hh' : Real.sqrt (C * n) ^ 2 < (u.rootDegree : ℝ) ^ 2 :=
        (sq_lt_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).mpr hh
      rw [h] at hh'
      exact (not_lt_of_ge (hm.trans hC)) hh'
    linarith
  have htilt := shape_measure_le t ht hd {u | hasLargeRange n c u} hK
  change _ ≤ K * (A.ncard : ℝ) / T.ncard at htilt
  have hT : (0 : ℝ) < T.ncard := by
    exact_mod_cast (Set.ncard_pos (finite_degreeShapes t)).mpr (degreeShapes_nonempty t)
  have hD : (D.card : ℝ) = T.ncard * (n : ℝ) := by simp [D, T, card_degreeWords_eq, ht]
  have hDpos : (0 : ℝ) < D.card := by rw [hD]; positivity
  have hA : (A.ncard : ℝ) * (n : ℝ) ≤ B.card := by
    have h := card_rangeShapes t (show 4 ≤ c * t.size by rw [ht]; linarith)
    rw [ht] at h
    exact_mod_cast h
  have htilt' : K * (A.ncard : ℝ) / T.ncard ≤ K * ((B.card : ℝ) / D.card) := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [K]; positivity)
    rw [hD, ← mul_div_mul_right _ _ hn'.ne']
    exact div_le_div_of_nonneg_right hA (by positivity)
  have hB : B ⊆ D := Finset.filter_subset _ _
  have hrow := card_wordRow_preimage t.degrees B hB
  have hmax := preimage_rangeWords_le t (ht.symm ▸ hcn)
  have hcard : (B.card : ℝ) / D.card ≤ 4 * ((C - 1) * n + 2) / (c * n / 16) ^ 2 := by
    rw [← hrow]
    have hdiv : ((t.degrees.length.factorial : ℕ) : ℝ) = t.increments.length.factorial := by simp
    rw [hdiv]
    have hcast : (((Finset.univ : Finset (Equiv.Perm (Fin t.degrees.length))).filter
        (fun π => wordRow t.degrees π ∈ B)).card : ℝ) ≤
        (badPrefixes (centeredIncrement t) (c * t.size / 16) t.increments.length).card := by
      exact_mod_cast hmax
    apply (div_le_div_of_nonneg_right hcast (by positivity)).trans
    have h := badPrefixes_centeredIncrement_probability_le hd
      (show _ ≤ C * t.size by rw [ht]; exact hC) (r := c * t.size / 16) (div_pos (mul_pos hc (by exact_mod_cast t.size_pos)) (by norm_num))
    simpa only [ht] using h
  let M := 1024 * (C + 2) / c ^ 2
  have hsimple : 4 * ((C - 1) * n + 2) / (c * n / 16) ^ 2 ≤ M / n := by
    have hu : (C - 1) * (n : ℝ) + 2 ≤ (C + 2) * n := by nlinarith
    calc
      _ ≤ 4 * ((C + 2) * n) / (c * n / 16) ^ 2 :=
        div_le_div_of_nonneg_right (by gcongr) (sq_nonneg _)
      _ = _ := by dsimp [M]; field_simp; ring
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  have hKn : K ≤ (Real.sqrt C + 1) * Real.sqrt n := by
    rw [show K = Real.sqrt C * Real.sqrt n + 1 by
      dsimp [K]; rw [Real.sqrt_mul (by positivity : 0 ≤ C)]]
    rw [add_mul, one_mul]
    exact add_le_add le_rfl hsqrt
  have hfinal : K * (M / n) ≤ ((Real.sqrt C + 1) * M) * (Real.sqrt n)⁻¹ := by
    calc
      _ ≤ ((Real.sqrt C + 1) * Real.sqrt n) * (M / n) :=
        mul_le_mul_of_nonneg_right hKn (by dsimp [M]; positivity)
      _ = _ := by
        have hsq := Real.sq_sqrt hn'.le
        have hpos := Real.sqrt_pos.2 hn'
        field_simp
        rw [hsq, mul_comm]
  exact htilt.trans (htilt'.trans ((mul_le_mul_of_nonneg_left (hcard.trans hsimple)
    (by dsimp [K]; positivity)).trans hfinal))

end PrescribedDegreesHeight

/-- The height of the shape, divided by its size, converges to zero in probability under
prescribed-degree sampling. No bound on the maximal degree is assumed. -/
theorem tendsto_height_prescribedDegrees (d : ℕ → ℕ →₀ ℕ) (N : ℕ → ℕ)
    (hsize : ∀ n, N n = (d n).sum fun _ m => m)
    (htree : ∀ n, N n = 1 + (d n).sum fun i m => i * m) (hN : Tendsto N atTop atTop)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : Tendsto (fun n => (d n 0 : ℝ) / N n) atTop (𝓝 p₀))
    {C : ℝ} (hC : ∀ n, (d n).sum (fun i m => (i : ℝ) ^ 2 * m) ≤ C * N n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (uniformOn (prescribedDegrees (d n) (N n))).real
      {θ | ε < ((treeShape θ).treeHeight : ℝ) / N n}) atTop (𝓝 0) := by
  apply tendsto_height_prescribedDegrees_of_range d N hsize htree hN hp₀ hp hC hε
  intro c hc
  let D := max C 1
  let M := (Real.sqrt D + 1) * (1024 * (D + 2) / c ^ 2)
  have hN' : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlim : Tendsto (fun n => M * (Real.sqrt (N n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN')).const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [(hN'.const_mul_atTop hc).eventually_ge_atTop 16] with n hn
  obtain ⟨t, ht, hd⟩ := PrescribedDegrees.exists_planeTree (d n) (N n) (hsize n) (htree n)
  exact prob_largeRange_le t ht hd (le_max_right _ _)
    ((hC n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hc hn

end TriangulatingStableLaminations.Proofs
