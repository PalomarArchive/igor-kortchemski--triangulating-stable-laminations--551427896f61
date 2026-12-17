/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import BGW.Laminations.RootModifiedResidualWalk
import BGW.Tree.AttachedForestHeight
import Mathlib.Data.List.GetD

/-! Deterministic contour and height comparisons for Remark 5.9. -/

public section

open Set
open BGW BGW.Laminations BGW.LocallyFinite

namespace TriangulatingStableLaminations.Proofs.ModifiedTree

/-- The frozen height function samples the linear interpolation at the vertex clock. -/
theorem heightFunction_eq_heightLin (t : PlaneTree) (s : unitInterval) :
    heightFunction t s = t.heightLin ((t.size : ℝ) * s) := by
  classical
  let x : ℝ := (t.size : ℝ) * s
  let i := ⌊x⌋₊
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) s.property.1
  have hlo : (i : ℝ) ≤ x := Nat.floor_le hx
  have hhi : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
  have hhat (j : ℕ) :
      max (0 : ℝ) (1 - |x - j|) =
        (if j = i then 1 - (x - i) else 0) + (if j = i + 1 then x - i else 0) := by
    by_cases hj : j = i
    · subst j
      simp only [ite_true, ite_eq_right (show i ≠ i + 1 by omega), add_zero]
      rw [abs_of_nonneg (sub_nonneg.mpr hlo), max_eq_right (by linarith)]
    by_cases hn : j = i + 1
    · subst j
      simp only [ite_eq_right hj, ite_true, zero_add, Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    simp only [ite_eq_right hj, ite_eq_right hn, add_zero]
    apply max_eq_left
    rcases lt_or_gt_of_ne hj with hj' | hj'
    · have hgap : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hj'
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hgap : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i + 2 ≤ j by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  change (∑ j ∈ Finset.range t.size, (t.heightSeq j : ℝ) * max 0 (1 - |x - j|)) =
    (1 - (x - i)) * (t.heightSeq i : ℝ) + (x - i) * (t.heightSeq (i + 1) : ℝ)
  simp_rw [hhat, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  have hterm (j : ℕ) (r : ℝ) :
      (if j < t.size then (t.heightSeq j : ℝ) * r else 0) = r * t.heightSeq j := by
    split_ifs with hj
    · exact mul_comm _ _
    · rw [t.heightSeq_of_le (Nat.le_of_not_gt hj), Nat.cast_zero, mul_zero]
  rw [hterm, hterm]

/-- The largest root child fits within the nonroot vertices. -/
theorem largest_le_pred_size (t : PlaneTree) : largestRootSubtreeSize t ≤ t.size - 1 := by
  cases t with
  | node ts =>
    rw [largestRootSubtreeSize_node, PlaneTree.size_node]
    have aux (xs : List ℕ) : xs.foldr max 0 ≤ xs.sum := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        simp only [List.foldr_cons, List.sum_cons]
        exact max_le (Nat.le_add_right _ _) (ih.trans (Nat.le_add_left _ _))
    simpa using aux (ts.map PlaneTree.size)

/-- The depth of a vertex is strictly smaller than the tree size. -/
theorem height_le_size_pred (t : PlaneTree) : t.treeHeight < t.size := by
  apply Finset.sup_lt_iff (by exact PlaneTree.size_pos t) |>.mpr
  intro i _
  exact ((t.heightSeq_of_lt i.isLt).symm ▸ t.heightSeq_le i.val).trans_lt i.isLt

private def forestContourWord (ts : PlaneForest) : List ℕ :=
  (ts.map fun t => t.contour.map Nat.succ ++ [0]).flatten

private theorem forestContourWord_append (u v : PlaneForest) :
    forestContourWord (u ++ v) = forestContourWord u ++ forestContourWord v := by
  simp [forestContourWord]

private theorem sum_size_ge_of_mem {t : PlaneTree} {ts : PlaneForest} (ht : t ∈ ts) :
    t.size ≤ (ts.map PlaneTree.size).sum := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | hu
    · exact Nat.le_add_right _ _
    · exact (ih hu).trans (Nat.le_add_left _ _)

private theorem forestContourWord_bound {ts : PlaneForest} {v : ℕ}
    (hv : v ∈ forestContourWord ts) : v ≤ (ts.map PlaneTree.size).sum := by
  simp only [forestContourWord, List.mem_flatten, List.mem_map] at hv
  obtain ⟨_, ⟨s, hs, rfl⟩, hv⟩ := hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u, hu, he⟩ := (PlaneTree.mem_contour_iff s k).mp hk
    have hh := PlaneTree.vertex_length_le_treeHeight hu
    rw [he] at hh
    exact (Nat.succ_le_of_lt (hh.trans_lt (height_le_size_pred s))).trans (sum_size_ge_of_mem hs)
  · have : v = 0 := List.mem_singleton.mp hv
    omega

private theorem contourAt_zero (t : PlaneTree) : t.contourAt 0 = 0 := by
  cases t
  simp [PlaneTree.contourAt]

private theorem contourAt_last (t : PlaneTree) :
    t.contourAt (t.contour.length - 1) = 0 := by
  have hn : t.contour ≠ [] := t.contour_ne_nil
  rw [PlaneTree.contourAt, List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?]
  simp

private theorem contour_block (t : PlaneTree) (ht : 0 < t.rootDegree) :
    let s := dominantRootSubtree t
    ∃ a : ℕ, a ≤ 2 * (t.size - s.size) ∧ ∀ j : ℕ,
      let i := min (j - a) (s.contour.length - 1)
      |(t.contourAt j : ℝ) - (s.contourAt i : ℝ)| ≤ t.size - s.size := by
  let s := dominantRootSubtree t
  let pre := dominantRootPrefix t
  let post := dominantRootSuffix t
  let l := 0 :: forestContourWord pre
  let r := 0 :: forestContourWord post
  have hc : t.children = pre ++ s :: post := root_children_eq_dominant_concat ht
  have hword : t.contour = l ++ s.contour.map Nat.succ ++ r := by
    have he := congrArg PlaneTree.contour (PlaneTree.node_children t).symm
    rw [PlaneTree.contour_node, hc] at he
    change t.contour = 0 :: forestContourWord (pre ++ s :: post) at he
    rw [forestContourWord_append] at he
    simpa only [forestContourWord, List.map_cons, List.flatten_cons, l, r, List.cons_append,
      List.append_assoc, List.singleton_append, List.nil_append] using he
  have hsize : t.size = 1 + (pre.map PlaneTree.size).sum + s.size + (post.map PlaneTree.size).sum := by
    have he := congrArg PlaneTree.size (PlaneTree.node_children t).symm
    rw [PlaneTree.size_node, hc] at he
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at he
    omega
  have hlen : l.length + r.length + 2 * s.size = 2 * t.size := by
    have e := t.length_contour_add_one
    rw [hword, List.length_append, List.length_append, List.length_map] at e
    have hs := s.length_contour_add_one
    omega
  have hs : s.size ≤ t.size := by omega
  have hk : (1 : ℝ) ≤ t.size - s.size := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1 + s.size ≤ t.size by omega)
  change ∃ a : ℕ, a ≤ 2 * (t.size - s.size) ∧ _
  refine ⟨l.length, by omega, ?_⟩
  intro j
  let i := min (j - l.length) (s.contour.length - 1)
  change |(t.contourAt j : ℝ) - (s.contourAt i : ℝ)| ≤ _
  rw [PlaneTree.contourAt, hword, List.append_assoc]
  have hbound (ts : PlaneForest) {k : ℕ} (hk : k ∈ 0 :: forestContourWord ts) :
      k ≤ (ts.map PlaneTree.size).sum := by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact Nat.zero_le _
    · exact forestContourWord_bound hk
  by_cases hj : j < l.length
  · rw [List.getD_append _ _ _ _ hj, show i = 0 by dsimp [i]; omega, contourAt_zero]
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle := hbound pre (List.getElem_mem (l := l) hj)
    rw [List.getD_eq_getElem _ _ hj]
    rw [le_sub_iff_add_le]
    exact_mod_cast (show l[j] + s.size ≤ t.size by omega)
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    by_cases hm : j - l.length < s.contour.length
    · have hml : j - l.length < (s.contour.map Nat.succ).length := by simpa using hm
      rw [List.getD_append _ _ _ _ hml, List.getD_eq_getElem _ _ hml, List.getElem_map,
        show i = j - l.length by dsimp [i]; omega,
        PlaneTree.contourAt, List.getD_eq_getElem _ _ hm]
      push_cast
      rw [show (s.contour[j - l.length] : ℝ) + 1 - s.contour[j - l.length] = 1 by ring, abs_one]
      exact hk
    · rw [List.getD_append_right _ _ _ _ (by simpa only [List.length_map] using (Nat.le_of_not_gt hm)),
        show i = s.contour.length - 1 by dsimp [i]; omega, contourAt_last]
      rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      let k := j - l.length - (s.contour.map Nat.succ).length
      change (r.getD k 0 : ℝ) ≤ _
      by_cases hk' : k < r.length
      · rw [List.getD_eq_getElem _ _ hk']
        have hle := hbound post (List.getElem_mem (l := r) hk')
        rw [le_sub_iff_add_le]
        exact_mod_cast (show r[k] + s.size ≤ t.size by omega)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hk'), Nat.cast_zero]
        exact sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hs)

/-- The dominant contour matches the full contour up to the extra vertices and their traversal time. -/
theorem dominant_contour_alignment {t : PlaneTree} (ht : 0 < t.rootDegree)
    (hs : 1 < (dominantRootSubtree t).size) (x : unitInterval) :
    let s := dominantRootSubtree t
    ∃ y : unitInterval,
      |(y : ℝ) - x| ≤ (6 * ((t.size : ℝ) - s.size) + 1) / (2 * ((s.size : ℝ) - 1)) ∧
      |t.contourFunction x - s.contourFunction y| ≤ (t.size : ℝ) - s.size + 1 := by
  let s := dominantRootSubtree t
  obtain ⟨a, ha, hblock⟩ := contour_block t ht
  let N := t.contour.length - 1
  let M := s.contour.length - 1
  have hN : (N : ℝ) = 2 * ((t.size : ℝ) - 1) := by
    have hlen := t.length_contour_add_one
    have hn : N = 2 * (t.size - 1) := by dsimp [N]; omega
    rw [hn, Nat.cast_mul, Nat.cast_sub t.size_pos, Nat.cast_two, Nat.cast_one]
  have hM : (M : ℝ) = 2 * ((s.size : ℝ) - 1) := by
    have hlen := s.length_contour_add_one
    have hm : M = 2 * (s.size - 1) := by dsimp [M]; omega
    rw [hm, Nat.cast_mul, Nat.cast_sub s.size_pos, Nat.cast_two, Nat.cast_one]
  have hMp : 0 < (M : ℝ) := by
    rw [hM]
    have hpos : (1 : ℝ) < s.size := by exact_mod_cast hs
    linarith
  let u := (N : ℝ) * (x : ℝ)
  let j := ⌊u⌋₊
  let i := min (j - a) M
  have hju : (j : ℝ) ≤ u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) x.property.1)
  have huj : u < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjN : j ≤ N := by
    exact Nat.cast_le (α := ℝ) |>.mp (hju.trans
      (mul_le_of_le_one_right (Nat.cast_nonneg N) x.property.2))
  have hij : i ≤ j := by dsimp [i]; omega
  have hji : j ≤ i + a + (N - M) := by dsimp [i]; omega
  have hsle : s.size ≤ t.size := by
    rw [size_dominantRootSubtree ht]
    exact (largest_le_pred_size t).trans (Nat.sub_le _ _)
  have hMN : M ≤ N := by
    have e := t.length_contour_add_one
    have f := s.length_contour_add_one
    dsimp [M, N]
    omega
  let y : unitInterval := ⟨(i : ℝ) / M, by positivity,
    (div_le_one hMp).mpr (Nat.cast_le.mpr (min_le_right _ _))⟩
  have hy : (M : ℝ) * (y : ℝ) = i := by dsimp [y]; field_simp
  have hNsd : (N : ℝ) - M = 2 * ((t.size : ℝ) - s.size) := by rw [hN,hM]; ring
  have haj : (a : ℝ) ≤ 2 * ((t.size : ℝ) - s.size) := by
    rwa [← Nat.cast_sub hsle, ← Nat.cast_two (R := ℝ), ← Nat.cast_mul, Nat.cast_le]
  have hbij : (j : ℝ) - i ≤ (a : ℝ) + ((N : ℝ) - M) := by
    have hh : (j : ℝ) ≤ (i : ℝ) + a + ((N : ℝ) - M) := by exact_mod_cast hji
    linarith
  have hδ : |(i : ℝ) - (M : ℝ) * x| ≤ 6 * ((t.size : ℝ) - s.size) + 1 := by
    have hx : 0 ≤ ((N : ℝ) - M) * (x : ℝ) :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hMN)) x.property.1
    have hx' := mul_le_of_le_one_right (sub_nonneg.mpr (Nat.cast_le.mpr hMN)) x.property.2
    rw [abs_le]
    have hiR : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    constructor <;> nlinarith
  refine ⟨y, ?_, ?_⟩
  · rw [← hM, ← mul_div_cancel_left₀ (|(y : ℝ) - x|) hMp.ne', div_le_div_iff_of_pos_right hMp,
      ← abs_of_pos hMp, ← abs_mul, mul_sub, hy]
    exact hδ
  · erw [PlaneTree.contourFunction_eq_contourLin, PlaneTree.contourFunction_eq_contourLin]
    rw [← show N = 2 * (t.size - 1) by dsimp [N]; have := t.length_contour_add_one; omega,
      ← show M = 2 * (s.size - 1) by dsimp [M]; have := s.length_contour_add_one; omega, hy,
      s.contourLin_natCast]
    have hstep := t.abs_contourLin_sub_le (x := u) (y := j)
      (mul_nonneg (Nat.cast_nonneg N) x.property.1) (Nat.cast_nonneg j)
    rw [t.contourLin_natCast, abs_of_nonneg (sub_nonneg.mpr hju)] at hstep
    exact (abs_sub_le (t.contourLin u) (t.contourAt j : ℝ) (s.contourAt i : ℝ)).trans
      (by linarith [hblock j])

private theorem height_sample_clock {t : PlaneTree} (ht : 1 < t.size)
    (x : unitInterval) (j : ℕ) (hj : |(j : ℝ) - (t.size : ℝ) * x| ≤ 1) :
    ∃ y : unitInterval, t.contourFunction y = (t.heightSeq j : ℝ) ∧
      |(y : ℝ) - x| ≤ ((t.treeHeight : ℝ) + 4) / t.size := by
  have hn : (0 : ℝ) < t.size := Nat.cast_pos.mpr t.size_pos
  by_cases hlt : j < t.size
  · let d : ℕ := 2 * (t.size - 1)
    let k : ℕ := 2 * j - t.heightSeq j
    have hkd : k ≤ d := by dsimp [k, d]; omega
    have hd : (d : ℝ) = 2 * ((t.size : ℝ) - 1) := by
      rw [show d = 2 * (t.size - 1) from rfl, Nat.cast_mul, Nat.cast_sub t.size_pos,
        Nat.cast_two, Nat.cast_one]
    have hn' : (2 : ℝ) ≤ t.size := by exact_mod_cast ht
    have hd' : (t.size : ℝ) ≤ d := by rw [hd]; linarith
    have hdp : 0 < (d : ℝ) := hn.trans_le hd'
    let y : unitInterval := ⟨(k : ℝ) / d, by positivity, (div_le_one hdp).mpr (Nat.cast_le.mpr hkd)⟩
    have hy : (d : ℝ) * (y : ℝ) = k := by dsimp [y]; field_simp
    refine ⟨y, ?_, ?_⟩
    · rw [PlaneTree.contourFunction_eq_contourLin, show (2 * (t.size - 1) : ℕ) = d from rfl, hy,
        t.contourLin_natCast, t.contourAt_firstVisit hlt]
    · refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hn hd')
      apply (le_div_iff₀ hdp).mpr
      rw [mul_comm |(y : ℝ) - x|, ← abs_of_pos hdp, ← abs_mul, mul_sub, hy]
      rw [show (k : ℝ) = 2 * j - t.heightSeq j by
        dsimp [k]
        rw [Nat.cast_sub ((t.heightSeq_le j).trans (by omega)), Nat.cast_mul, Nat.cast_two], hd]
      have hH : (t.heightSeq j : ℝ) ≤ t.treeHeight := by
        rw [t.heightSeq_of_lt hlt]
        exact Nat.cast_le.mpr (Finset.le_sup (f := t.height) (Finset.mem_univ (⟨j, hlt⟩ : Fin t.size)))
      have hH' : 0 ≤ (t.heightSeq j : ℝ) := Nat.cast_nonneg _
      rw [abs_le] at hj ⊢
      constructor <;> nlinarith [x.property.1, x.property.2, hj.1, hj.2]
  · have hJ : (t.size : ℝ) ≤ j := Nat.cast_le.mpr (Nat.le_of_not_gt hlt)
    have h := (abs_le.mp hj).2
    refine ⟨1, by simp [t.heightSeq_of_le (Nat.le_of_not_gt hlt)], ?_⟩
    change |(1 : ℝ) - x| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr x.property.2), le_div_iff₀ hn]
    nlinarith [Nat.cast_nonneg (α := ℝ) t.treeHeight]

/-- A contour modulus at the first-visit time offsets bounds the height and contour distance. -/
theorem height_contour_distance_of_modulus {t : PlaneTree} (ht : 1 < t.size)
    {a γ η : ℝ} (hη : 0 < η) (hγ : ((t.treeHeight : ℝ) + 4) / t.size < γ)
    (hmod : ∀ x y : unitInterval, |(x : ℝ) - y| < γ →
      |(a • t.contourFunction) x - (a • t.contourFunction) y| < η) :
    dist (a • heightFunction t) (a • t.contourFunction) ≤ η := by
  apply (ContinuousMap.dist_le hη.le).mpr
  intro x
  let u := (t.size : ℝ) * (x : ℝ)
  let i := ⌊u⌋₊
  let r := u - (i : ℝ)
  have hlo : (i : ℝ) ≤ u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) x.property.1)
  have hhi : u < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr0 : 0 ≤ r := sub_nonneg.mpr hlo
  have hr1 : 0 ≤ 1 - r := by dsimp [r]; linarith
  obtain ⟨y, hy, hy'⟩ := height_sample_clock ht x i (by
    change |(i : ℝ) - u| ≤ 1
    rw [abs_le]
    constructor <;> linarith)
  obtain ⟨z, hz, hz'⟩ := height_sample_clock ht x (i + 1) (by
    change |((i + 1 : ℕ) : ℝ) - u| ≤ 1
    rw [Nat.cast_add, Nat.cast_one, abs_le]
    constructor <;> linarith)
  have h₁ := (hmod y x (hy'.trans_lt hγ)).le
  have h₂ := (hmod z x (hz'.trans_lt hγ)).le
  rw [Real.dist_eq, ContinuousMap.smul_apply, smul_eq_mul, heightFunction_eq_heightLin]
  change |a * ((1 - r) * (t.heightSeq i : ℝ) + r * (t.heightSeq (i + 1) : ℝ)) -
    (a • t.contourFunction) x| ≤ η
  rw [← hy, ← hz, show a * ((1 - r) * t.contourFunction y + r * t.contourFunction z) -
      (a • t.contourFunction) x =
      (1 - r) * ((a • t.contourFunction) y - (a • t.contourFunction) x) +
        r * ((a • t.contourFunction) z - (a • t.contourFunction) x) by
        simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg hr1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hr1)
    (mul_le_mul_of_nonneg_left h₂ hr0)).trans_eq (by ring)

end TriangulatingStableLaminations.Proofs.ModifiedTree
