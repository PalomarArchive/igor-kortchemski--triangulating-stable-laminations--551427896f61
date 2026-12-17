/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.Enumeration
import BGW.Tree.DegreeCount
import BGW.Tree.ForestCycle
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.GetD

/-!
# Corollary 4.3: degree counts, the tilt of the shape and forest rotations
-/

public section

open BGW BGW.Combinatorics.NonCrossingTree
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace TriangulatingStableLaminations.Proofs.PrescribedDegrees

private theorem support_eq (d : ℕ →₀ ℕ) (ds : List ℕ)
    (h : ∀ i, ds.count i = d i) : ds.toFinset = d.support := by
  ext i
  simp only [List.mem_toFinset, Finsupp.mem_support_iff, ← h, Ne, List.count_eq_zero, not_not]

private theorem sum_degreeList (d : ℕ →₀ ℕ) {M : Type*} [AddCommMonoid M]
    (ds : List ℕ) (h : ∀ i, ds.count i = d i) (f : ℕ → M) :
    (ds.map f).sum = d.sum fun i m => m • f i := by
  rw [Finset.sum_list_map_count, Finsupp.sum, support_eq d ds h]
  simp only [h]

/-- The size and edge count identities suffice for a plane tree with the given degrees. -/
theorem exists_planeTree (d : ℕ →₀ ℕ) (n : ℕ)
    (hsize : n = d.sum fun _ m => m) (htree : n = 1 + d.sum fun i m => i * m) :
    ∃ t : PlaneTree, t.size = n ∧ ∀ i, t.degrees.count i = d i := by
  let ds := d.toMultiset.toList
  have hc (i : ℕ) : ds.count i = d i := by
    rw [← Multiset.coe_count]
    rw [show (↑ds : Multiset ℕ) = d.toMultiset from Multiset.coe_toList _,
      Finsupp.count_toMultiset]
  have hl : ds.length = n := by
    simpa [List.map_const', hsize] using sum_degreeList d ds hc (fun _ => (1 : ℕ))
  have hs : ds.sum + 1 = n := by
    rw [← List.map_id ds, sum_degreeList d ds hc id, htree]
    simp [mul_comm, add_comm]
  let x := ds.map fun i : ℕ => (i : ℤ) - 1
  have hx : x ∈ bridgeWords n := by
    refine ⟨by simp [x, hl], ?_, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      omega
    · have hsum (ys : List ℕ) :
          (ys.map fun i : ℕ => (i : ℤ) - 1).sum = (ys.sum : ℤ) - ys.length := by
        induction ys with
        | nil => simp
        | cons i ys ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add,
            List.length_cons, Nat.cast_one, ih]; ring
      dsimp [x]
      rw [hsum, hl]
      omega
  obtain ⟨q, hj⟩ := PlaneTree.shiftMap_surjective n ⟨x, hx⟩
  rcases q with ⟨⟨t, ht⟩, j⟩
  refine ⟨t, ht, fun i => ?_⟩
  have he : t.increments.rotate j = x := congrArg Subtype.val hj
  have hci := congrArg (fun y => wordDegreeCount y i) he
  rw [wordDegreeCount_rotate, PlaneTree.wordDegreeCount_increments] at hci
  change t.degreeCount i = d i
  rw [hci]
  exact (List.count_map_of_injective ds (fun a : ℕ => (a : ℤ) - 1) (by
    intro a b hab
    dsimp at hab
    omega) i).trans (hc i)

/-- Prescribed-degree sampling is over a nonempty finite set. -/
theorem prescribedDegrees_nonempty (d : ℕ →₀ ℕ) (n : ℕ)
    (hsize : n = d.sum fun _ m => m) (htree : n = 1 + d.sum fun i m => i * m) :
    (prescribedDegrees d n).Nonempty := by
  obtain ⟨t, ht, h⟩ := exists_planeTree d n hsize htree
  have hn := ht ▸ t.size_pos
  let D : DecoratedPlaneTree n := ⟨⟨t, ht⟩, ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ => rfl⟩⟩
  refine ⟨leftCornerInverse hn D, ?_⟩
  have he : treeShape (leftCornerInverse hn D) = t := shape_leftCornerInverse hn D
  simpa only [prescribedDegrees, Set.mem_ofPred_eq, he] using h

private noncomputable def shapeFiberEquiv {t : PlaneTree} {n : ℕ} (ht : t.size = n) :
    {θ : NoncrossingTree n // treeShape θ = t} ≃ LeftCornerLabels t n := by
  have hn := ht ▸ t.size_pos
  let e : {D : DecoratedPlaneTree n // D.1 = ⟨t, ht⟩} ≃ LeftCornerLabels t n := {
    toFun := fun ⟨D, hD⟩ => congrArg (fun s : {t : PlaneTree // t.size = n} =>
      LeftCornerLabels s.1 n) hD ▸ D.2
    invFun := fun l => ⟨⟨⟨t, ht⟩, l⟩, rfl⟩
    left_inv := by rintro ⟨⟨s, l⟩, h⟩; cases h; rfl
    right_inv := fun _ => rfl }
  exact ((noncrossingTreeEquiv_decoratedPlaneTree hn).subtypeEquiv
    (fun θ => by
      change ((noncrossingTreeEquiv_decoratedPlaneTree hn θ).1.1 = t) ↔ _
      constructor
      · intro h
        apply Subtype.ext
        exact h
      · exact congrArg Subtype.val)).trans e

private theorem degreeList_tail_eq (t : PlaneTree) (m : ℕ) (ht : t.size = m + 1) :
    (List.ofFn fun i : Fin m => t.degrees.getD (i.1 + 1) 0) = t.degrees.tail := by
  have hdeg := PlaneTree.length_degrees t
  rw [ht] at hdeg
  apply List.ext_getElem (by simp [hdeg])
  intro j hj hj'
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (by omega)]
  simp

/-- The number of embeddings of a shape is the product of its nonroot corner counts. -/
theorem card_shapeFiber {t : PlaneTree} {n : ℕ} (ht : t.size = n) :
    Nat.card {θ : NoncrossingTree n // treeShape θ = t} =
      (t.degrees.tail.map (· + 1)).prod := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from (ht ▸ t.size_pos).ne')
  rw [Nat.card_congr (shapeFiberEquiv ht), Nat.card_congr (cornerChoices t m), Nat.card_pi]
  simp only [Nat.card_fin, ← List.prod_ofFn]
  rw [← degreeList_tail_eq t m ht, List.map_ofFn]
  rfl

/-- For fixed degree counts, multiplying the embedding count by the root corner count gives a
constant independent of the shape. -/
theorem card_shapeFiber_mul_root {t : PlaneTree} {n : ℕ} (ht : t.size = n)
    {d : ℕ →₀ ℕ} (hd : ∀ i, t.degrees.count i = d i) :
    Nat.card {θ : NoncrossingTree n // treeShape θ = t} * (t.rootDegree + 1) =
      d.prod fun i m => (i + 1) ^ m := by
  rw [card_shapeFiber ht, mul_comm]
  have hl : t.degrees = t.rootDegree :: t.degrees.tail := by
    cases t with
    | node ts => simp
  have hprod := congrArg (fun ds : List ℕ => (ds.map (· + 1)).prod) hl
  simp only [List.map_cons, List.prod_cons] at hprod
  rw [← hprod]
  rw [Finset.prod_list_map_count, Finsupp.prod]
  simp only [support_eq d t.degrees hd, hd]

/-- The normalized sum of squared Łukasiewicz increments differs from the empirical second degree
moment minus one by `2 / t.size`. -/
theorem sum_sq_increments_div_size (t : PlaneTree) {d : ℕ →₀ ℕ}
    (hd : ∀ i, t.degrees.count i = d i) :
    (t.increments.map fun x : ℤ => (x : ℝ) ^ 2).sum / t.size =
      d.sum (fun i m => (i : ℝ) ^ 2 * ((m : ℝ) / t.size)) - 1 + 2 / t.size := by
  have hsize : (t.degrees.map fun _ => (1 : ℝ)).sum = t.size := by
    simp [List.map_const']
  have hdegrees : (t.degrees.map fun i : ℕ => (i : ℝ)).sum = (t.size : ℝ) - 1 := by
    have hc : (t.degrees.sum : ℝ) + 1 = t.size := by
      exact_mod_cast t.sum_degrees_add_one
    have he (ds : List ℕ) : (ds.map fun i : ℕ => (i : ℝ)).sum = (ds.sum : ℝ) := by
      induction ds with
      | nil => simp
      | cons i ds ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    rw [he]
    linarith
  have hsquares (ds : List ℕ) :
      (ds.map fun i : ℕ => ((i : ℝ) - 1) ^ 2).sum =
        (ds.map fun i : ℕ => (i : ℝ) ^ 2).sum - 2 * (ds.map fun i : ℕ => (i : ℝ)).sum +
          (ds.map fun _ => (1 : ℝ)).sum := by
    induction ds with
    | nil => simp
    | cons i ds ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [PlaneTree.increments, List.map_map]
  simp only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [hsquares, hdegrees, hsize, sum_degreeList d t.degrees hd, Finsupp.sum,
    Finsupp.sum]
  have hcongr : (∑ i ∈ d.support, d i • (i : ℝ) ^ 2 / t.size) =
      ∑ i ∈ d.support, (i : ℝ) ^ 2 * ((d i : ℝ) / t.size) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [nsmul_eq_mul, mul_comm, mul_div_assoc]
  rw [← hcongr, ← Finset.sum_div]
  have ht : (t.size : ℝ) ≠ 0 := by exact_mod_cast t.size_pos.ne'
  field_simp
  ring

/-- The prescribed maximum outdegree bounds the absolute values of all walk increments. -/
theorem abs_increment_le {d : ℕ →₀ ℕ} {t : PlaneTree}
    (hd : ∀ i, t.degrees.count i = d i) {z : ℤ} (hz : z ∈ t.increments) :
    |z| ≤ ((d.support.sup id : ℕ) : ℤ) + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  have himem : i ∈ d.support := by
    rw [Finsupp.mem_support_iff, ← hd, Ne, List.count_eq_zero, not_not]
    exact hi
  have hle : i ≤ d.support.sup id := Finset.le_sup (f := id) himem
  exact abs_le.mpr ⟨by omega, by omega⟩

end TriangulatingStableLaminations.Proofs.PrescribedDegrees
