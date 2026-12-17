/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
import TriangulatingStableLaminations.Proofs.StepPathLimit
import BGW.Laminations.NoncrossingTreeCodingAux
import BGW.Laminations.CadlagApproximation
import BGW.Laminations.CadlagApproximationAux
import BGW.Laminations.CadlagAux
import BGW.Tree.Height
import Mathlib.Data.List.GetD
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Walk and fan approximation for Proposition 4.6

The discrete barrier and fan estimates adapt the private proofs in
`BGW.Laminations.NoncrossingTreeCodingAuxConvergence2` and
`BGW.Laminations.NoncrossingTreeCodingAuxCadlag`.
-/

public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal BigOperators BGW.Laminations
open BGW BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree

namespace TriangulatingStableLaminations.Proofs.N10

noncomputable section

private theorem dfsAddress_lookup {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    D.1.1.vertices[i.1]? = some (vertexAddress D i) := by
  have hi : i.1 < D.1.1.vertices.length := by
    simpa only [PlaneTree.length_vertices, D.1.2] using i.isLt
  rw [List.getElem?_eq_getElem hi, vertexAddress, List.getD_eq_getElem _ _ hi]

private theorem dfsAddress_injective {n : ℕ} (D : DecoratedPlaneTree n) :
    Function.Injective (vertexAddress D) := by
  intro i j hij
  apply Fin.ext
  exact (PlaneTree.nodup_vertices D.1.1).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp (dfsAddress_lookup D i)).1
    ((dfsAddress_lookup D i).trans ((congrArg some hij).trans (dfsAddress_lookup D j).symm))

private theorem dfsAddress_parent {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    vertexAddress D (parentIndex D i) = (vertexAddress D i.1).dropLast := by
  have hi := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D i.1))
  obtain ⟨suffix, hsuffix⟩ := List.dropLast_prefix (vertexAddress D i.1)
  have hparent : D.1.1.IsVertex (vertexAddress D i.1).dropLast := by
    apply PlaneTree.IsVertex.prefix (v := suffix)
    rwa [hsuffix]
  have hmem := (PlaneTree.mem_vertices_iff D.1.1 _).mpr hparent
  have hlookup := dfsAddress_lookup D (parentIndex D i)
  rw [parentIndex_val, List.getElem?_idxOf hmem] at hlookup
  exact (Option.some.inj hlookup).symm

private theorem dfsAddress_root {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    vertexAddress D (⟨0, hn⟩ : Fin n) = [] := by
  rcases D with ⟨⟨t, hn'⟩, labels⟩
  cases t with
  | node ts => simp [vertexAddress, PlaneTree.vertices_node]

/-- A predicate preserved across parent edges in an ancestor interval is constant on that
interval. -/
private theorem ancestor_predicate_iff {n : ℕ} (D : DecoratedPlaneTree n)
    (p x : Fin n) (P : Fin n → Prop)
    (hstep : ∀ j : {j : Fin n // j.1 ≠ 0},
      vertexAddress D p <+: vertexAddress D (parentIndex D j) →
      vertexAddress D j.1 <+: vertexAddress D x →
      (P (parentIndex D j) ↔ P j.1)) :
    ∀ i : Fin n, vertexAddress D p <+: vertexAddress D i →
      vertexAddress D i <+: vertexAddress D x → (P p ↔ P i) := by
  suffices h : ∀ m (i : Fin n), (vertexAddress D i).length = m →
      vertexAddress D p <+: vertexAddress D i →
      vertexAddress D i <+: vertexAddress D x → (P p ↔ P i) by
    exact fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hlen hpi hix
    by_cases hip : i = p
    · simp [hip]
    have hne : vertexAddress D p ≠ vertexAddress D i :=
      fun he => hip ((dfsAddress_injective D he).symm)
    obtain ⟨suffix, hsuffix⟩ := hpi
    cases suffix with
    | nil => exact (hne (by simpa using hsuffix)).elim
    | cons a suffix =>
      have hnonempty : vertexAddress D i ≠ [] := by
        rw [← hsuffix]
        simp
      have hi0 : i.1 ≠ 0 := by
        intro hi0
        exact hnonempty ((congrArg (vertexAddress D)
          (Fin.ext hi0 : i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩)).trans
          (dfsAddress_root _ D))
      let j : {j : Fin n // j.1 ≠ 0} := ⟨i, hi0⟩
      have hj : vertexAddress D (parentIndex D j) =
          (vertexAddress D i).dropLast := dfsAddress_parent D j
      have hpj : vertexAddress D p <+: vertexAddress D (parentIndex D j) := by
        rw [hj, ← hsuffix, List.dropLast_append_cons]
        exact List.prefix_append _ _
      have hjx : vertexAddress D (parentIndex D j) <+: vertexAddress D x := by
        rw [hj]
        exact (List.dropLast_prefix _).trans hix
      have hjlen : (vertexAddress D (parentIndex D j)).length < m := by
        rw [hj, List.length_dropLast, ← hlen]
        have : 0 < (vertexAddress D i).length := List.length_pos_iff.mpr hnonempty
        omega
      exact (ih _ hjlen _ rfl hpj hjx).trans (hstep j hpj hix)

/-- The end of the left subtrees lies in the closed time window of the fringe. -/
private theorem cornerHit_le_fringeEnd {n : ℕ} (D : DecoratedPlaneTree n)
    (i : Fin n) {t : PlaneTree} (ht : D.1.1.fringe? (vertexAddress D i) = some t) :
    i.1 + 1 + leftSubtreeSize D i ≤ i.1 + t.size := by
  have hs : ((t.children.take (D.2.1 i)).map PlaneTree.size).sum ≤
      (t.children.map PlaneTree.size).sum := by
    conv_rhs => rw [← List.take_append_drop (D.2.1 i) t.children]
    simp only [List.map_append, List.sum_append]
    omega
  have htSize : t.size = 1 + (t.children.map PlaneTree.size).sum := by
    cases t
    simp
  simp only [leftSubtreeSize, ht, Option.getD_some]
  omega

/-- If a walk barrier separates the possible left-corner hits along the two ancestor chains,
some parent edge joins the two bands. The prefix-sum bound is needed only on these chains. -/
private theorem exists_edge_across_clock_gap {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) (p x y : Fin n) {t : PlaneTree}
    (ht : D.1.1.fringe? (vertexAddress D p) = some t)
    (hpx : vertexAddress D p <+: vertexAddress D x)
    (hpy : vertexAddress D p <+: vertexAddress D y)
    (l r : ℕ) (hlr : l < r)
    (hx : x.1 + 1 + leftSubtreeSize D x ≤ l)
    (hy : r ≤ y.1 + 1 + leftSubtreeSize D y)
    (H : ℤ)
    (hbarrier : ∀ j, l < j → j < r → H < D.1.1.lukasiewicz j)
    (hpost : ∀ i : Fin n, vertexAddress D p <+: vertexAddress D i →
      (vertexAddress D i <+: vertexAddress D x ∨ vertexAddress D i <+: vertexAddress D y) →
      D.1.1.lukasiewicz (i.1 + 1) ≤ H) :
    ∃ a b : Fin n, s(a, b) ∈ (leftCornerInverse hn D).edges ∧
      p.1 - D.1.1.treeHeight ≤ a.1 ∧ a.1 ≤ l ∧
      r - 1 - D.1.1.treeHeight ≤ b.1 ∧ b.1 < p.1 + t.size := by
  let hit (i : Fin n) := i.1 + 1 + leftSubtreeSize D i
  let P (i : Fin n) := hit i ≤ l
  have hhit (i : Fin n) (hpi : vertexAddress D p <+: vertexAddress D i)
      (hi : vertexAddress D i <+: vertexAddress D x ∨ vertexAddress D i <+: vertexAddress D y) :
      hit i ≤ l ∨ r ≤ hit i := by
    by_contra! h
    have hw := hbarrier (hit i) h.1 h.2
    have hval : D.1.1.lukasiewicz (hit i) =
        D.1.1.lukasiewicz (i.1 + 1) - (D.2.1 i : ℤ) :=
      (isLeast_leftCornerHit D i).1.2
    have hle := hpost i hpi hi
    have hnonneg : 0 ≤ (D.2.1 i : ℤ) := Int.natCast_nonneg _
    omega
  have hbounds (i : Fin n) (hi : vertexAddress D p <+: vertexAddress D i) :
      p.1 - D.1.1.treeHeight ≤ (vertexClock hn D i).1 ∧
        (vertexClock hn D i).1 < p.1 + t.size := by
    have hpi := (PlaneTree.isPrefix_iff_dfs_in_fringe
      (dfsAddress_lookup D p) (dfsAddress_lookup D i) ht).mp hi
    obtain ⟨si, hsi⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (dfsAddress_lookup D i))
    have hcut : i.1 + si.size ≤ p.1 + t.size := by
      by_contra! h
      have hlo := PlaneTree.lukasiewicz_ge_at_fringe
        (dfsAddress_lookup D i) hsi (k := p.1 + t.size) (by omega) h
      have hroot := PlaneTree.lukasiewicz_fringe_end (dfsAddress_lookup D p) ht
      have hbase := PlaneTree.lukasiewicz_ge_at_fringe
        (dfsAddress_lookup D p) ht hpi.1 hpi.2
      omega
    have hc := vertexClock_mem_Icc_leftSubtreeSize hn D i
    have hend := cornerHit_le_fringeEnd D i hsi
    change _ ≤ (vertexClock hn D i).1 ∧ (vertexClock hn D i).1 ≤ _ at hc
    exact ⟨by omega, by omega⟩
  have hedge : ∃ j : {j : Fin n // j.1 ≠ 0},
      vertexAddress D p <+: vertexAddress D (parentIndex D j) ∧
      (vertexAddress D j.1 <+: vertexAddress D x ∨ vertexAddress D j.1 <+: vertexAddress D y) ∧
      ¬ (P (parentIndex D j) ↔ P j.1) := by
    by_contra! hall
    have hp : P p :=
      (ancestor_predicate_iff D p x P (fun j hp hx => hall j hp (Or.inl hx)) x
        hpx (List.prefix_refl _)).mpr hx
    exact (show ¬ P y by dsimp [P, hit]; omega)
      ((ancestor_predicate_iff D p y P (fun j hp hy => hall j hp (Or.inr hy)) y
        hpy (List.prefix_refl _)).mp hp)
  obtain ⟨j, hpj, hjxy, hdiff⟩ := hedge
  have hedge : s(vertexClock hn D j.1, vertexClock hn D (parentIndex D j)) ∈
      (leftCornerInverse hn D).edges :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hpar : vertexAddress D (parentIndex D j) <+: vertexAddress D j.1 := by
    rw [dfsAddress_parent D j]
    exact List.dropLast_prefix _
  have hchild := hpj.trans hpar
  have hparxy := hjxy.elim (fun h => Or.inl (hpar.trans h)) (fun h => Or.inr (hpar.trans h))
  have hcb := hbounds j.1 hchild
  have hpb := hbounds (parentIndex D j) hpj
  have hclock (i : Fin n) :
      hit i - 1 - D.1.1.treeHeight ≤ (vertexClock hn D i).1 ∧
        (vertexClock hn D i).1 < hit i := by
    have h := vertexClock_mem_Icc_leftSubtreeSize hn D i
    change _ ≤ (vertexClock hn D i).1 ∧ (vertexClock hn D i).1 ≤ _ at h
    dsimp only [hit]
    omega
  by_cases hc : P j.1
  · have hp : ¬ P (parentIndex D j) := fun h => hdiff (iff_of_true h hc)
    have hr := (hhit (parentIndex D j) hpj hparxy).resolve_left hp
    exact ⟨_, _, hedge, hcb.1, by
      have := (hclock j.1).2
      exact Nat.le_of_lt (this.trans_le hc), (Nat.sub_le_sub_right
        (Nat.sub_le_sub_right hr 1) _).trans (hclock _).1, hpb.2⟩
  · have hp : P (parentIndex D j) := by
      by_contra h
      exact hdiff (iff_of_false h hc)
    have hr := (hhit j.1 hchild hjxy).resolve_left hc
    rw [Sym2.eq_swap] at hedge
    exact ⟨_, _, hedge, hpb.1, by
      have := (hclock (parentIndex D j)).2
      exact Nat.le_of_lt (this.trans_le hp), (Nat.sub_le_sub_right
        (Nat.sub_le_sub_right hr 1) _).trans (hclock _).1, hcb.2⟩

/-- A strict new record after a vertex's jump, above its pre-jump level, is a child
of that vertex. Any intermediate ancestor would contradict the strict record. -/
private theorem parentIndex_eq_of_strict_record {n : ℕ} (D : DecoratedPlaneTree n)
    (p j : Fin n) (hpj : p.1 < j.1)
    (hbase : D.1.1.lukasiewicz p.1 ≤ D.1.1.lukasiewicz j.1)
    (hrecord : ∀ k, p.1 < k → k < j.1 → D.1.1.lukasiewicz j.1 < D.1.1.lukasiewicz k) :
    parentIndex D ⟨j, by omega⟩ = p := by
  have hpref := (PlaneTree.isPrefix_iff_lukasiewicz_recordMin
    (dfsAddress_lookup D p) (dfsAddress_lookup D j) hpj.le).mpr (by
      intro k hpk hkj
      by_cases h₁ : k = p.1
      · rw [h₁]
      · by_cases h₂ : k = j.1
        · simpa only [h₂] using hbase
        · exact hbase.trans (hrecord k (by omega) (by omega)).le)
  let j' : {i : Fin n // i.1 ≠ 0} := ⟨j, by omega⟩
  let r := parentIndex D j'
  have hr : vertexAddress D r = (vertexAddress D j).dropLast := dfsAddress_parent D j'
  have hprefix : vertexAddress D r <+: vertexAddress D j := by
    rw [hr]
    exact List.dropLast_prefix _
  obtain ⟨tr, htr⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D r))
  have hidx := (PlaneTree.isPrefix_iff_dfs_in_fringe
    (dfsAddress_lookup D r) (dfsAddress_lookup D j) htr).mp hprefix
  have hrj : r.1 < j.1 := by
    refine lt_of_le_of_ne hidx.1 fun heq => ?_
    have haddr : vertexAddress D r = vertexAddress D j := congrArg _ (Fin.ext heq)
    have hlen := congrArg List.length (haddr.symm.trans hr)
    rw [List.length_dropLast] at hlen
    have hne : vertexAddress D j ≠ [] := by
      intro h
      have hj0 := dfsAddress_injective D (h.trans (dfsAddress_root
        (Nat.zero_lt_of_lt j.isLt) D).symm)
      have hzero : j.1 = 0 := congrArg Fin.val hj0
      omega
    have := List.length_pos_iff.mpr hne
    omega
  obtain ⟨l, hl⟩ := hpref
  have hpr : vertexAddress D p <+: vertexAddress D r := by
    cases l with
    | nil =>
      have he : p = j := dfsAddress_injective D (by simpa using hl)
      exact (hpj.ne (congrArg Fin.val he)).elim
    | cons x l =>
      rw [hr, ← hl, List.dropLast_append_cons]
      exact List.prefix_append _ _
  obtain ⟨tp, htp⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D p))
  have hle := ((PlaneTree.isPrefix_iff_dfs_in_fringe
    (dfsAddress_lookup D p) (dfsAddress_lookup D r) htp).mp hpr).1
  have hWr := PlaneTree.lukasiewicz_ge_at_fringe (dfsAddress_lookup D r) htr hidx.1 hidx.2
  by_contra hne
  exact not_lt_of_ge hWr (hrecord r.1 (lt_of_le_of_ne hle
    (fun h => hne (Fin.ext h.symm))) hrj)

/-- At the first drop to a level strictly below the immediate post-jump value, the
walk starts a child fringe. A subsequent drop below that level bounds the fringe size. -/
private theorem exists_child_fringe_of_walk_drop {n : ℕ} (D : DecoratedPlaneTree n)
    (p : Fin n) {a b c : ℕ} {H : ℤ}
    (ha : p.1 < a) (hab : a < b) (hbc : b < c) (hc : c ≤ n)
    (hpre : D.1.1.lukasiewicz p.1 ≤ H)
    (hhigh : ∀ i, p.1 < i → i ≤ a → H < D.1.1.lukasiewicz i)
    (hb : D.1.1.lukasiewicz b ≤ H) (hdrop : D.1.1.lukasiewicz c < H) :
    ∃ j : {i : Fin n // i.1 ≠ 0}, a < j.1.1 ∧ j.1.1 ≤ b ∧
      parentIndex D j = p ∧ j.1.1 + descendantCount D j.1 < c := by
  classical
  let W := D.1.1.lukasiewicz
  have hex : ∃ i, p.1 < i ∧ W i ≤ H := ⟨b, ha.trans hab, hb⟩
  let i := Nat.find hex
  have hi := Nat.find_spec hex
  have hia : a < i := by
    by_contra! h
    exact (not_lt_of_ge hi.2) (hhigh i hi.1 h)
  have hib : i ≤ b := Nat.find_min' hex ⟨ha.trans hab, hb⟩
  have hin : i < n := by omega
  let j : Fin n := ⟨i, hin⟩
  have hj0 : j.1 ≠ 0 := by dsimp [j]; omega
  have hprev : H < W (i - 1) := by
    by_contra! h
    exact Nat.find_min hex (show i - 1 < i by omega) ⟨by omega, h⟩
  have hi' : i - 1 < D.1.1.increments.length := by
    rw [PlaneTree.length_increments, D.1.2]
    omega
  have hstep : W i = W (i - 1) + D.1.1.increments[i - 1] := by
    have hx := List.sum_take_succ D.1.1.increments (i - 1) hi'
    rw [show i - 1 + 1 = i by omega] at hx
    exact hx
  have hw := PlaneTree.neg_one_le_increment D.1.1 (List.getElem_mem hi')
  have hiH : W i ≤ H := hi.2
  have hlevel : W i = H := by omega
  have hchain : parentIndex D ⟨j, hj0⟩ = p := by
    apply parentIndex_eq_of_strict_record D p j (by simpa only [j] using hi.1)
    · change W p.1 ≤ W i
      rwa [hlevel]
    · intro k hpk hkj
      change W i < W k
      rw [hlevel]
      by_contra! h
      exact Nat.find_min hex hkj ⟨hpk, h⟩
  obtain ⟨t, ht⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D j))
  have hend : j.1 + t.size ≤ c := by
    by_contra! h
    have hstay := PlaneTree.lukasiewicz_ge_at_fringe (dfsAddress_lookup D j) ht
      (k := c) (by dsimp [j]; omega) h
    change W i ≤ W c at hstay
    rw [hlevel] at hstay
    exact (not_lt_of_ge hstay) hdrop
  have hsize := PlaneTree.size_pos t
  have hdesc : descendantCount D j = t.size - 1 := by simp only [descendantCount, ht,
    Option.getD_some]
  refine ⟨⟨j, hj0⟩, hia, hib, hchain, ?_⟩
  change j.1 + descendantCount D j < c
  rw [hdesc]
  omega

/-- A DFS window longer than the tree height contains a complete fringe. -/
private theorem exists_fringe_inside_window {n : ℕ} (D : DecoratedPlaneTree n)
    {a e : ℕ} (he : e < n) (hheight : D.1.1.treeHeight < e - a) :
    ∃ i : Fin n, a ≤ i.1 ∧ ∃ t, D.1.1.fringe? (vertexAddress D i) = some t ∧
      i.1 + t.size ≤ e := by
  classical
  by_contra! h
  have he' : e < D.1.1.size := by simpa only [D.1.2] using he
  let j : Fin D.1.1.size := ⟨e, he'⟩
  let W := D.1.1.lukasiewicz
  let S := (Finset.range e).filter (fun i => ∀ k, i ≤ k → k ≤ e → W i ≤ W k)
  have hsub : Finset.Ico a e ⊆ S := by
    intro i hi
    obtain ⟨hai, hie⟩ := Finset.mem_Ico.mp hi
    let v : Fin n := ⟨i, hie.trans he⟩
    obtain ⟨t, ht⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (dfsAddress_lookup D v))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hie, ?_⟩
    exact (PlaneTree.lukasiewicz_recordMin_iff_before_fringe_end
      (dfsAddress_lookup D v) ht hie.le).mpr (h v hai t ht)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  have hh : S.card = D.1.1.height j :=
    (PlaneTree.height_eq_card_recordMin D.1.1 j).symm
  rw [hh] at hc
  have hj : D.1.1.height j ≤ D.1.1.treeHeight :=
    Finset.le_sup (f := D.1.1.height) (Finset.mem_univ j)
  exact (not_lt_of_ge (hc.trans hj)) hheight

/-- A low level immediately before a walk window selects a common ancestor. A higher
barrier in the middle then forces a parent edge between the endpoint bands. -/
private theorem exists_edge_of_walk_window {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) {a₀ a e l r y d : ℕ}
    (ha : a₀ < a) (hel : e ≤ l) (hlr : l < r) (hry : r ≤ y + 1)
    (hey : e < y) (hyd : y < d) (hd : d ≤ n)
    (hheight : D.1.1.treeHeight < e - a)
    (M H : ℤ)
    (hbefore : D.1.1.lukasiewicz a₀ < M)
    (hwindow : ∀ i, a ≤ i → i ≤ y → M ≤ D.1.1.lukasiewicz i)
    (hafter : ∀ i, a₀ ≤ i → i < a → M ≤ D.1.1.lukasiewicz (i + 1) →
      D.1.1.lukasiewicz d < D.1.1.lukasiewicz i)
    (hbarrier : ∀ i, l < i → i < r → H < D.1.1.lukasiewicz i)
    (hpost : ∀ i, a₀ ≤ i → i ≤ y →
      (D.1.1.lukasiewicz i ≤ D.1.1.lukasiewicz y ∨
        ∃ z, a ≤ z ∧ z < e ∧ i ≤ z ∧ D.1.1.lukasiewicz i ≤ D.1.1.lukasiewicz z) →
      D.1.1.lukasiewicz (i + 1) ≤ H) :
    ∃ u v : Fin n, s(u, v) ∈ (leftCornerInverse hn D).edges ∧
      a₀ - D.1.1.treeHeight ≤ u.1 ∧ u.1 ≤ l ∧
      r - 1 - D.1.1.treeHeight ≤ v.1 ∧ v.1 < d := by
  classical
  let W := D.1.1.lukasiewicz
  let S := (Finset.Ico a₀ a).filter (fun i => W i < M)
  have hS : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ha⟩,
    hbefore⟩⟩
  let p₀ := S.max' hS
  obtain ⟨hpInt, hpW⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  obtain ⟨hap, hpa⟩ := Finset.mem_Ico.mp hpInt
  change a₀ ≤ p₀ at hap
  change p₀ < a at hpa
  have hae : a < e := by omega
  have hmin : ∀ i, p₀ < i → i ≤ y → M ≤ W i := by
    intro i hpi hiy
    by_cases hia : a ≤ i
    · exact hwindow _ hia hiy
    · by_contra! hiW
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨hap.trans hpi.le, lt_of_not_ge hia⟩, hiW⟩
      exact (not_le_of_gt hpi) (Finset.le_max' S i hiS)
  obtain ⟨x, hax, tx, htx, hxe⟩ :=
    exists_fringe_inside_window D (he := show e < n by omega) hheight
  have hxlt : x.1 < e := by have := PlaneTree.size_pos tx; omega
  let p : Fin n := ⟨p₀, by omega⟩
  let yf : Fin n := ⟨y, by omega⟩
  have hprefix (i : Fin n) (hai : a ≤ i.1) (hiy : i.1 ≤ y) :
      vertexAddress D p <+: vertexAddress D i := by
    apply (PlaneTree.isPrefix_iff_lukasiewicz_recordMin
      (dfsAddress_lookup D p) (dfsAddress_lookup D i) (by dsimp [p]; omega)).mpr
    intro k hpk hki
    change W p₀ ≤ W k
    by_cases h : k = p₀
    · rw [h]
    · exact hpW.le.trans (hmin k (by change p₀ ≤ k at hpk; omega) (hki.trans hiy))
  obtain ⟨t, ht⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D p))
  have hend : p.1 + t.size ≤ d := by
    by_contra! h
    have hge := PlaneTree.lukasiewicz_ge_at_fringe
      (dfsAddress_lookup D p) ht (k := d) (by dsimp [p]; omega) h
    exact (not_lt_of_ge hge) (hafter p₀ hap hpa
      (hmin (p₀ + 1) (Nat.lt_succ_self _) (by omega)))
  have hhitₓ := (cornerHit_le_fringeEnd D x htx).trans (hxe.trans hel)
  have hhitᵧ : r ≤ yf.1 + 1 + leftSubtreeSize D yf := by dsimp [yf]; omega
  have hpy := hprefix yf (by dsimp [yf]; omega) le_rfl
  have hpx := hprefix x hax (hxlt.trans hey).le
  have hpost' (i : Fin n) (hpi : vertexAddress D p <+: vertexAddress D i)
      (hi : vertexAddress D i <+: vertexAddress D x ∨
        vertexAddress D i <+: vertexAddress D yf) : W (i.1 + 1) ≤ H := by
    have hroot := (PlaneTree.isPrefix_iff_dfs_in_fringe
      (dfsAddress_lookup D p) (dfsAddress_lookup D i) ht).mp hpi
    have hlow : a₀ ≤ i.1 := hap.trans hroot.1
    obtain ⟨ti, hti⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (dfsAddress_lookup D i))
    have record (z : Fin n) (hiz : vertexAddress D i <+: vertexAddress D z) :
        i.1 ≤ z.1 ∧ W i.1 ≤ W z.1 := by
      obtain ⟨hle, hlt⟩ := (PlaneTree.isPrefix_iff_dfs_in_fringe
        (dfsAddress_lookup D i) (dfsAddress_lookup D z) hti).mp hiz
      exact ⟨hle, PlaneTree.lukasiewicz_ge_at_fringe (dfsAddress_lookup D i) hti hle hlt⟩
    rcases hi with hix | hiy
    · obtain ⟨hle, hW⟩ := record x hix
      exact hpost _ hlow (hle.trans (hxlt.trans hey).le) (Or.inr ⟨_, hax, hxlt, hle, hW⟩)
    · obtain ⟨hle, hW⟩ := record yf hiy
      exact hpost _ hlow hle (Or.inl hW)
  obtain ⟨u, v, huv, hu, hul, hrv, hv⟩ :=
    exists_edge_across_clock_gap hn D p x yf ht hpx hpy l r hlr hhitₓ hhitᵧ H hbarrier hpost'
  exact ⟨u, v, huv, (Nat.sub_le_sub_right hap _).trans hu, hul, hrv, hv.trans_le hend⟩

/-- A prefix index viewed as a time in the unit interval. -/
private def prefixTime (n j : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)

@[simp] private theorem coe_prefixTime_of_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (prefixTime n j : ℝ) = (j : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hj1 : (j : ℝ) / n ≤ 1 := (div_le_one hnR).2 (by exact_mod_cast hj)
  have hj0 : 0 ≤ (j : ℝ) / n := div_nonneg (by positivity) hnR.le
  change max 0 (min 1 ((j : ℝ) / n)) = (j : ℝ) / n
  rw [min_eq_right hj1, max_eq_right hj0]

private theorem floor_prefixTime_of_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    ⌊(n : ℝ) * (prefixTime n j : ℝ)⌋₊ = j := by
  rw [coe_prefixTime_of_le hn hj, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), Nat.floor_natCast]

private def treeGridIndex (n : ℕ) (u : unitInterval) : ℕ :=
  ⌊(n : ℝ) * (u : ℝ)⌋₊

private theorem treeGridIndex_mono (n : ℕ) : Monotone (treeGridIndex n) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

private theorem treeGridIndex_le (n : ℕ) (u : unitInterval) : treeGridIndex n u ≤ n :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left u.2.2 (Nat.cast_nonneg n))

private theorem treeGridIndex_div_bounds {n : ℕ} (hn : 0 < n) (u : unitInterval) :
    (treeGridIndex n u : ℝ) / n ≤ u ∧
      (u : ℝ) < (treeGridIndex n u : ℝ) / n + 1 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · exact (div_le_iff₀ hnR).mpr (by
      rw [mul_comm]
      exact Nat.floor_le (mul_nonneg hnR.le u.2.1))
  · rw [← add_div]
    apply (lt_div_iff₀ hnR).mpr
    rw [mul_comm]
    exact Nat.lt_floor_add_one _

private theorem exists_time_of_treeGridIndex {n : ℕ} (hn : 0 < n)
    {u v : unitInterval} (huv : u ≤ v) {i : ℕ}
    (hu : treeGridIndex n u ≤ i) (hv : i ≤ treeGridIndex n v) :
    ∃ z ∈ Icc u v, treeGridIndex n z = i := by
  by_cases hi : i = treeGridIndex n u
  · exact ⟨u, ⟨le_rfl, huv⟩, hi.symm⟩
  have hin := hv.trans (treeGridIndex_le n v)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨prefixTime n i, ⟨?_, ?_⟩, floor_prefixTime_of_le hn hin⟩
  · change (u : ℝ) ≤ (prefixTime n i : ℝ)
    rw [coe_prefixTime_of_le hn hin]
    apply (le_div_iff₀ hnR).mpr
    rw [mul_comm]
    exact (Nat.lt_of_floor_lt (lt_of_le_of_ne hu (Ne.symm hi))).le
  · change (prefixTime n i : ℝ) ≤ (v : ℝ)
    rw [coe_prefixTime_of_le hn hin]
    apply (div_le_iff₀ hnR).mpr
    rw [mul_comm]
    exact (Nat.le_floor_iff (mul_nonneg hnR.le v.2.1)).mp hv

/-- The walk jump time of the vertex with depth-first index `i`. -/
private def walkVertexTime {n : ℕ} (i : Fin n) : unitInterval :=
  ⟨((i.1 : ℝ) + 1) / n, by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    exact ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩⟩

private theorem walkVertexTime_pos {n : ℕ} (i : Fin n) : 0 < walkVertexTime i := by
  change 0 < ((i.1 : ℝ) + 1) / n
  have : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  positivity

private theorem exists_walkVertexTime_of_jump {x : List ℤ} {n : ℕ} (hx : x.length = n)
    (hn : 0 < n) {B : ℝ} {u : unitInterval} (hu : 0 < pathJump (stepPath x B) u) :
    ∃ i : Fin n, walkVertexTime i = u := by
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

private theorem stepPath_jump_at_walkVertexTime (t : PlaneTree) {n : ℕ}
    (ht : t.size = n) (B : ℝ) (i : Fin n) :
    pathJump (stepPath t.increments B) (walkVertexTime i) =
      ((t.degrees.getD i.1 0 : ℝ) - 1) / B := by
  have hlen : t.increments.length = n := t.length_increments.trans ht
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hgrid : (t.increments.length : ℝ) * (walkVertexTime i : ℝ) = (i.1 + 1 : ℕ) := by
    rw [hlen]
    change (n : ℝ) * (((i.1 : ℝ) + 1) / n) = (i.1 + 1 : ℕ)
    rw [mul_div_cancel₀ _ hn.ne', Nat.cast_add, Nat.cast_one]
  have hleft := leftLim_stepPath_at_positive_time t.increments B
    (by rw [hlen]; exact Nat.zero_lt_of_lt i.isLt) (walkVertexTime_pos i)
  rw [pathJump, hleft]
  change ((t.increments.take ⌊(t.increments.length : ℝ) *
      (walkVertexTime i : ℝ)⌋₊).sum : ℝ) / B -
      ((t.increments.take (⌈(t.increments.length : ℝ) *
        (walkVertexTime i : ℝ)⌉ - 1).toNat).sum : ℝ) / B = _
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

private theorem leftLim_stepPath_at_walkVertexTime (t : PlaneTree) {n : ℕ}
    (ht : t.size = n) (B : ℝ) (i : Fin n) :
    Function.leftLim (stepPath t.increments B) (walkVertexTime i) =
      (t.lukasiewicz i.1 : ℝ) / B := by
  have hlen : t.increments.length = n := t.length_increments.trans ht
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hgrid : (t.increments.length : ℝ) * (walkVertexTime i : ℝ) = (i.1 + 1 : ℕ) := by
    rw [hlen]
    change (n : ℝ) * (((i.1 : ℝ) + 1) / n) = (i.1 + 1 : ℕ)
    rw [mul_div_cancel₀ _ hn.ne', Nat.cast_add, Nat.cast_one]
  rw [leftLim_stepPath_at_positive_time t.increments B (by
      rw [hlen]
      exact Nat.zero_lt_of_lt i.isLt) (walkVertexTime_pos i),
    hgrid, Int.ceil_natCast]
  have hi : (((i.1 + 1 : ℕ) : ℤ) - 1).toNat = i.1 := by omega
  rw [hi, PlaneTree.lukasiewicz]

private theorem exists_faceBoundary_drop_window (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    {s r : unitInterval} (hs : 0 < pathJump Z s) (hr : r ∈ faceBoundary Z s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a c : unitInterval, s ≤ a ∧ a < c ∧ dist r a < ε ∧ dist r c < ε ∧ ∃ H : ℝ,
      Function.leftLim Z s < H ∧ Z c < H ∧ ∀ t ∈ Icc s a, H < Z t := by
  let v := jumpLabelPoint Z s 1
  have hsr : s ≤ r := hr.1
  have hrv : r ≤ v := hr.2.1
  have hfr := (isFirstReturn_iff Z hj).mp (isFirstReturn_jumpLabelPoint_one Z hZ1 hpos hs)
  have hs0 := pos_of_pathJump_pos Z hs
  have hs1 : s < 1 := hfr.1.trans_le le_top
  obtain ⟨z, hz, hZz⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore hs0 hs1 hs
  have hleft_pos := (hpos z hz.1 (hz.2.trans hs1)).trans hZz
  have hv1 : v < 1 := by
    by_contra! hn
    have heq : v = 1 := top_unique hn
    have hhit : Z v = Function.leftLim Z s := hfr.2.1
    rw [heq, hZ1] at hhit
    exact hleft_pos.ne hhit
  have hr1 : r < 1 := hrv.trans_lt hv1
  have hr0 : 0 < r := hs0.trans_le hsr
  have hpre : Function.leftLim Z s ≤ Z r := by
    rcases hsr.eq_or_lt with rfl | hsr
    · exact hj s
    · rcases hrv.eq_or_lt with heq | hrv'
      · exact (congrArg Z heq).trans hfr.2.1 |>.ge
      · exact (hfr.2.2 r ⟨hsr, hrv'⟩).le
  have hmin_r (x : unitInterval) (hx : x ∈ Icc s r) : Z r ≤ Z x :=
    hr.2.2.trans_le (cadlagWindowInf_le Z hx)
  obtain ⟨b, hrb, hb⟩ :=
    exists_Ico_subset_of_mem_nhds (Metric.ball_mem_nhds r hε) ⟨1, hr1⟩
  have hclose (u : unitInterval) (hu : u ∈ Ico r b) : dist r u < ε := by
    rw [dist_comm]
    exact hb hu
  rcases hsr.eq_or_lt with rfl | hsr'
  · obtain ⟨c, hc, hZc⟩ := exists_lt_value_of_dropsAfter Z hafter hs0 hrb hs
    obtain ⟨H, hH, hHs⟩ := exists_between (max_lt (sub_pos.mp hs) hZc)
    refine ⟨s, c, le_rfl, hc.1, by simpa using hε, hclose c ⟨hc.1.le, hc.2⟩,
      H, (le_max_left _ _).trans_lt hH, (le_max_right _ _).trans_lt hH, ?_⟩
    intro t ht
    rwa [le_antisymm ht.2 ht.1]
  · by_cases hstrict : ∀ x ∈ Ico s r, Z r < Z x
    · obtain ⟨a₀, ha₀, hnear⟩ :=
        exists_Ioc_subset_of_mem_nhds (Metric.ball_mem_nhds r hε) ⟨s, hsr'⟩
      obtain ⟨a, ha, har⟩ := exists_between (max_lt hsr' ha₀)
      have hsa := (le_max_left s a₀).trans_lt ha
      obtain ⟨m, hm, hZm⟩ := exists_eq_cadlagWindowInf Z hZ1 hpos hj hbefore
        (a := (s : ℝ)) (b := (a : ℝ)) ⟨s, le_rfl, hsa.le⟩
      obtain ⟨H, hH, hHm⟩ := exists_between (hstrict m ⟨hm.1, hm.2.trans_lt har⟩)
      refine ⟨a, r, hsa.le, har, ?_, by simpa using hε, H, hpre.trans_lt hH, hH, ?_⟩
      · rw [dist_comm]
        exact hnear ⟨(le_max_right s a₀).trans_lt ha, har.le⟩
      · intro t ht
        exact hHm.trans_le (hZm.trans_le (cadlagWindowInf_le Z ht))
    · push Not at hstrict
      obtain ⟨x, hx, hxval⟩ := hstrict
      have hxval' : Z x = Z r := le_antisymm hxval (hmin_r x ⟨hx.1, hx.2.le⟩)
      obtain ⟨u, hu, hZu⟩ := exists_lt_value_of_dropsAfter Z hafter hs0 hsr' hs
      have hZrs := (hmin_r u ⟨hu.1.le, hu.2.le⟩).trans_lt hZu
      have hsx : s < x := lt_of_le_of_ne hx.1 (by
        intro heq
        exact hZrs.ne (hxval'.symm.trans (congrArg Z heq.symm)))
      have hpre' : Function.leftLim Z s < Z r := by
        apply (hfr.2.2 x ⟨hsx, hx.2.trans_le hrv⟩).trans_eq hxval'
      have hdrop : ∃ c ∈ Ioo r b, Z c < Z r := by
        by_contra! hn
        obtain ⟨c, hrc, hcb⟩ := exists_between hrb
        have hc : ∀ t ∈ Icc s c, Z r ≤ Z t := by
          intro t ht
          by_cases htr : t ≤ r
          · exact hmin_r t ⟨ht.1, htr⟩
          · exact hn t ⟨lt_of_not_ge htr, ht.2.trans_lt hcb⟩
        have hInf : cadlagWindowInf Z s c = Z r := by
          apply le_antisymm (cadlagWindowInf_le Z (t := r) ⟨hsr, hrc.le⟩)
          exact le_cadlagWindowInf Z ⟨r, hsr, hrc.le⟩ hc
        exact hx.2.ne (hmin s c (hsr'.trans hrc) ⟨hsx, hx.2.trans hrc⟩
          (hxval'.trans hInf.symm) ⟨hsr', hrc⟩ hInf.symm)
      obtain ⟨c, hc, hZc⟩ := hdrop
      obtain ⟨H, hH, hHr⟩ := exists_between (max_lt hpre' hZc)
      exact ⟨r, c, hsr, hc.1, by simpa using hε, hclose c ⟨hc.1.le, hc.2⟩,
        H, (le_max_left _ _).trans_lt hH, (le_max_right _ _).trans_lt hH,
        fun t ht => hHr.trans_le (hmin_r t ht)⟩

private theorem cadlag_matched_parent_clock (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (θ : (k : ℕ) → NoncrossingTree (q k))
    (B : ℕ → ℝ) (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hqtop : Tendsto q atTop atTop) (hBtop : Tendsto B atTop atTop)
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop (𝓝 Z))
    (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    (σ : ℕ → TimeChange 1)
    (hσ : JumpAligned (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) Z σ)
    (u : unitInterval) (hu : 0 < pathJump Z u) (hu1 : u < 1)
    (hlabel : ¬ IsLocalMin Z (jumpLabelPoint Z u (ℓ u)))
    (hleft : ∀ (i : (k : ℕ) → Fin (q k)) (c : ℝ), 0 < c →
      Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) →
      Tendsto (fun k => (childCount (hq k) (θ k) (i k) : ℝ) / B k) atTop (𝓝 c) →
      Tendsto (fun k => (leftCount (hq k) (θ k) (i k) : ℝ) /
        childCount (hq k) (θ k) (i k)) atTop (𝓝 (ℓ u : ℝ))) :
    ∃ i : (k : ℕ) → Fin (q k), Tendsto q atTop atTop ∧ Tendsto B atTop atTop ∧
      (∀ᶠ k in atTop, walkVertexTime (i k) = σ k u) ∧
      Tendsto (fun k =>
        clockTime (vertexClock (hq k) (noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k))
          (i k))) atTop (𝓝 (jumpLabelPoint Z u (ℓ u))) := by
  classical
  let t := fun k => shape (hq k) (θ k)
  let w := fun k => stepPath (t k).increments (B k)
  have hs : ∀ k, (t k).size = q k := fun k => size_shape (hq k) (θ k)
  have hpoint := (finite_jump_matching hσ {u} (by simpa using hu.ne')).2.1 u (by simp)
  have he : ∀ᶠ k in atTop, ∃ j : Fin (q k), walkVertexTime j = σ k u := by
    filter_upwards [hpoint.2.2.2.eventually (Ioi_mem_nhds hu)] with k hk
    exact exists_walkVertexTime_of_jump ((t k).length_increments.trans (hs k)) (hq k) hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let i (k : ℕ) : Fin (q k) :=
    if hk : N ≤ k then (hN k hk).choose else ⟨0, hq k⟩
  have hi : ∀ᶠ k in atTop, walkVertexTime (i k) = σ k u := by
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa only [i, dite_eq_left hk] using (hN k hk).choose_spec
  have hInvB : Tendsto (fun k => (1 : ℝ) / B k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  let C := pathJump Z u
  let degree (k : ℕ) := childCount (hq k) (θ k) (i k)
  have hratio : Tendsto (fun k => (degree k : ℝ) / B k) atTop (𝓝 C) := by
    have h := hpoint.2.2.2.add hInvB
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [hi] with k hk
    rw [← hk, stepPath_jump_at_walkVertexTime (t k) (hs k), sub_div, sub_add_cancel]
    rfl
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqtop
  have hInvQ : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  have htim : Tendsto (fun k => walkVertexTime (i k)) atTop (𝓝 u) :=
    hpoint.1.congr' (hi.mono fun _ h => h.symm)
  have hid : Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) := by
    have h := (tendsto_subtype_rng.mp htim).sub hInvQ
    simp only [sub_zero] at h
    apply h.congr
    intro k
    change (((i k).1 : ℝ) + 1) / q k - 1 / q k = _
    rw [add_div, add_sub_cancel_right]
  refine ⟨i, hqtop, hBtop, hi, tendsto_subtype_rng.mpr ?_⟩
  simpa only [coe_clockTime] using
    (tendsto_vertexClock_div_jumpLabelPoint Z ℓ hq θ B hB hheight hwalk u
      (pos_of_pathJump_pos Z hu) hu1 i C hu hid hratio (hleft i C hu hid hratio)
      hlabel hZ1 hpos hj hafter hbefore).2.2

/-- The walk barrier and the lower point of a face window select a short child fringe. -/
private theorem eventually_child_clock_of_face_window (Z : D 1 ℝ)
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (hqtop : Tendsto q atTop atTop)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ)
    (hB : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (σ : ℕ → TimeChange 1)
    (hσ : JumpAligned (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) Z σ)
    (i : (k : ℕ) → Fin (q k)) {u r a c : unitInterval}
    (hi : ∀ᶠ k in atTop, walkVertexTime (i k) = σ k u)
    (hu : 0 < pathJump Z u)
    (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {ε H : ℝ} (hε : 0 < ε)
    (hua : u ≤ a) (hac : a < c) (hra : dist r a < ε / 2) (hrc : dist r c < ε / 2)
    (hH : Function.leftLim Z u < H) (hc : Z c < H)
    (hbarrier : ∀ t ∈ Icc u a, H < Z t) :
    ∀ᶠ k in atTop, ∃ j : {j : Fin (q k) // j.1 ≠ 0},
      let D := noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k)
      parentIndex D j = i k ∧ dist r (clockTime (vertexClock (hq k) D j.1)) < ε := by
  obtain ⟨m, hm, hZm⟩ := exists_eq_cadlagWindowInf Z hZ1 hpos hj hbefore
    (a := (u : ℝ)) (b := (a : ℝ)) ⟨u, le_rfl, hua⟩
  let η := min (ε / 16) (min (((c : ℝ) - a) / 8)
    (min ((H - max (Function.leftLim Z u) (Z c)) / 4) ((Z m - H) / 4)))
  have hη : 0 < η := lt_min (by positivity) (lt_min
    (div_pos (sub_pos.mpr (show (a : ℝ) < c from hac)) (by norm_num))
    (lt_min (div_pos (sub_pos.mpr (max_lt hH hc)) (by norm_num))
      (div_pos (sub_pos.mpr (hbarrier m hm)) (by norm_num))))
  have hηε : η ≤ ε / 16 := min_le_left _ _
  have hηac : η ≤ ((c : ℝ) - a) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hηlo : η ≤ (H - max (Function.leftLim Z u) (Z c)) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηhi : η ≤ (Z m - H) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqtop
  have hmesh : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  have hInvB : Tendsto (fun k => (1 : ℝ) / B k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  have hpoint := (finite_jump_matching hσ {u} (by simpa using hu.ne')).2.1 u (by simp)
  filter_upwards [hi, eventually_jumpAligned_close hσ hη,
    Metric.tendsto_nhds.mp hpoint.2.2.1 η hη, hInvB.eventually (Iio_mem_nhds hη),
    hmesh.eventually (Iio_mem_nhds hη), hheight.eventually (Iio_mem_nhds hη)]
    with k hki hclose hpre hBk hmk hhk
  let n := q k
  let D := noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k)
  let w := stepPath D.1.1.increments (B k)
  let p := i k
  let F := treeGridIndex n
  let W := D.1.1.lukasiewicz
  let R (j : ℕ) : ℝ := (W j : ℝ) / B k
  let e := F (σ k a)
  let d := F (σ k c)
  let K : ℤ := ⌊H * B k⌋
  have hn : (0 : ℝ) < n := by exact_mod_cast hq k
  have hlen : D.1.1.increments.length = n := D.1.1.length_increments.trans D.1.2
  have hp : F (σ k u) = p.1 + 1 := by
    rw [← hki]
    change ⌊(n : ℝ) * (((p.1 : ℝ) + 1) / n)⌋₊ = p.1 + 1
    rw [mul_div_cancel₀ _ hn.ne', ← Nat.cast_succ, Nat.floor_natCast]
  have hpe : p.1 < e := by
    have he := treeGridIndex_mono n ((σ k).monotone hua)
    change F (σ k u) ≤ e at he
    rw [hp] at he
    omega
  have hFn := treeGridIndex_div_bounds (hq k)
  have hd : d ≤ n := treeGridIndex_le n _
  have he_d : e + 1 < d := by
    have ha' := abs_lt.mp (hclose a).1
    have hc' := abs_lt.mp (hclose c).1
    have hh := (hFn (σ k a)).1
    have hD := (hFn (σ k c)).2
    change (e : ℝ) / n ≤ (σ k a : ℝ) at hh
    change (σ k c : ℝ) < (d : ℝ) / n + 1 / n at hD
    have hgap : (e : ℝ) / n + 1 / n < (d : ℝ) / n := by
      linarith [ha'.2, hc'.1]
    rw [← add_div] at hgap
    exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp hgap
  have hwgrid (t : unitInterval) : w t = R (F t) := by
    change ((D.1.1.increments.take
      ⌊(D.1.1.increments.length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) /
      B k = _
    rw [hlen]
    rfl
  have hpreK : W p.1 ≤ K := by
    rw [Real.dist_eq] at hpre
    change |Function.leftLim w (σ k u) - Function.leftLim Z u| < η at hpre
    rw [← hki, leftLim_stepPath_at_walkVertexTime D.1.1 D.1.2] at hpre
    change |R p.1 - Function.leftLim Z u| < η at hpre
    have hsmall : R p.1 ≤ H := by
      linarith [(abs_lt.mp hpre).2, le_max_left (Function.leftLim Z u) (Z c)]
    exact Int.le_floor.mpr ((div_le_iff₀ (hB k)).mp hsmall)
  have hhigh (j : ℕ) (hpj : p.1 < j) (hje : j ≤ e) : K < W j := by
    obtain ⟨t, ht, hEq⟩ := exists_time_of_treeGridIndex (hq k) ((σ k).monotone hua)
      (show F (σ k u) ≤ j by rw [hp]; exact Nat.succ_le_of_lt hpj) hje
    change F t = j at hEq
    let v := (σ k).symm t
    have hu' : u ≤ v := ((σ k).le_symm_apply).mpr ht.1
    have ha' : v ≤ a := ((σ k).symm_apply_le).mpr ht.2
    have hvt := (abs_lt.mp (hclose v).2).1
    change -η < w (σ k v) - Z v at hvt
    rw [show σ k v = t from (σ k).apply_symm_apply t, hwgrid, hEq] at hvt
    have hmin : Z m ≤ Z v := hZm.trans_le (cadlagWindowInf_le Z ⟨hu', ha'⟩)
    have hh : H < R j := by linarith only [hη, hηhi, hvt, hmin]
    exact_mod_cast (Int.floor_le (H * B k)).trans_lt ((lt_div_iff₀ (hB k)).mp hh)
  have hdrop : W d + 1 ≤ K := by
    have hh := (abs_lt.mp (hclose c).2).2
    change w (σ k c) - Z c < η at hh
    rw [hwgrid] at hh
    change R d - Z c < η at hh
    have hb : (1 : ℝ) / B k < η := hBk
    apply Int.le_floor.mpr
    push_cast
    apply (div_le_iff₀ (hB k)).mp
    rw [add_div]
    change R d + 1 / B k ≤ H
    linarith [le_max_right (Function.leftLim Z u) (Z c)]
  have hdpos : 0 < d := by omega
  have hletter : d - 1 < D.1.1.increments.length := by rw [hlen]; omega
  have hsum := List.sum_take_succ D.1.1.increments (d - 1) hletter
  rw [Nat.sub_add_cancel hdpos] at hsum
  change W d = W (d - 1) + _ at hsum
  have hge := PlaneTree.neg_one_le_increment D.1.1 (List.getElem_mem hletter)
  have hbeforeDrop : W (d - 1) ≤ K := by omega
  obtain ⟨j, hje, hjd, hparent, hdesc⟩ := exists_child_fringe_of_walk_drop D p
    hpe (show e < d - 1 by omega) (show d - 1 < d by omega) hd hpreK hhigh
    hbeforeDrop (show W d < K by omega)
  refine ⟨j, hparent, ?_⟩
  let x := vertexClock (hq k) D j.1
  have hx := vertexClock_mem_Icc_leftSubtreeSize (hq k) D j.1
  change _ ≤ x.1 ∧ x.1 ≤ _ at hx
  obtain ⟨T, hT⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D j.1))
  have hL := cornerHit_le_fringeEnd D j.1 hT
  have hDesc : descendantCount D j.1 = T.size - 1 := by
    simp only [descendantCount, hT, Option.getD_some]
  rw [hDesc] at hdesc
  have hTpos := PlaneTree.size_pos T
  have hlower : e ≤ x.1 + D.1.1.treeHeight := by omega
  have hupper : x.1 ≤ d := by omega
  have hheight' : (D.1.1.treeHeight : ℝ) / n < η := hhk
  have hmesh' : (1 : ℝ) / n < η := hmk
  have hlow : (e : ℝ) / n ≤ (x.1 : ℝ) / n + (D.1.1.treeHeight : ℝ) / n := by
    rw [← add_div]
    exact (div_le_div_iff_of_pos_right hn).2 (by exact_mod_cast hlower)
  have hup : (x.1 : ℝ) / n ≤ (d : ℝ) / n :=
    (div_le_div_iff_of_pos_right hn).2 (by exact_mod_cast hupper)
  have ha' := abs_lt.mp (hclose a).1
  have hc' := abs_lt.mp (hclose c).1
  have hFmin := (hFn (σ k a)).2
  have hFmax := (hFn (σ k c)).1
  rw [Subtype.dist_eq, Real.dist_eq] at hra hrc ⊢
  rw [coe_clockTime]
  change |(r : ℝ) - (x.1 : ℝ) / n| < ε
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hrc).1, hc'.2],
    by linarith [(abs_lt.mp hra).2, ha'.1]⟩



/-- Add the two representations of the root point and the degenerate chords at tree
vertices. These pairs allow approximation in the time square. -/
private def treeRelationWithVertices {n : ℕ} (θ : NoncrossingTree n) :
    Set (unitInterval × unitInterval) :=
  noncrossingTreeChordRelation θ ∪
    (Set.range (fun j : Fin n => (clockTime j, clockTime j)) ∪
      {(0, 1), (1, 0)})

private theorem treeRelationWithVertices_compacts {n : ℕ} (hn : 2 ≤ n)
    (θ : NoncrossingTree n) :
    codedCompactsOfRelation (treeRelationWithVertices θ) = noncrossingTreeCompacts θ := by
  apply NonemptyCompacts.ext
  change closure (codedSet (treeRelationWithVertices θ)) =
    closure (codedSet (noncrossingTreeChordRelation θ))
  congr 1
  ext z
  simp only [codedSet, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (hz | ⟨p, hp, hz⟩)
    · exact Or.inl hz
    rcases hp with hp | hp
    · exact Or.inr ⟨p, hp, hz⟩
    rcases hp with ⟨i, rfl⟩ | hp
    · let _ : n.AtLeastTwo := ⟨hn⟩
      obtain ⟨j, hj⟩ := θ.isTree.connected.preconnected.exists_adj_of_nontrivial i
      have he : s(i, j) ∈ θ.edges :=
        ((SimpleGraph.fromEdgeSet_adj (↑θ.edges : Set (Sym2 (Fin n)))).mp hj).1
      have hz' : z = boundaryPoint (clockTime i) := by
        apply Subtype.ext
        simpa [chord] using hz
      refine Or.inr ⟨(clockTime i, clockTime j), ⟨i, j, he, rfl⟩, ?_⟩
      rw [hz']
      exact left_mem_segment ℝ _ _
    · have hp' : p = ((0 : unitInterval), 1) ∨ p = (1, 0) := by simpa using hp
      rcases hp' with rfl | rfl
      · exact Or.inl (by simpa only [chord, ← boundaryPoint_zero_eq_one] using hz)
      · exact Or.inl (by simpa only [chord, ← boundaryPoint_zero_eq_one] using hz)
  · rintro (hz | ⟨p, hp, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨p, Or.inl hp, hz⟩

private theorem nonCrossingFamily_treeRelationWithVertices {n : ℕ} (θ : NoncrossingTree n) :
    NonCrossingFamily (treeRelationWithVertices θ) := by
  have hdegenerate {p : unitInterval × unitInterval}
      (hp : p ∈ Set.range (fun j : Fin n => (clockTime j, clockTime j)) ∪
        ({(0, 1), (1, 0)} : Set (unitInterval × unitInterval)))
      (q : unitInterval × unitInterval) :
      NonCrossingPair p q := by
    rcases hp with ⟨j, rfl⟩ | hp
    · exact nonCrossingPair_diagonal_left (clockTime j) q
    · have hp' : p = ((0 : unitInterval), 1) ∨ p = (1, 0) := by simpa using hp
      rcases hp' with rfl | rfl <;>
        simpa only [NonCrossingPair, chord, openChord, ← boundaryPoint_zero_eq_one] using
          nonCrossingPair_diagonal_left 0 q
  intro p hp q hq
  rcases hp with hp | hp
  · rcases hq with hq | hq
    · exact nonCrossingFamily_noncrossingTreeChordRelation θ p hp q hq
    · exact (hdegenerate hq p).symm
  · exact hdegenerate hp q

private theorem approximates_tree_vertex_diagonal {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (hqtop : Tendsto q atTop atTop) (θ : (k : ℕ) → NoncrossingTree (q k))
    (u : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ z ∈ treeRelationWithVertices (θ k), dist (u, u) z < ε := by
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqtop
  have hmesh : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  filter_upwards [hmesh.eventually (Iio_mem_nhds hε)] with k hk
  let n := q k
  let i : Fin n := ⟨min (treeGridIndex n u) (n - 1), by
    have := hq k
    exact (min_le_right _ _).trans_lt (by omega)⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast hq k
  have hu : (u : ℝ) - 1 / n ≤ (i.1 : ℝ) / n ∧ (i.1 : ℝ) / n ≤ u := by
    have hF := treeGridIndex_div_bounds (hq k) u
    by_cases hi : treeGridIndex n u ≤ n - 1
    · have hv : i.1 = treeGridIndex n u := min_eq_left hi
      rw [hv]
      exact ⟨by linarith [hF.2], hF.1⟩
    · have hFn : treeGridIndex n u = n := by
        have := treeGridIndex_le n u
        omega
      have hi' : i.1 = n - 1 := min_eq_right (by omega)
      rw [hi']
      have hne : (n : ℝ) ≠ 0 := hn.ne'
      have heq : ((n - 1 : ℕ) : ℝ) / n = 1 - 1 / (n : ℝ) := by
        rw [Nat.cast_sub (hq k), Nat.cast_one, sub_div, div_self hne]
      have hu1 : (u : ℝ) = 1 := by
        rw [hFn, div_self hne] at hF
        exact le_antisymm u.2.2 hF.1
      rw [heq, hu1]
      exact ⟨le_rfl, sub_le_self _ (by positivity)⟩
  have hdist : dist u (clockTime i) < ε := by
    rw [Subtype.dist_eq, Real.dist_eq, coe_clockTime, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact (show (u : ℝ) - i.1 / (n : ℝ) ≤ 1 / (n : ℝ) by linarith [hu.1]).trans_lt hk
  exact ⟨(clockTime i, clockTime i), Or.inr (Or.inl ⟨i, rfl⟩),
    by rw [Prod.dist_eq]; exact max_lt hdist hdist⟩
private theorem approxFans
    (Z : D 1 ℝ)
    (ℓ : unitInterval → unitInterval) {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ)
    (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop (𝓝 Z))
    (hleft : ∀ s : unitInterval, 0 < s → s < 1 →
      ∀ (i : (k : ℕ) → Fin (q k)) (c : ℝ), 0 < c →
      Tendsto (fun k => ((i k : ℕ) : ℝ) / q k) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun k => (childCount (hq k) (θ k) (i k) : ℝ) / B k) atTop (𝓝 c) →
      Tendsto (fun k => (leftCount (hq k) (θ k) (i k) : ℝ) / childCount (hq k) (θ k) (i k))
        atTop (𝓝 (ℓ s : ℝ)))
    (hlabel : ∀ u, 0 < pathJump Z u → ¬ IsLocalMin Z (jumpLabelPoint Z u (ℓ u)))
    (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hqtop : Tendsto q atTop atTop) (hBtop : Tendsto B atTop atTop) :
    ApproximatesRelation (faceFanRelation Z ℓ) (fun k => treeRelationWithVertices (θ k)) := by
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  have hparent (u : unitInterval) (hu : 0 < pathJump Z u) :
      ∃ i : (k : ℕ) → Fin (q k), Tendsto q atTop atTop ∧ Tendsto B atTop atTop ∧
        (∀ᶠ k in atTop, walkVertexTime (i k) = σ k u) ∧
        Tendsto (fun k =>
          clockTime (vertexClock (hq k) (noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k))
            (i k))) atTop (𝓝 (jumpLabelPoint Z u (ℓ u))) := by
    have hu0 := pos_of_pathJump_pos Z hu
    have hu1 : u < 1 := by
      by_contra! h
      have heq : u = 1 := top_unique h
      rw [heq, pathJump, cadlag_leftLim_one_eq Z hZ1 hZpos hjump, sub_self] at hu
      exact (lt_irrefl _) hu
    exact cadlag_matched_parent_clock Z ℓ hq θ B hB hheight hqtop hBtop hwalk hZ1 hZpos hjump
      hafter hbefore σ hσ u hu hu1 (hlabel u hu) (hleft u hu0 hu1)
  rintro p ⟨u, hu, r, hr, hpair⟩ ε hε
  obtain ⟨i, _, hBtop, hi, hc⟩ := hparent u hu
  obtain ⟨a, c, hua, hac, hra, hrc, H, hH, hlow, hhigh⟩ :=
    exists_faceBoundary_drop_window Z hZ1 hZpos hjump hmin hafter hbefore hu hr
      (half_pos hε)
  filter_upwards [eventually_child_clock_of_face_window Z hq hqtop θ B hB hBtop
    hheight σ hσ i hi hu hZ1 hZpos hjump hbefore hε hua hac hra hrc hH hlow hhigh,
    Metric.tendsto_nhds.mp hc ε hε] with k hk hp
  let D := noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k)
  obtain ⟨j, hj, hdistj⟩ := hk
  have hedge : s(vertexClock (hq k) D j.1, vertexClock (hq k) D (parentIndex D j)) ∈
      (leftCornerInverse (hq k) D).edges :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  rw [hj] at hedge
  have he : s(vertexClock (hq k) D j.1, vertexClock (hq k) D (i k)) ∈ (θ k).edges := by
    simpa only [D, leftCornerInverse_noncrossingTreeEquiv] using hedge
  rw [dist_comm] at hp
  rcases hpair with rfl | rfl
  · exact ⟨_, Or.inl ⟨_, _, Sym2.eq_swap ▸ he, rfl⟩, max_lt hp hdistj⟩
  · exact ⟨_, Or.inl ⟨_, _, he, rfl⟩, max_lt hdistj hp⟩

/-- Margins for selecting a common ancestor and separating its two chains of corner times. -/
structure ReturnWindow (Z : D 1 ℝ) (s t : unitInterval) (ε : ℝ) where
  a₀ : unitInterval
  a : unitInterval
  e : unitInterval
  b : unitInterval
  c : unitInterval
  y : unitInterval
  d : unitInterval
  ha : a₀ < a
  hae : a < e
  heb : e < b
  hbc : b ≤ c
  hcy : c ≤ y
  hyd : y < d
  leftStart : dist s a₀ < ε / 2
  leftEnd : dist s b < ε / 2
  rightStart : dist t c < ε / 2
  rightEnd : dist t d < ε / 2
  δ : ℝ
  M : ℝ
  H : ℝ
  A : ℝ
  C : ℝ
  δpos : 0 < δ
  before : Z a₀ < M - δ
  above : ∀ u ∈ Icc a y, M + δ ≤ Z u
  after : ∀ u ∈ Ioc a₀ a, M - δ ≤ Z u → Z d + 2 * δ < Function.leftLim Z u
  barrier : ∀ u ∈ Icc b c, H + δ < Z u
  lowLeft : ∀ u ∈ Icc a e, Z u ≤ A
  lowRight : Z y ≤ C
  postLeft : ∀ u ∈ Ioc a₀ e, Function.leftLim Z u ≤ A + 2 * δ → Z u ≤ H - δ
  postRight : ∀ u ∈ Ioc a₀ d, Function.leftLim Z u ≤ C + 2 * δ → Z u ≤ H - δ

private theorem abs_leftLim_aligned_le {u Z : D 1 ℝ} (σ : TimeChange 1)
    {r : unitInterval} (hr : 0 < r) {η : ℝ}
    (h : ∀ v, |u (σ v) - Z v| ≤ η) :
    |Function.leftLim u (σ r) - Function.leftLim Z r| ≤ η := by
  let _ : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
  have ht : Tendsto σ (𝓝[<] r) (𝓝[<] (σ r)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨σ.continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact σ.strictMono hv
  exact le_of_tendsto
    ((((isCadlag u).tendsto_nhdsLT_leftLim (σ r)).comp ht).sub
      ((isCadlag Z).tendsto_nhdsLT_leftLim r)).abs (Eventually.of_forall h)

/-- Transfer a return window to the discrete walk under jump alignment. -/
theorem eventually_edge_of_returnWindow {Z : D 1 ℝ}
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (hqtop : Tendsto q atTop atTop)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ) (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    {σ : ℕ → TimeChange 1}
    (hσ : JumpAligned (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) Z σ)
    {s t : unitInterval} {ε : ℝ} (hε : 0 < ε) (w : ReturnWindow Z s t ε) :
    ∀ᶠ k in atTop, ∃ z ∈ noncrossingTreeChordRelation (θ k), dist (s, t) z < ε := by
  let ρ := min w.δ (min (ε / 8) (min (((w.a : ℝ) - w.a₀) / 5)
    (min (((w.e : ℝ) - w.a) / 5) (min (((w.d : ℝ) - w.y) / 5) (((w.b : ℝ) - w.e) / 5)))))
  have hρ : 0 < ρ := by
    refine lt_min w.δpos (lt_min (by positivity) (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))))
    · exact div_pos (sub_pos.mpr w.ha) (by norm_num)
    · exact div_pos (sub_pos.mpr w.hae) (by norm_num)
    · exact div_pos (sub_pos.mpr w.hyd) (by norm_num)
    · exact div_pos (sub_pos.mpr w.heb) (by norm_num)
  have hρδ : ρ ≤ w.δ := min_le_left _ _
  have hρε : ρ ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρa : ρ ≤ ((w.a : ℝ) - w.a₀) / 5 := by dsimp [ρ]; grind
  have hρe : ρ ≤ ((w.e : ℝ) - w.a) / 5 := by dsimp [ρ]; grind
  have hρd : ρ ≤ ((w.d : ℝ) - w.y) / 5 := by dsimp [ρ]; grind
  have hρb : ρ ≤ ((w.b : ℝ) - w.e) / 5 := by dsimp [ρ]; grind
  have hmesh : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hqtop)
  filter_upwards [eventually_jumpAligned_close hσ hρ, hmesh.eventually (Iio_mem_nhds hρ),
    hheight.eventually (Iio_mem_nhds hρ)] with k hclose hm hh
  let n := q k
  let D := noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k)
  let W := D.1.1.lukasiewicz
  let R (i : ℕ) : ℝ := (W i : ℝ) / B k
  let F (u : unitInterval) := treeGridIndex n (σ k u)
  have hn : (0 : ℝ) < n := by exact_mod_cast hq k
  have hmesh' : (1 : ℝ) / n < ρ := hm
  have hheight' : (D.1.1.treeHeight : ℝ) / n < ρ := hh
  have hF (u : unitInterval) : (u : ℝ) - 2 * ρ < (F u : ℝ) / n ∧
      (F u : ℝ) / n < (u : ℝ) + ρ := by
    have hg := treeGridIndex_div_bounds (hq k) (σ k u)
    have ht := abs_lt.mp (hclose u).1
    change (F u : ℝ) / n ≤ (σ k u : ℝ) ∧
      (σ k u : ℝ) < (F u : ℝ) / n + 1 / n at hg
    exact ⟨by linarith [hg.2, ht.1], by linarith [hg.1, ht.2]⟩
  have hmono : Monotone F := (treeGridIndex_mono n).comp (σ k).monotone
  have hlen : D.1.1.increments.length = n := D.1.1.length_increments.trans D.1.2
  let step := stepPath D.1.1.increments (B k)
  have hR (u : unitInterval) : |R (F u) - Z u| < ρ := by
    have h := (hclose u).2
    change |((D.1.1.increments.take
      ⌊(D.1.1.increments.length : ℝ) * (σ k u : ℝ)⌋₊).sum : ℝ) / B k - Z u| < ρ at h
    rwa [hlen] at h
  have sampled {u v : unitInterval} (huv : u ≤ v) {j : ℕ} (hu : F u ≤ j)
      (hv : j ≤ F v) : ∃ r ∈ Icc u v, F r = j := by
    obtain ⟨r, hr, he⟩ := exists_time_of_treeGridIndex (hq k) ((σ k).monotone huv) hu hv
    exact ⟨(σ k).symm r, ⟨((σ k).le_symm_apply).mpr hr.1,
      ((σ k).symm_apply_le).mpr hr.2⟩, by simpa [F] using he⟩
  have oneSided {u v : unitInterval} {j : ℕ} (hu : F u ≤ j) (hv : j < F v) :
      ∃ r ∈ Ioc u v, |R j - Function.leftLim Z r| ≤ ρ ∧ |R (j + 1) - Z r| < ρ := by
    have hj : j < n := hv.trans_le (treeGridIndex_le n _)
    let i : Fin n := ⟨j, hj⟩
    let r := (σ k).symm (walkVertexTime i)
    have hgrid : treeGridIndex n (walkVertexTime i) = j + 1 := by
      change ⌊(n : ℝ) * (((j : ℝ) + 1) / n)⌋₊ = j + 1
      rw [mul_div_cancel₀ _ hn.ne', ← Nat.cast_succ, Nat.floor_natCast]
    have hur : u < r := by
      apply lt_of_not_ge
      intro h
      have hz := treeGridIndex_mono n ((σ k).monotone h)
      have hr : σ k r = walkVertexTime i := (σ k).apply_symm_apply _
      rw [hr, hgrid] at hz
      change F u ≤ j at hu
      change j + 1 ≤ F u at hz
      omega
    have hrv : r ≤ v := by
      apply ((σ k).symm_apply_le).mpr
      change ((j : ℝ) + 1) / n ≤ (σ k v : ℝ)
      have hle : (j : ℝ) + 1 ≤ (F v : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hv
      exact ((div_le_div_iff_of_pos_right hn).2 hle).trans
        (treeGridIndex_div_bounds (hq k) (σ k v)).1
    have he : σ k r = walkVertexTime i := (σ k).apply_symm_apply _
    have hl := abs_leftLim_aligned_le (u := step) (Z := Z) (σ k)
      (bot_le.trans_lt hur) (fun v => (hclose v).2.le)
    rw [he, leftLim_stepPath_at_walkVertexTime D.1.1 D.1.2] at hl
    have hf : F r = j + 1 := by dsimp [F]; rw [he, hgrid]
    exact ⟨r, ⟨hur, hrv⟩, hl, hf ▸ hR r⟩
  have hA : F w.a₀ < F w.a := by
    have h : (F w.a₀ : ℝ) / n < (F w.a : ℝ) / n := by
      linarith [(hF w.a₀).2, (hF w.a).1]
    exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp h
  have hDY : F w.y < F w.d := by
    have h : (F w.y : ℝ) / n < (F w.d : ℝ) / n := by
      linarith [(hF w.y).2, (hF w.d).1]
    exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp h
  have hH : D.1.1.treeHeight < F w.e - F w.a := by
    have h : (D.1.1.treeHeight : ℝ) / n + (F w.a : ℝ) / n < (F w.e : ℝ) / n := by
      linarith [(hF w.a).2, (hF w.e).1]
    rw [← add_div] at h
    have he : D.1.1.treeHeight + F w.a < F w.e := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp h
    omega
  have hEB : F w.e < F w.b := by
    have h : (F w.e : ℝ) / n < (F w.b : ℝ) / n := by
      linarith [(hF w.e).2, (hF w.b).1]
    exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp h
  have hEY : F w.e < F w.y := hEB.trans_le (hmono (w.hbc.trans w.hcy))
  let m : ℤ := ⌈w.M * B k⌉
  let H : ℤ := ⌊w.H * B k⌋
  have hm' (i : ℕ) : m ≤ W i ↔ w.M ≤ R i :=
    Int.ceil_le.trans (le_div_iff₀ (hB k)).symm
  have hbefore : W (F w.a₀) < m := Int.lt_ceil.mpr <| (div_lt_iff₀ (hB k)).mp (by
    linarith [(abs_lt.mp (hR w.a₀)).2, w.before])
  have hwindow (i : ℕ) (hi : F w.a ≤ i) (hiy : i ≤ F w.y) : m ≤ W i := by
    obtain ⟨u, hu, he⟩ := sampled (w.hae.le.trans (w.heb.le.trans (w.hbc.trans w.hcy))) hi hiy
    rw [← he, hm']
    linarith [(abs_lt.mp (hR u)).1, w.above u hu]
  have hafter (i : ℕ) (hi : F w.a₀ ≤ i) (hia : i < F w.a) (h : m ≤ W (i + 1)) :
      W (F w.d) < W i := by
    obtain ⟨r, hr, hpre, hpost⟩ := oneSided hi hia
    rw [hm'] at h
    have hd := w.after r hr (by linarith [(abs_lt.mp hpost).2])
    have hdrop : R (F w.d) < R i := by
      linarith [(abs_lt.mp (hR w.d)).2, (abs_le.mp hpre).1]
    exact_mod_cast (div_lt_div_iff_of_pos_right (hB k)).mp hdrop
  have hbarrier (i : ℕ) (hi : F w.b < i) (hic : i < F w.c + 1) : H < W i := by
    obtain ⟨u, hu, he⟩ := sampled w.hbc hi.le (Nat.lt_succ_iff.mp hic)
    have hw : w.H < R i := by
      rw [← he]
      linarith [(abs_lt.mp (hR u)).1, w.barrier u hu]
    exact_mod_cast (Int.floor_le (w.H * B k)).trans_lt ((lt_div_iff₀ (hB k)).mp hw)
  have hpost (i : ℕ) (hi : F w.a₀ ≤ i) (hiy : i ≤ F w.y)
      (hlow : W i ≤ W (F w.y) ∨ ∃ j, F w.a ≤ j ∧ j < F w.e ∧ i ≤ j ∧ W i ≤ W j) :
      W (i + 1) ≤ H := by
    have hc : ∀ {j}, W i ≤ W j → R i ≤ R j := fun hj =>
      (div_le_div_iff_of_pos_right (hB k)).2 (by exact_mod_cast hj)
    suffices h : R (i + 1) ≤ w.H from Int.le_floor.mpr ((div_le_iff₀ (hB k)).mp h)
    rcases hlow with hy | ⟨j, hj, hje, hijIndex, hij⟩
    · obtain ⟨r, hr, hpre, hpost⟩ := oneSided hi (hiy.trans_lt hDY)
      have hz := w.postRight r hr (by
        linarith [hc hy, (abs_le.mp hpre).1, (abs_lt.mp (hR w.y)).2, w.lowRight])
      linarith [(abs_lt.mp hpost).2]
    · obtain ⟨u, hu, he⟩ := sampled w.hae.le hj hje.le
      obtain ⟨r, hr, hpre, hpost⟩ := oneSided hi (lt_of_le_of_lt hijIndex hje)
      have hz := w.postLeft r hr (by
        have h := hc hij
        rw [← he] at h
        linarith [h, (abs_le.mp hpre).1, (abs_lt.mp (hR u)).2, w.lowLeft u hu])
      linarith [(abs_lt.mp hpost).2]
  obtain ⟨u, v, huv, hu₁, hu₂, hv₁, hv₂⟩ :=
    exists_edge_of_walk_window (hq k) D hA hEB.le
      ((hmono w.hbc).trans_lt (Nat.lt_succ_self _))
      (Nat.succ_le_succ (hmono w.hcy)) hEY hDY
      (treeGridIndex_le n _) hH m H hbefore hwindow hafter hbarrier hpost
  have huv' : s(u, v) ∈ (θ k).edges := by
    simpa only [D, leftCornerInverse_noncrossingTreeEquiv] using huv
  refine ⟨(clockTime u, clockTime v), ⟨u, v, huv', rfl⟩, ?_⟩
  have lower {z : unitInterval} {i : Fin n} (hi : F z - D.1.1.treeHeight ≤ i.1) :
      (z : ℝ) < (i.1 : ℝ) / n + 3 * ρ := by
    have hNat : F z ≤ i.1 + D.1.1.treeHeight := by omega
    have hle := (div_le_div_iff_of_pos_right hn).2
      (show (F z : ℝ) ≤ (i.1 : ℝ) + D.1.1.treeHeight by exact_mod_cast hNat)
    rw [add_div] at hle
    linarith [(hF z).1]
  have upper {z : unitInterval} {i : Fin n} (hi : i.1 ≤ F z) :
      (i.1 : ℝ) / n < (z : ℝ) + ρ :=
    (((div_le_div_iff_of_pos_right hn).2 (by exact_mod_cast hi))).trans_lt (hF z).2
  have hv₁' : F w.c - D.1.1.treeHeight ≤ v.1 := by omega
  have ha := w.leftStart
  have hb := w.leftEnd
  have hc := w.rightStart
  have hd := w.rightEnd
  rw [Subtype.dist_eq, Real.dist_eq] at ha hb hc hd
  rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, coe_clockTime, coe_clockTime]
  exact ⟨abs_lt.mpr ⟨by linarith [upper hu₂, (abs_lt.mp hb).1],
      by linarith [lower hu₁, (abs_lt.mp ha).2]⟩,
    abs_lt.mpr ⟨by linarith [upper hv₂.le, (abs_lt.mp hd).1],
      by linarith [lower hv₁', (abs_lt.mp hc).2]⟩⟩

/-- The diagonal, root pair, and ordered first-return approximations generate the base relation. -/
private theorem approxReturns_of_ordered {Z : D 1 ℝ}
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (hqtop : Tendsto q atTop atTop)
    (θ : (k : ℕ) → NoncrossingTree (q k))
    (hreturn : ∀ {s t : unitInterval}, IsFirstReturn Z s t →
      (s, t) ≠ ((0 : unitInterval), 1) → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ k in atTop, ∃ z ∈ noncrossingTreeChordRelation (θ k), dist (s, t) z < ε) :
    ApproximatesRelation (cadlagChordRelation Z) (fun k => treeRelationWithVertices (θ k)) := by
  have ordered {s t : unitInterval} (h : IsFirstReturn Z s t) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, ∃ z ∈ treeRelationWithVertices (θ k), dist (s, t) z < ε := by
    by_cases hroot : (s, t) = ((0 : unitInterval), 1)
    · exact Eventually.of_forall fun k =>
        ⟨(s, t), Or.inr (Or.inr (by simp [hroot])), by simpa using hε⟩
    · exact (hreturn h hroot hε).mono fun _ ⟨z, hz, hd⟩ => ⟨z, Or.inl hz, hd⟩
  rintro ⟨s,t⟩ (h | h | h) ε hε
  · change s = t at h
    subst t
    exact approximates_tree_vertex_diagonal hq hqtop θ s hε
  · exact ordered h ε hε
  · filter_upwards [ordered h ε hε] with k hk
    obtain ⟨⟨u,v⟩, hz, hd⟩ := hk
    refine ⟨(v,u), ?_, by simpa only [Prod.dist_eq, max_comm] using hd⟩
    rcases hz with ⟨a,b,he,hab⟩ | ⟨j,hj⟩ | hz
    · cases hab
      exact Or.inl ⟨b, a, Sym2.eq_swap ▸ he, rfl⟩
    · cases hj
      exact Or.inr (Or.inl ⟨j,rfl⟩)
    · have hp : (u,v) = ((0 : unitInterval), 1) ∨ (u,v) = (1, 0) := by simpa using hz
      rcases hp with he | he <;> cases he <;> exact Or.inr (Or.inr (by simp))

/-- Ordered first-return approximation and fan approximation give compact convergence by maximality. -/
theorem tendsto_of_ordered_returns {Z : D 1 ℝ} (hZ : IsCodingPath Z)
    (ℓ : unitInterval → unitInterval)
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (hqtop : Tendsto q atTop atTop)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ)
    (hB : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop (𝓝 Z))
    (hleft : ∀ s : unitInterval, 0 < s → s < 1 →
      ∀ (i : (k : ℕ) → Fin (q k)) (c : ℝ), 0 < c →
      Tendsto (fun k => ((i k : ℕ) : ℝ) / q k) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun k => (childCount (hq k) (θ k) (i k) : ℝ) / B k) atTop (𝓝 c) →
      Tendsto (fun k => (leftCount (hq k) (θ k) (i k) : ℝ) / childCount (hq k) (θ k) (i k))
        atTop (𝓝 (ℓ s : ℝ)))
    (hspecial : ∀ s, 0 < pathJump Z s → ¬ IsLocalMin Z (jumpLabelPoint Z s (ℓ s)))
    (hreturn : ∀ {s t : unitInterval}, IsFirstReturn Z s t →
      (s, t) ≠ ((0 : unitInterval), 1) → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ k in atTop, ∃ z ∈ noncrossingTreeChordRelation (θ k), dist (s, t) z < ε) :
    Tendsto (fun k => noncrossingTreeCompacts (θ k)) atTop (𝓝 (triangulatedCompacts Z ℓ)) := by
  have hbase := approxReturns_of_ordered hq hqtop θ hreturn
  have hfan := approxFans Z ℓ hq θ B hB hheight hwalk hleft hspecial hZ.one hZ.pos
    hZ.jump_nonneg hZ.h1 hZ.h2 hZ.h3 hqtop hBtop
  have happrox : ApproximatesRelation (triangulatedChordRelation Z ℓ)
      (fun k => treeRelationWithVertices (θ k)) := by
    intro p hp
    exact hp.elim (hbase p) (hfan p)
  have hlim := tendsto_codedCompactsOfRelation_of_maximal
    (fun k => treeRelationWithVertices (θ k)) (triangulatedChordRelation Z ℓ) happrox
    (fun k => nonCrossingFamily_treeRelationWithVertices (θ k))
    (triangulatedCompacts_maximal Z hZ.zero hZ.one hZ.pos hZ.jump_nonneg
      hZ.h1 hZ.h2 hZ.h3 hZ.h4 ℓ)
  apply hlim.congr'
  filter_upwards [hqtop.eventually_ge_atTop 2] with k hk
  exact treeRelationWithVertices_compacts hk (θ k)

end

end TriangulatingStableLaminations.Proofs.N10
