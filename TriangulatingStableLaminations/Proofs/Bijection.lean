/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import TriangulatingStableLaminations.StatementDefs
public import BGW.Laminations.NoncrossingTreeCodingAux
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.List.GetD
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Proofs: Proposition 2.1 and Lemma 4.5
-/

public section

open Set
open BGW BGW.Laminations BGW.Combinatorics.NonCrossingTree

namespace TriangulatingStableLaminations.Proofs

/-- Proposition 2.1: the left-corner construction is a bijection. -/
theorem proposition2_1 (n : ℕ) :
    Function.Bijective (decoration : NoncrossingTree n → DecoratedPlaneTree n) := by
  cases n with
  | zero =>
      have : IsEmpty (NoncrossingTree 0) :=
        ⟨fun θ => (Nat.ne_of_gt (size_pos θ)) rfl⟩
      have : IsEmpty (DecoratedPlaneTree 0) := ⟨fun D => by
        have hsize := D.1.2
        have hpos := PlaneTree.size_pos D.1.1
        omega⟩
      exact ⟨isEmptyElim, isEmptyElim⟩
  | succ n =>
      have hfun : (decoration : NoncrossingTree (n + 1) → DecoratedPlaneTree (n + 1)) =
          noncrossingTreeEquiv_decoratedPlaneTree (Nat.zero_lt_succ n) := by
        funext θ
        rw [decoration]
      rw [hfun]
      exact (noncrossingTreeEquiv_decoratedPlaneTree (Nat.zero_lt_succ n)).bijective

private theorem vertexClock_bijective' {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n) :
    Function.Bijective (vertexClock hn D) := by
  classical
  cases n with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          constructor
          · intro i j _
            exact Fin.ext (by omega)
          · intro x
            exact ⟨⟨0, hn⟩, Fin.ext (by omega)⟩
      | succ m =>
          apply Function.Surjective.bijective_of_finite
          intro x
          obtain ⟨y, hxy⟩ :=
            (leftCornerInverse hn D).isTree.connected.preconnected.exists_adj_of_nontrivial x
          change (chordGraph (leftCornerEdges hn D)).Adj x y at hxy
          rcases Finset.mem_image.mp hxy.1 with ⟨i, _, hs⟩
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨hx, _⟩ | ⟨_, hx⟩
          · exact ⟨i.1, hx⟩
          · exact ⟨parentIndex D i, hx⟩

private theorem getElem?_vertices_eq_vertexAddress {n : ℕ} (D : DecoratedPlaneTree n)
    (i : Fin n) : D.1.1.vertices[i.1]? = some (vertexAddress D i) := by
  have hi : i.1 < D.1.1.vertices.length := by
    rw [PlaneTree.length_vertices, D.1.2]
    exact i.2
  rw [List.getElem?_eq_getElem, vertexAddress, List.getD_eq_getElem _ _ hi]

private theorem vertexAddress_injective' {n : ℕ} (D : DecoratedPlaneTree n) :
    Function.Injective (vertexAddress D) := by
  intro i j h
  apply Fin.ext
  have hi := getElem?_vertices_eq_vertexAddress D i
  have hj := getElem?_vertices_eq_vertexAddress D j
  rw [h] at hi
  exact (PlaneTree.nodup_vertices D.1.1).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hi).1 (hi.trans hj.symm)

private theorem vertexAddress_root' {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n)
    (hi : i.1 = 0) : vertexAddress D i = [] := by
  have h := getElem?_vertices_eq_vertexAddress D i
  have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
  rw [hi0] at h ⊢
  have hz : D.1.1.vertices[0]? = some ([] : List ℕ) := by
    cases D.1.1 with
    | node ts => simp [PlaneTree.vertices_node]
  exact (Option.some.inj (hz.symm.trans h)).symm

private theorem vertexAddress_parentIndex' {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    vertexAddress D (parentIndex D i) = (vertexAddress D i.1).dropLast := by
  have hu : D.1.1.IsVertex (vertexAddress D i.1) :=
    (PlaneTree.mem_vertices_iff D.1.1 _).mp
      (List.mem_of_getElem? (getElem?_vertices_eq_vertexAddress D i.1))
  have hp : D.1.1.IsVertex (vertexAddress D i.1).dropLast := by
    obtain ⟨r, hr⟩ := List.dropLast_prefix (vertexAddress D i.1)
    exact PlaneTree.IsVertex.prefix (hr ▸ hu)
  have hmem := (PlaneTree.mem_vertices_iff D.1.1 _).mpr hp
  have hget := getElem?_vertices_eq_vertexAddress D (parentIndex D i)
  rw [parentIndex_val, List.getElem?_idxOf hmem] at hget
  exact (Option.some.inj hget).symm

private theorem parent_address_append' {n : ℕ} (D : DecoratedPlaneTree n)
    (i : {i : Fin n // i.1 ≠ 0}) :
    ∃ a, vertexAddress D i.1 = vertexAddress D (parentIndex D i) ++ [a] := by
  have hne : vertexAddress D i.1 ≠ [] := by
    intro h
    let z : Fin n := ⟨0, by omega⟩
    have heq : i.1 = z := vertexAddress_injective' D
      (h.trans (vertexAddress_root' D z rfl).symm)
    exact i.2 (congrArg Fin.val heq)
  refine ⟨(vertexAddress D i.1).getLast hne, ?_⟩
  rw [vertexAddress_parentIndex']
  exact (List.dropLast_concat_getLast hne).symm

private theorem nonroot_of_vertexAddress_append {n : ℕ} (D : DecoratedPlaneTree n)
    {j : Fin n} {_u : List ℕ} {k : ℕ} (h : vertexAddress D j = _u ++ [k]) : j.1 ≠ 0 := by
  intro hj
  have hroot := vertexAddress_root' D j hj
  rw [hroot] at h
  simp at h

private theorem parentIndex_eq_of_vertexAddress {n : ℕ} (D : DecoratedPlaneTree n)
    {i j : Fin n} {k : ℕ} (hj : j.1 ≠ 0)
    (h : vertexAddress D j = vertexAddress D i ++ [k]) :
    parentIndex D ⟨j, hj⟩ = i := by
  apply vertexAddress_injective' D
  rw [vertexAddress_parentIndex', h]
  simp

private theorem edge_iff_vertexAddress {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (a b : Fin n) : s(a, b) ∈ (leftCornerInverse hn D).edges ↔
      ∃ (i j : Fin n) (u : List ℕ) (k : ℕ), D.1.1.vertices[(i : ℕ)]? = some u ∧
        D.1.1.vertices[(j : ℕ)]? = some (u ++ [k]) ∧
          s(a, b) = s(vertexClock hn D i, vertexClock hn D j) := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨q, _, hs⟩
    obtain ⟨k, hk⟩ := parent_address_append' D q
    apply Exists.intro (parentIndex D q)
    apply Exists.intro q.1
    apply Exists.intro (vertexAddress D (parentIndex D q))
    apply Exists.intro k
    refine ⟨getElem?_vertices_eq_vertexAddress D (parentIndex D q), ?_, hs.symm.trans Sym2.eq_swap⟩
    exact (getElem?_vertices_eq_vertexAddress D q.1).trans (congrArg some hk)
  · rintro ⟨i, j, u, k, hi, hj, hs⟩
    have hui : vertexAddress D i = u :=
      Option.some.inj ((getElem?_vertices_eq_vertexAddress D i).symm.trans hi)
    have haddr : vertexAddress D j = vertexAddress D i ++ [k] := by
      have huj := Option.some.inj ((getElem?_vertices_eq_vertexAddress D j).symm.trans hj)
      rwa [← hui] at huj
    have hj0 := nonroot_of_vertexAddress_append D haddr
    have hp := parentIndex_eq_of_vertexAddress D hj0 haddr
    rw [hs, Sym2.eq_swap]
    change s(vertexClock hn D j, vertexClock hn D i) ∈ leftCornerEdges hn D
    rw [← hp]
    exact Finset.mem_image.mpr ⟨⟨j, hj0⟩, Finset.mem_univ _, rfl⟩

private theorem isShapeLabelling_leftCornerInverse {n : ℕ} (hn : 0 < n)
    (D : DecoratedPlaneTree n) :
    IsShapeLabelling (leftCornerInverse hn D) D.1.1 (vertexClock hn D) := by
  classical
  have hgeom := shape_geometric hn (leftCornerInverse hn D)
  simp only [noncrossingTreeEquiv_leftCornerInverse] at hgeom
  unfold IsShapeLabelling
  refine ⟨D.1.2, vertexClock_bijective' hn D, ?_, ?_, ?_⟩
  · intro i hi
    have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    rw [hi0]
    exact congrArg Fin.val hgeom.1
  · exact edge_iff_vertexAddress hn D
  · intro i p j j' u k k' hi hp hj hj' hkk'
    have hui : vertexAddress D i = u :=
      Option.some.inj ((getElem?_vertices_eq_vertexAddress D i).symm.trans hi)
    have hvj : vertexAddress D j = u ++ [k] :=
      Option.some.inj ((getElem?_vertices_eq_vertexAddress D j).symm.trans hj)
    have hvj' : vertexAddress D j' = u ++ [k'] :=
      Option.some.inj ((getElem?_vertices_eq_vertexAddress D j').symm.trans hj')
    rcases hp with ⟨hu, hpi⟩ | ⟨hu, hp⟩
    · have hui0 : vertexAddress D i = [] := hui.trans hu
      have hvj0 : vertexAddress D j = [k] := by simpa [hu] using hvj
      have hvj0' : vertexAddress D j' = [k'] := by simpa [hu] using hvj'
      rw [hpi]
      let z : Fin n := ⟨0, hn⟩
      have hi0 : i.1 = 0 := by
        have hiz : i = z := vertexAddress_injective' D
          (hui0.trans (vertexAddress_root' D z rfl).symm)
        exact congrArg Fin.val hiz
      have hclock : (vertexClock hn D i).1 = 0 := by
        have hi' : i = ⟨0, hn⟩ := Fin.ext hi0
        rw [hi']
        exact congrArg Fin.val hgeom.1
      rw [hclock]
      have hlt := hgeom.2.1 j j' k k' hvj0 hvj0' hkk'
      have hcy (q : Fin n) : ((vertexClock hn D q : ℕ) + n - 0) % n =
          (vertexClock hn D q : ℕ) := by
        rw [Nat.sub_zero, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (vertexClock hn D q).isLt
      rw [hcy, hcy]
      exact hlt
    · have hi0 : i.1 ≠ 0 := by
        intro hi0
        have hr := vertexAddress_root' D i hi0
        rw [hr] at hui
        exact hu hui.symm
      have hup : vertexAddress D p = u.dropLast :=
        Option.some.inj ((getElem?_vertices_eq_vertexAddress D p).symm.trans hp)
      have hparent : parentIndex D ⟨i, hi0⟩ = p := by
        apply vertexAddress_injective' D
        rw [vertexAddress_parentIndex', hui, hup]
      have hvji : vertexAddress D j = vertexAddress D i ++ [k] := by simpa only [hui] using hvj
      have hvj'i : vertexAddress D j' = vertexAddress D i ++ [k'] := by simpa only [hui] using hvj'
      have horder := hgeom.2.2 ⟨i, hi0⟩ j j' k k' hvji hvj'i hkk'
      rw [hparent] at horder
      have hcy (q : Fin n) : (vertexClock hn D q : ℕ) + n - (vertexClock hn D p : ℕ) =
          n - (vertexClock hn D p : ℕ) + (vertexClock hn D q : ℕ) := by omega
      rw [hcy, hcy, ← Fin.val_sub, ← Fin.val_sub]
      exact horder.2

private def vfin {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n) (u : τ.Vertex) : Fin n :=
  ⟨τ.vertices.idxOf u.1, by
    simpa only [PlaneTree.length_vertices, hτ] using
      (List.idxOf_lt_length_of_mem ((PlaneTree.mem_vertices_iff τ u.1).mpr u.2))⟩

private def vlabel {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n) (ψ : Fin n → Fin n)
    (u : τ.Vertex) : Fin n := ψ (vfin τ hτ u)

private def vroot (τ : PlaneTree) : τ.Vertex := ⟨[], ⟨τ, by simp⟩⟩

private def vparent {τ : PlaneTree} (u : τ.Vertex) : τ.Vertex := ⟨u.1.dropLast, by
  obtain ⟨r, hr⟩ := List.dropLast_prefix u.1
  exact PlaneTree.IsVertex.prefix (hr ▸ u.2)⟩

private noncomputable def vsubtree {τ : PlaneTree} (u : τ.Vertex) : PlaneTree := u.2.choose

private def vbase {τ : PlaneTree} (u : τ.Vertex) : τ.Vertex :=
  if u.1 = [] then u else vparent u

private theorem vsubtree_spec {τ : PlaneTree} (u : τ.Vertex) : τ.fringe? u.1 = some (vsubtree u) :=
  u.2.choose_spec

private noncomputable def vchild {τ : PlaneTree} (u : τ.Vertex) (a : Fin (vsubtree u).rootDegree) : τ.Vertex :=
  ⟨u.1 ++ [a.1], (PlaneTree.isVertex_append_singleton_iff (vsubtree_spec u) a.1).mpr a.2⟩

private noncomputable def vchildren {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n) (ψ : Fin n → Fin n)
    (u : τ.Vertex) : List (Fin n) :=
  List.ofFn fun a => vlabel τ hτ ψ (vchild u a)

private theorem vfin_lookup {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n) (u : τ.Vertex) :
    τ.vertices[(vfin τ hτ u).1]? = some u.1 := by
  exact List.getElem?_idxOf ((PlaneTree.mem_vertices_iff τ u.1).mpr u.2)

private theorem vfin_eq {n : ℕ} {τ : PlaneTree} {hτ : τ.size = n} {i : Fin n} {u : List ℕ}
    (hi : τ.vertices[i.1]? = some u) (hu : τ.IsVertex u) :
    vfin τ hτ ⟨u, hu⟩ = i := by
  apply Fin.ext
  have hidx := vfin_lookup τ hτ ⟨u, hu⟩
  exact (PlaneTree.nodup_vertices τ).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hidx).1 (hidx.trans hi.symm)

private theorem vlabel_eq {n : ℕ} {τ : PlaneTree} {hτ : τ.size = n} {ψ : Fin n → Fin n}
    {i : Fin n} {u : List ℕ} (hi : τ.vertices[i.1]? = some u) (hu : τ.IsVertex u) :
    vlabel τ hτ ψ ⟨u, hu⟩ = ψ i := by
  unfold vlabel
  rw [vfin_eq hi hu]

private theorem vlabel_injective {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n) {ψ : Fin n → Fin n}
    (hψ : Function.Injective ψ) : Function.Injective (vlabel τ hτ ψ) := by
  intro u v huv
  apply Subtype.ext
  have hf : vfin τ hτ u = vfin τ hτ v := hψ huv
  have hu := vfin_lookup τ hτ u
  have hv := vfin_lookup τ hτ v
  have hidx := congrArg Fin.val hf
  rw [hidx] at hu
  exact Option.some.inj (hu.symm.trans hv)

private theorem vlabel_root {n : ℕ} {θ : NoncrossingTree n} {τ : PlaneTree} {ψ : Fin n → Fin n}
    (h : IsShapeLabelling θ τ ψ) :
    vlabel τ h.1 ψ (vroot τ) = ⟨0, size_pos θ⟩ := by
  have hidx : (vfin τ h.1 (vroot τ)).1 = 0 := by
    have hget := vfin_lookup τ h.1 (vroot τ)
    have hz : τ.vertices[0]? = some ([] : List ℕ) := by
      cases τ with
      | node ts => simp [PlaneTree.vertices_node]
    exact (PlaneTree.nodup_vertices τ).eq_of_getElem?_eq
      (List.getElem?_eq_some_iff.mp hget).1 (hget.trans hz.symm)
  apply Fin.ext
  change (ψ (vfin τ h.1 (vroot τ))).1 = 0
  exact h.2.2.1 _ hidx


private theorem edge_vlabel_iff {n : ℕ} {θ : NoncrossingTree n} {τ : PlaneTree} {ψ : Fin n → Fin n}
    (h : IsShapeLabelling θ τ ψ) (u v : τ.Vertex) :
    s(vlabel τ h.1 ψ u, vlabel τ h.1 ψ v) ∈ θ.edges ↔
      (∃ k : ℕ, v.1 = u.1 ++ [k] ∨ u.1 = v.1 ++ [k]) := by
  have hψ := h.2.1.injective
  constructor
  · intro he
    obtain ⟨i, j, w, k, hi, hj, hs⟩ := (h.2.2.2.1 _ _).mp he
    have hu := vfin_lookup τ h.1 u
    have hv := vfin_lookup τ h.1 v
    have heij : s(ψ (vfin τ h.1 u), ψ (vfin τ h.1 v)) = s(ψ i, ψ j) := hs
    rw [Sym2.eq_iff] at heij
    rcases heij with ⟨hui, hvj⟩ | ⟨huj, hvi⟩
    · have hui' : vfin τ h.1 u = i := hψ hui
      have hvj' : vfin τ h.1 v = j := hψ hvj
      subst i
      subst j
      have hw : w = u.1 := (Option.some.inj (hu.symm.trans hi)).symm
      subst w
      have hv' : v.1 = u.1 ++ [k] := Option.some.inj (hv.symm.trans hj)
      exact ⟨k, Or.inl hv'⟩
    · have huj' : vfin τ h.1 u = j := hψ huj
      have hvi' : vfin τ h.1 v = i := hψ hvi
      subst i
      subst j
      have hw : w = v.1 := (Option.some.inj (hv.symm.trans hi)).symm
      subst w
      have hu' : u.1 = v.1 ++ [k] := Option.some.inj (hu.symm.trans hj)
      exact ⟨k, Or.inr hu'⟩
  · rintro ⟨k, hk⟩
    rcases hk with hk | hk
    · apply (h.2.2.2.1 _ _).mpr
      refine ⟨vfin τ h.1 u, vfin τ h.1 v, u.1, k, vfin_lookup τ h.1 u, ?_, rfl⟩
      rw [vfin_lookup τ h.1 v]
      exact congrArg some hk
    · apply (h.2.2.2.1 _ _).mpr
      refine ⟨vfin τ h.1 v, vfin τ h.1 u, v.1, k, vfin_lookup τ h.1 v, ?_, Sym2.eq_swap⟩
      rw [vfin_lookup τ h.1 u]
      exact congrArg some hk

private theorem vlabel_child_order {n : ℕ} {θ : NoncrossingTree n} {τ : PlaneTree}
    {ψ : Fin n → Fin n} (h : IsShapeLabelling θ τ ψ) (u : τ.Vertex)
    {a b : Fin (vsubtree u).rootDegree} (hab : a < b) :
    ((vlabel τ h.1 ψ (vchild u a) : ℕ) + n - (vlabel τ h.1 ψ (vbase u) : ℕ)) % n <
      ((vlabel τ h.1 ψ (vchild u b) : ℕ) + n - (vlabel τ h.1 ψ (vbase u) : ℕ)) % n := by
  by_cases hu : u.1 = []
  · have horder := h.2.2.2.2 (vfin τ h.1 u) (vfin τ h.1 u)
      (vfin τ h.1 (vchild u a)) (vfin τ h.1 (vchild u b)) u.1 a.1 b.1
      (vfin_lookup τ h.1 u) (Or.inl ⟨hu, rfl⟩) (vfin_lookup τ h.1 (vchild u a))
      (vfin_lookup τ h.1 (vchild u b)) hab
    simpa only [vlabel, vbase, hu, ↓reduceIte] using horder
  · have horder := h.2.2.2.2 (vfin τ h.1 u) (vfin τ h.1 (vparent u))
      (vfin τ h.1 (vchild u a)) (vfin τ h.1 (vchild u b)) u.1 a.1 b.1
      (vfin_lookup τ h.1 u) (Or.inr ⟨hu, vfin_lookup τ h.1 (vparent u)⟩)
      (vfin_lookup τ h.1 (vchild u a)) (vfin_lookup τ h.1 (vchild u b)) hab
    simpa only [vlabel, vbase, hu, ↓reduceIte] using horder

private def vofFin {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n) (i : Fin n) : τ.Vertex :=
  ⟨τ.vertices[i.1]'(by simpa only [PlaneTree.length_vertices, hτ] using i.isLt),
    (PlaneTree.mem_vertices_iff τ _).mp (List.getElem_mem _)⟩

private theorem vofFin_lookup {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n) (i : Fin n) :
    τ.vertices[i.1]? = some (vofFin τ hτ i).1 := by
  rw [List.getElem?_eq_getElem]
  rfl

private theorem vlabel_ofFin {n : ℕ} (τ : PlaneTree) (hτ : τ.size = n) (ψ : Fin n → Fin n)
    (i : Fin n) : vlabel τ hτ ψ (vofFin τ hτ i) = ψ i :=
  vlabel_eq (vofFin_lookup τ hτ i) (vofFin τ hτ i).2

private theorem vlabel_base_ne_child {n : ℕ} {θ : NoncrossingTree n} {τ : PlaneTree}
    {ψ : Fin n → Fin n} (h : IsShapeLabelling θ τ ψ) (u : τ.Vertex)
    (a : Fin (vsubtree u).rootDegree) :
    vlabel τ h.1 ψ (vbase u) ≠ vlabel τ h.1 ψ (vchild u a) := by
  intro he
  have haddreq := congrArg Subtype.val
    (vlabel_injective τ h.1 h.2.1.injective he)
  have hlen := congrArg List.length haddreq
  by_cases hu : u.1 = []
  · simp [vbase, vchild, hu] at hlen
  · have hl : (vbase u).1 = u.1.dropLast := by simp only [vbase, hu, ↓reduceIte]; rfl
    have hc : (vchild u a).1 = u.1 ++ [a.1] := rfl
    rw [hl, hc, List.length_dropLast, List.length_append, List.length_singleton] at hlen
    omega

private theorem vchildren_eq {n : ℕ} {θ : NoncrossingTree n} {τ σ : PlaneTree}
    {ψ φ : Fin n → Fin n} (hτ : IsShapeLabelling θ τ ψ) (hσ : IsShapeLabelling θ σ φ)
    (u : τ.Vertex) (v : σ.Vertex)
    (huv : vlabel τ hτ.1 ψ u = vlabel σ hσ.1 φ v)
    (hbase : vlabel τ hτ.1 ψ (vbase u) = vlabel σ hσ.1 φ (vbase v)) :
    vchildren τ hτ.1 ψ u = vchildren σ hσ.1 φ v := by
  have hmem (x : Fin n) : x ∈ vchildren τ hτ.1 ψ u ↔ x ∈ vchildren σ hσ.1 φ v := by
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := List.mem_ofFn.mp hx
      obtain ⟨w, hw⟩ := hσ.2.1.2 (vlabel τ hτ.1 ψ (vchild u a))
      let w' := vofFin σ hσ.1 w
      have hxw : vlabel σ hσ.1 φ w' = vlabel τ hτ.1 ψ (vchild u a) := by
        dsimp only [w']
        rw [vlabel_ofFin, hw]
      have hedge : s(vlabel σ hσ.1 φ v, vlabel σ hσ.1 φ w') ∈ θ.edges := by
        simpa only [huv, hxw] using
          (edge_vlabel_iff hτ u (vchild u a)).mpr ⟨a.1, Or.inl rfl⟩
      obtain ⟨k, hk⟩ := (edge_vlabel_iff hσ v w').mp hedge
      rcases hk with hk | hk
      · have hkdeg : k < (vsubtree v).rootDegree := by
          apply (PlaneTree.isVertex_append_singleton_iff (vsubtree_spec v) k).mp
          have hwvalid : σ.IsVertex w'.1 := w'.2
          rwa [hk] at hwvalid
        apply List.mem_ofFn.mpr
        refine ⟨⟨k, hkdeg⟩, ?_⟩
        have hwc : vchild v ⟨k, hkdeg⟩ = w' := Subtype.ext hk.symm
        rw [hwc, hxw, ha]
      · exfalso
        have hvne : v.1 ≠ [] := by simp [hk]
        have hwv : w' = vparent v := by
          apply Subtype.ext
          simp [vparent, hk]
        have hbasev : vbase v = w' := by simp [vbase, hvne, hwv]
        have hnebase := vlabel_base_ne_child hτ u a
        apply hnebase
        calc
          _ = vlabel σ hσ.1 φ (vbase v) := hbase
          _ = vlabel σ hσ.1 φ w' := by rw [hbasev]
          _ = _ := hxw
    · intro hx
      obtain ⟨a, ha⟩ := List.mem_ofFn.mp hx
      obtain ⟨w, hw⟩ := hτ.2.1.2 (vlabel σ hσ.1 φ (vchild v a))
      let w' := vofFin τ hτ.1 w
      have hxw : vlabel τ hτ.1 ψ w' = vlabel σ hσ.1 φ (vchild v a) := by
        dsimp only [w']
        rw [vlabel_ofFin, hw]
      have hedge : s(vlabel τ hτ.1 ψ u, vlabel τ hτ.1 ψ w') ∈ θ.edges := by
        simpa only [← huv, ← hxw] using
          (edge_vlabel_iff hσ v (vchild v a)).mpr ⟨a.1, Or.inl rfl⟩
      obtain ⟨k, hk⟩ := (edge_vlabel_iff hτ u w').mp hedge
      rcases hk with hk | hk
      · have hkdeg : k < (vsubtree u).rootDegree := by
          apply (PlaneTree.isVertex_append_singleton_iff (vsubtree_spec u) k).mp
          have hwvalid : τ.IsVertex w'.1 := w'.2
          rwa [hk] at hwvalid
        apply List.mem_ofFn.mpr
        refine ⟨⟨k, hkdeg⟩, ?_⟩
        have hwc : vchild u ⟨k, hkdeg⟩ = w' := Subtype.ext hk.symm
        rw [hwc, hxw, ha]
      · exfalso
        have hvne : u.1 ≠ [] := by simp [hk]
        have hwv : w' = vparent u := by
          apply Subtype.ext
          simp [vparent, hk]
        have hbaseu : vbase u = w' := by simp [vbase, hvne, hwv]
        have hnebase := vlabel_base_ne_child hσ v a
        apply hnebase
        calc
          _ = vlabel τ hτ.1 ψ (vbase u) := hbase.symm
          _ = vlabel τ hτ.1 ψ w' := by rw [hbaseu]
          _ = _ := hxw
  let R : Fin n → Fin n → Prop := fun x y =>
    ((x : ℕ) + n - (vlabel σ hσ.1 φ (vbase v) : ℕ)) % n <
      ((y : ℕ) + n - (vlabel σ hσ.1 φ (vbase v) : ℕ)) % n
  have hsortedτ : (vchildren τ hτ.1 ψ u).Pairwise R := by
    unfold vchildren R
    rw [List.pairwise_ofFn]
    intro a b hab
    have hh := vlabel_child_order hτ u hab
    rwa [hbase] at hh
  have hsortedσ : (vchildren σ hσ.1 φ v).Pairwise R := by
    unfold vchildren R
    rw [List.pairwise_ofFn]
    intro a b hab
    exact vlabel_child_order hσ v hab
  let _ : Std.Irrefl R := ⟨fun _ => Nat.lt_irrefl _⟩
  exact hsortedτ.eq_of_mem_iff hsortedσ hmem

private theorem vbase_root (τ : PlaneTree) : vbase (vroot τ) = vroot τ := by
  apply Subtype.ext
  rfl

private theorem vbase_child {τ : PlaneTree} (u : τ.Vertex)
    (a : Fin (vsubtree u).rootDegree) : vbase (vchild u a) = u := by
  apply Subtype.ext
  have hne : (vchild u a).1 ≠ [] := by simp [vchild]
  simp only [vbase, hne, ↓reduceIte]
  change ((u.1 ++ [a.1]).dropLast) = u.1
  exact List.dropLast_concat

private def Compared {n : ℕ} {θ : NoncrossingTree n} {τ σ : PlaneTree}
    {ψ φ : Fin n → Fin n} (hτ : IsShapeLabelling θ τ ψ) (hσ : IsShapeLabelling θ σ φ)
    (u : List ℕ) : Prop :=
  (τ.IsVertex u ↔ σ.IsVertex u) ∧
    ∀ (hu : τ.IsVertex u) (hv : σ.IsVertex u),
      vlabel τ hτ.1 ψ ⟨u, hu⟩ = vlabel σ hσ.1 φ ⟨u, hv⟩ ∧
      vlabel τ hτ.1 ψ (vbase ⟨u, hu⟩) = vlabel σ hσ.1 φ (vbase ⟨u, hv⟩) ∧
      vchildren τ hτ.1 ψ ⟨u, hu⟩ = vchildren σ hσ.1 φ ⟨u, hv⟩

private theorem rootDegree_eq_of_vchildren_eq {n : ℕ} {τ σ : PlaneTree} {hτ : τ.size = n}
    {hσ : σ.size = n} {ψ φ : Fin n → Fin n} {u : τ.Vertex} {v : σ.Vertex}
    (h : vchildren τ hτ ψ u = vchildren σ hσ φ v) :
    (vsubtree u).rootDegree = (vsubtree v).rootDegree := by
  have hlen := congrArg List.length h
  simpa only [vchildren, List.length_ofFn] using hlen

private theorem child_label_of_vchildren_eq {n : ℕ} {τ σ : PlaneTree} {hτ : τ.size = n}
    {hσ : σ.size = n} {ψ φ : Fin n → Fin n} {u : τ.Vertex} {v : σ.Vertex}
    (h : vchildren τ hτ ψ u = vchildren σ hσ φ v) {k : ℕ}
    (hk : k < (vsubtree u).rootDegree) :
    vlabel τ hτ ψ (vchild u ⟨k, hk⟩) =
      vlabel σ hσ φ (vchild v ⟨k, rootDegree_eq_of_vchildren_eq h ▸ hk⟩) := by
  have he := congrArg (fun l : List (Fin n) => l[k]?) h
  have hk' : k < (vsubtree v).rootDegree := rootDegree_eq_of_vchildren_eq h ▸ hk
  unfold vchildren at he
  rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left hk, dite_eq_left hk'] at he
  exact Option.some.inj he

private theorem compared_step {n : ℕ} {θ : NoncrossingTree n} {τ σ : PlaneTree}
    {ψ φ : Fin n → Fin n} (hτ : IsShapeLabelling θ τ ψ) (hσ : IsShapeLabelling θ σ φ)
    {w : List ℕ} (hiff : τ.IsVertex w ↔ σ.IsVertex w)
    (hp : ∀ (hwτ : τ.IsVertex w) (hwσ : σ.IsVertex w),
      vlabel τ hτ.1 ψ ⟨w, hwτ⟩ = vlabel σ hσ.1 φ ⟨w, hwσ⟩ ∧
      vlabel τ hτ.1 ψ (vbase ⟨w, hwτ⟩) = vlabel σ hσ.1 φ (vbase ⟨w, hwσ⟩) ∧
      vchildren τ hτ.1 ψ ⟨w, hwτ⟩ = vchildren σ hσ.1 φ ⟨w, hwσ⟩)
    (k : ℕ) : Compared hτ hσ (w ++ [k]) := by
  have getParentτ (hu : τ.IsVertex (w ++ [k])) : τ.IsVertex w :=
    PlaneTree.IsVertex.prefix hu
  have getParentσ (hv : σ.IsVertex (w ++ [k])) : σ.IsVertex w :=
    PlaneTree.IsVertex.prefix hv
  have getDegreeτ (hwτ : τ.IsVertex w) (hu : τ.IsVertex (w ++ [k])) :
      k < (vsubtree ⟨w, hwτ⟩).rootDegree := by
    apply (PlaneTree.isVertex_append_singleton_iff (vsubtree_spec ⟨w, hwτ⟩) k).mp hu
  have getDegreeσ (hwσ : σ.IsVertex w) (hv : σ.IsVertex (w ++ [k])) :
      k < (vsubtree ⟨w, hwσ⟩).rootDegree := by
    apply (PlaneTree.isVertex_append_singleton_iff (vsubtree_spec ⟨w, hwσ⟩) k).mp hv
  constructor
  · constructor
    · intro hu
      have hwτ := getParentτ hu
      have hwσ := hiff.mp hwτ
      have hk := getDegreeτ hwτ hu
      have heq := rootDegree_eq_of_vchildren_eq (hp hwτ hwσ).2.2
      have hk' : k < (vsubtree ⟨w, hwσ⟩).rootDegree := by rwa [heq] at hk
      exact (PlaneTree.isVertex_append_singleton_iff (vsubtree_spec ⟨w, hwσ⟩) k).mpr hk'
    · intro hv
      have hwσ := getParentσ hv
      have hwτ := hiff.mpr hwσ
      have hk := getDegreeσ hwσ hv
      have heq := rootDegree_eq_of_vchildren_eq (hp hwτ hwσ).2.2
      have hk' : k < (vsubtree ⟨w, hwτ⟩).rootDegree := by rwa [← heq] at hk
      exact (PlaneTree.isVertex_append_singleton_iff (vsubtree_spec ⟨w, hwτ⟩) k).mpr hk'
  · intro hu hv
    have hwτ := getParentτ hu
    have hwσ := getParentσ hv
    have hpp := hp hwτ hwσ
    have hlabels : vlabel τ hτ.1 ψ ⟨w ++ [k], hu⟩ =
        vlabel σ hσ.1 φ ⟨w ++ [k], hv⟩ := by
      have hk := getDegreeτ hwτ hu
      have hh := child_label_of_vchildren_eq hpp.2.2 hk
      exact hh
    have hbases : vlabel τ hτ.1 ψ (vbase ⟨w ++ [k], hu⟩) =
        vlabel σ hσ.1 φ (vbase ⟨w ++ [k], hv⟩) := by
      have hleft : vbase ⟨w ++ [k], hu⟩ = (⟨w, hwτ⟩ : τ.Vertex) :=
        vbase_child ⟨w, hwτ⟩ ⟨k, getDegreeτ hwτ hu⟩
      have hright : vbase ⟨w ++ [k], hv⟩ = (⟨w, hwσ⟩ : σ.Vertex) :=
        vbase_child ⟨w, hwσ⟩ ⟨k, getDegreeσ hwσ hv⟩
      rw [hleft, hright]
      exact hpp.1
    exact ⟨hlabels, hbases, vchildren_eq hτ hσ _ _ hlabels hbases⟩

private theorem compared_addresses {n : ℕ} {θ : NoncrossingTree n} {τ σ : PlaneTree}
    {ψ φ : Fin n → Fin n} (hτ : IsShapeLabelling θ τ ψ) (hσ : IsShapeLabelling θ σ φ) :
    ∀ u : List ℕ, Compared hτ hσ u := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
      constructor
      · constructor <;> intro _ <;> first | exact (vroot τ).2 | exact (vroot σ).2
      · intro hu hv
        have hu' : (⟨[], hu⟩ : τ.Vertex) = vroot τ := Subtype.ext rfl
        have hv' : (⟨[], hv⟩ : σ.Vertex) = vroot σ := Subtype.ext rfl
        rw [hu', hv']
        have hlabel := (vlabel_root hτ).trans (vlabel_root hσ).symm
        have hbase : vlabel τ hτ.1 ψ (vbase (vroot τ)) =
            vlabel σ hσ.1 φ (vbase (vroot σ)) := by
          rw [vbase_root, vbase_root]
          exact hlabel
        exact ⟨hlabel, hbase, vchildren_eq hτ hσ _ _ hlabel hbase⟩
  | append_singleton w k ih => exact compared_step hτ hσ ih.1 ih.2 k

private theorem tree_ext_isVertex {τ σ : PlaneTree}
    (h : ∀ u : List ℕ, τ.IsVertex u ↔ σ.IsVertex u) : τ = σ := by
  induction τ generalizing σ with
  | node ts ih =>
      cases σ with
      | node us =>
          have hsingle (i : ℕ) : i < ts.length ↔ i < us.length := by
            have hi := h [i]
            simpa only [PlaneTree.isVertex_singleton_iff, PlaneTree.rootDegree_node] using hi
          have hlen : ts.length = us.length := by
            have hts := hsingle ts.length
            have hus := hsingle us.length
            omega
          apply congrArg PlaneTree.node
          apply List.ext_getElem hlen
          intro i hiτ hiσ
          apply ih ts[i] (List.getElem_mem hiτ)
          intro v
          have hh := h (i :: v)
          simpa only [PlaneTree.IsVertex, PlaneTree.fringe?_node_cons,
            List.getElem?_eq_getElem hiτ, List.getElem?_eq_getElem hiσ, Option.bind_some] using hh

private theorem unique_shape_and_label {n : ℕ} {θ : NoncrossingTree n} {τ σ : PlaneTree}
    {ψ φ : Fin n → Fin n} (hτ : IsShapeLabelling θ τ ψ) (hσ : IsShapeLabelling θ σ φ) :
    τ = σ ∧ ψ = φ := by
  have haddr := compared_addresses hτ hσ
  have htree : τ = σ := tree_ext_isVertex fun u => (haddr u).1
  subst σ
  refine ⟨rfl, ?_⟩
  funext i
  let u := vofFin τ hτ.1 i
  have hh := (haddr u.1).2 u.2 u.2
  calc
    ψ i = vlabel τ hτ.1 ψ u := (vlabel_ofFin τ hτ.1 ψ i).symm
    _ = vlabel τ hσ.1 φ u := hh.1
    _ = φ i := vlabel_ofFin τ hσ.1 φ i


/-- The shape labelling in Proposition 2.1 is unique. -/
theorem proposition2_1_shape {n : ℕ} (θ : NoncrossingTree n) (τ : PlaneTree) (ψ : Fin n → Fin n) :
    IsShapeLabelling θ τ ψ ↔ τ = treeShape θ ∧ ψ = vertexPos θ := by
  have hcanonical : IsShapeLabelling θ (treeShape θ) (vertexPos θ) := by
    have h := isShapeLabelling_leftCornerInverse (size_pos θ) (decoration θ)
    have hθ := leftCornerInverse_noncrossingTreeEquiv (size_pos θ) θ
    change leftCornerInverse (size_pos θ) (decoration θ) = θ at hθ
    rw [hθ] at h
    exact h
  constructor
  · intro h
    exact unique_shape_and_label h hcanonical
  · rintro ⟨rfl, rfl⟩
    exact hcanonical

/-- The labels in Proposition 2.1 count the clockwise children preceding their parent. -/
theorem proposition2_1_left {n : ℕ} (θ : NoncrossingTree n) (i : Fin n) (hi : (i : ℕ) ≠ 0) :
    numLeft θ i = {j : Fin n | ∃ (u : List ℕ) (k : ℕ),
      (treeShape θ).vertices[(i : ℕ)]? = some u ∧
        (treeShape θ).vertices[(j : ℕ)]? = some (u ++ [k]) ∧
        vertexPos θ j < vertexPos θ i}.ncard := by
  classical
  let D := decoration θ
  have hgeom := (leftCorners_geometric (size_pos θ) θ).2 ⟨i, hi⟩
  change D.2.1 i = (Finset.univ.filter fun j : Fin n =>
    (vertexAddress D j).dropLast = vertexAddress D i ∧
      (vertexAddress D j).length = (vertexAddress D i).length + 1 ∧
        vertexPos θ j < vertexPos θ i).card at hgeom
  change D.2.1 i = _
  have hp (j : Fin n) : (∃ (u : List ℕ) (k : ℕ),
      D.1.1.vertices[(i : ℕ)]? = some u ∧
        D.1.1.vertices[(j : ℕ)]? = some (u ++ [k])) ↔
      (vertexAddress D j).dropLast = vertexAddress D i ∧
        (vertexAddress D j).length = (vertexAddress D i).length + 1 := by
    constructor
    · rintro ⟨u, k, hu, hj⟩
      rw [getElem?_vertices_eq_vertexAddress D i] at hu
      rw [getElem?_vertices_eq_vertexAddress D j] at hj
      have hu' : vertexAddress D i = u := Option.some.inj hu
      have hj' : vertexAddress D j = u ++ [k] := Option.some.inj hj
      subst u
      rw [hj']
      simp
    · rintro ⟨hdrop, hlength⟩
      have hne : vertexAddress D j ≠ [] := by
        intro hnil
        rw [hnil] at hlength
        simp at hlength
      apply Exists.intro (vertexAddress D i)
      apply Exists.intro ((vertexAddress D j).getLast hne)
      constructor
      · exact getElem?_vertices_eq_vertexAddress D i
      rw [getElem?_vertices_eq_vertexAddress D j]
      apply congrArg some
      calc
        vertexAddress D j = (vertexAddress D j).dropLast ++
            [(vertexAddress D j).getLast hne] := (List.dropLast_append_getLast hne).symm
        _ = vertexAddress D i ++ [(vertexAddress D j).getLast hne] := by rw [hdrop]
  rw [hgeom, Set.ncard_eq_toFinset_card]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hdrop, hlength, hclock⟩
    obtain ⟨u, k, hu, hj⟩ := (hp j).mpr ⟨hdrop, hlength⟩
    exact ⟨u, k, hu, hj, hclock⟩
  · rintro ⟨u, k, hu, hj, hclock⟩
    have hh := (hp j).mp ⟨u, k, hu, hj⟩
    exact ⟨hh.1, hh.2, hclock⟩

private theorem circlePoint_sub_le (x y : ℝ) :
    ‖circlePoint x - circlePoint y‖ ≤ 2 * Real.pi * |x - y| := by
  have h (x y : ℝ) : circlePoint x - circlePoint y =
      circlePoint y * (Complex.exp (Complex.I * (2 * Real.pi * (y - x))) - 1) := by
    rw [mul_sub, mul_one]
    unfold circlePoint
    rw [← Complex.exp_add]
    congr 1
    ring_nf
  rw [h x y, norm_mul]
  have hnorm : ‖circlePoint y‖ = 1 := by
    simp [circlePoint, Complex.norm_exp]
  rw [hnorm, one_mul]
  calc
    _ ≤ ‖(2 * Real.pi * (y - x) : ℝ)‖ := by
      norm_cast
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |x - y| := by
      simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_sub_comm]

private theorem circlePoint_div_sub_le_of_natAbs {n : ℕ} (x y : ℤ) (B : ℕ)
    (h : (y - x).natAbs ≤ B) :
    ‖circlePoint ((x : ℝ) / n) - circlePoint ((y : ℝ) / n)‖ ≤
      2 * Real.pi * ((B : ℝ) / n) := by
  have hc : (((y - x).natAbs : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
  rw [← Int.cast_natCast] at hc
  rw [Int.natCast_natAbs, Int.cast_abs, Int.cast_sub] at hc
  have hc' : |(x : ℝ) - (y : ℝ)| ≤ (B : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_sub, abs_sub_comm] using hc
  apply (circlePoint_sub_le _ _).trans
  gcongr
  calc
    |(x : ℝ) / n - (y : ℝ) / n| = |(x : ℝ) - (y : ℝ)| / n := by
      rw [← sub_div, abs_div, Nat.abs_cast]
    _ ≤ (B : ℝ) / n := div_le_div_of_nonneg_right hc' (Nat.cast_nonneg _)

private theorem foldr_max_le_sum (xs : List ℕ) : xs.foldr max 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldr_cons, List.sum_cons]
      exact (max_le (Nat.le_add_right _ _) (ih.trans (Nat.le_add_left _ _)))

private theorem maxChildSubtreeSize_le_descendantCount {n : ℕ} (D : DecoratedPlaneTree n)
    (k : Fin n) : maxChildSubtreeSize D k ≤ descendantCount D k := by
  let s := (D.1.1.fringe? (vertexAddress D k)).getD PlaneTree.leaf
  have hsize : (s.children.map PlaneTree.size).sum + 1 = s.size := by
    rw [← PlaneTree.node_children s, PlaneTree.size_node]
    simp only [PlaneTree.children_node]
    omega
  dsimp only [maxChildSubtreeSize, descendantCount]
  change (s.children.map PlaneTree.size).foldr max 0 ≤ s.size - 1
  have hm := foldr_max_le_sum (s.children.map PlaneTree.size)
  omega

private theorem two_pi_mul_height_desc_le {n : ℕ} (θ : NoncrossingTree n) (k : Fin n)
    {ε η : ℝ} (hheight : ((treeShape θ).treeHeight : ℝ) / n ≤ ε)
    (hS : (descendantCount (decoration θ) k : ℝ) ≤ η * n) :
    2 * Real.pi * (((treeShape θ).treeHeight + descendantCount (decoration θ) k : ℕ) / n : ℝ) ≤
      7 * (ε + η) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast size_pos θ
  have hH : ((treeShape θ).treeHeight : ℝ) ≤ ε * n := (div_le_iff₀ hn).mp hheight
  have hB : (((treeShape θ).treeHeight + descendantCount (decoration θ) k : ℕ) : ℝ) / n ≤
      ε + η := by
    rw [div_le_iff₀ hn]
    push_cast
    nlinarith
  have hpi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have hnonneg : 0 ≤ (((treeShape θ).treeHeight + descendantCount (decoration θ) k : ℕ) : ℝ) / n :=
    div_nonneg (Nat.cast_nonneg _) hn.le
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * Real.pi)]

/-- Lemma 4.5, (i). -/
theorem lemma4_5_i {n : ℕ} (θ : NoncrossingTree n) (k : Fin n) {ε η : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hheight : ((treeShape θ).treeHeight : ℝ) / n ≤ ε)
    (hS : (descendantCount (decoration θ) k : ℝ) ≤ η * n) :
    ‖circlePoint ((k : ℝ) / n) - circlePoint ((vertexPos θ k : ℝ) / n)‖ ≤ 7 * (ε + η) := by
  have _ := hε.1
  have _ := hη.1
  apply (circlePoint_div_sub_le_of_natAbs (k : ℤ) ((vertexPos θ k : ℕ) : ℤ)
    ((treeShape θ).treeHeight + descendantCount (decoration θ) k) ?_).trans
  · exact two_pi_mul_height_desc_le θ k hheight hS
  · exact natAbs_vertexClock_sub_le (size_pos θ) (decoration θ) k

/-- Lemma 4.5, (ii). -/
theorem lemma4_5_ii {n : ℕ} (θ : NoncrossingTree n) (k : Fin n) {ε η : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hheight : ((treeShape θ).treeHeight : ℝ) / n ≤ ε)
    (hS : (descendantCount (decoration θ) k : ℝ) - maxChildSubtreeSize (decoration θ) k ≤ η * n) :
    min ‖circlePoint ((k : ℝ) / n) - circlePoint ((vertexPos θ k : ℝ) / n)‖
        ‖circlePoint (((k : ℝ) + descendantCount (decoration θ) k) / n) -
          circlePoint ((vertexPos θ k : ℝ) / n)‖ ≤ 7 * (ε + η) := by
  have _ := hε.1
  have _ := hη.1
  have hH : ((treeShape θ).treeHeight : ℝ) ≤ ε * n :=
    (div_le_iff₀ (by exact_mod_cast size_pos θ)).mp hheight
  have hnonneg : (0 : ℝ) ≤ maxChildSubtreeSize (decoration θ) k := Nat.cast_nonneg _
  have hdesc : (descendantCount (decoration θ) k : ℝ) ≤ η * n +
      maxChildSubtreeSize (decoration θ) k := by linarith
  have hnat := min_natAbs_vertexClock_sub_le (size_pos θ) (decoration θ) k
  change min (((vertexPos θ k : ℕ) : ℤ) - (k : ℤ)).natAbs
    (((vertexPos θ k : ℕ) : ℤ) - ((k : ℤ) + descendantCount (decoration θ) k)).natAbs ≤
      (treeShape θ).treeHeight +
        (descendantCount (decoration θ) k - maxChildSubtreeSize (decoration θ) k) at hnat
  have hone : min
      ‖circlePoint ((k : ℝ) / n) - circlePoint ((vertexPos θ k : ℝ) / n)‖
      ‖circlePoint (((k : ℝ) + descendantCount (decoration θ) k) / n) -
        circlePoint ((vertexPos θ k : ℝ) / n)‖ ≤
        2 * Real.pi * (((treeShape θ).treeHeight +
          (descendantCount (decoration θ) k - maxChildSubtreeSize (decoration θ) k) : ℕ) / n : ℝ) := by
    rcases le_total (((vertexPos θ k : ℕ) : ℤ) - (k : ℤ)).natAbs
        (((vertexPos θ k : ℕ) : ℤ) - ((k : ℤ) + descendantCount (decoration θ) k)).natAbs with
      hmin | hmin
    · apply (min_le_left _ _).trans
      apply circlePoint_div_sub_le_of_natAbs (k : ℤ) ((vertexPos θ k : ℕ) : ℤ)
      rwa [min_eq_left hmin] at hnat
    · apply (min_le_right _ _).trans
      have hright : (((vertexPos θ k : ℕ) : ℤ) -
          ((k : ℤ) + descendantCount (decoration θ) k)).natAbs ≤
          (treeShape θ).treeHeight +
            (descendantCount (decoration θ) k - maxChildSubtreeSize (decoration θ) k) := by
        simpa only [min_eq_right hmin] using hnat
      simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_add] using
        circlePoint_div_sub_le_of_natAbs
          ((k : ℤ) + descendantCount (decoration θ) k) ((vertexPos θ k : ℕ) : ℤ) _ hright
  apply hone.trans
  have hn : (0 : ℝ) < n := by exact_mod_cast size_pos θ
  have hB : (((treeShape θ).treeHeight +
      (descendantCount (decoration θ) k - maxChildSubtreeSize (decoration θ) k) : ℕ) : ℝ) / n ≤
      ε + η := by
    rw [div_le_iff₀ hn]
    have hM := maxChildSubtreeSize_le_descendantCount (decoration θ) k
    rw [Nat.cast_add, Nat.cast_sub hM]
    nlinarith
  have hpi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have hnonneg : 0 ≤ (((treeShape θ).treeHeight +
      (descendantCount (decoration θ) k - maxChildSubtreeSize (decoration θ) k) : ℕ) : ℝ) / n :=
    div_nonneg (Nat.cast_nonneg _) hn.le
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * Real.pi)]

end TriangulatingStableLaminations.Proofs
