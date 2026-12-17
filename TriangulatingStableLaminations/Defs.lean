/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.UniformlyEmbeddedTree
public import BGW.Laminations.StableDimension
public import BGW.Laminations.ConditionedDissection
public import BGW.Combinatorics.NonCrossingTree.ShapeLaw
public import BGW.StableTrees.JointExcursion
public import BGW.StableTrees.TailPairBasic
public import BGW.Tree.ContourInterpolation
public import BGW.Tree.Weight
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn

/-!
# Objects of the paper

Noncrossing trees and their shapes, simply generated noncrossing trees, (modified)
Bienaymé–Galton–Watson trees, chord families and triangulations of the disk, paths coding
laminations, uniform stable triangulations and longest chords.

From random-trees-lean: `NoncrossingTree n` is the type of trees drawn with noncrossing chords on
the points `e^{-2πi j/n}`, `0 ≤ j < n`; `noncrossingTreeCompacts θ` is the compact subset of the
closed disk drawn by `θ`; `PlaneTree` is the type of finite plane trees; `D 1 ℝ` is the Skorokhod
space on `[0,1]` with the `J₁` topology; `chord s t` is the chord from `e^{-2πi s}` to
`e^{-2πi t}`; `levyExcLaw α` is the law of the normalized excursion of the strictly stable
spectrally positive Lévy process `X_α`, with `E[exp(-λ X_α(t))] = exp(t λ^α)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open BGW BGW.StableTrees BGW.Skorokhod BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped ENNReal NNReal Topology BoundedContinuousFunction BGW.Laminations

namespace TriangulatingStableLaminations

/-! ## Measurability and convergence in law -/

/-- Every set of finite plane trees is measurable. -/
instance : MeasurableSpace PlaneTree := ⊤

instance : DiscreteMeasurableSpace PlaneTree := ⟨fun _ => trivial⟩

/-- Every set of noncrossing trees is measurable. -/
instance (n : ℕ) : MeasurableSpace (NoncrossingTree n) := ⊤

instance (n : ℕ) : DiscreteMeasurableSpace (NoncrossingTree n) := ⟨fun _ => trivial⟩

/-- Convergence in law of `P n` to `Q` along the filter `l`: convergence of the integrals of every
bounded continuous function. -/
def ConvergesInLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (P : ℕ → Measure E) (l : Filter ℕ) (Q : Measure E) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂(P n)) l (𝓝 (∫ x, f x ∂Q))

/-- The filter "`n → ∞` along the integers satisfying `p`". -/
def along (p : ℕ → Prop) : Filter ℕ := atTop ⊓ 𝓟 {n | p n}

/-! ## Noncrossing trees -/

/-- A noncrossing tree has at least one vertex. -/
theorem size_pos {n : ℕ} (θ : NoncrossingTree n) : 0 < n :=
  Fin.pos_iff_nonempty.mpr θ.isTree.connected.nonempty

/-- The degree of the vertex `v` of a noncrossing tree: its number of incident edges. -/
def vertexDegree {n : ℕ} (θ : NoncrossingTree n) (v : Fin n) : ℕ :=
  (θ.edges.filter fun e => v ∈ e).card

/-- The shape `S(θ)`: the plane tree carried by `θ`, rooted at the complex number `1`. It is
characterized by `proposition2_1_shape`. -/
noncomputable def treeShape {n : ℕ} (θ : NoncrossingTree n) : PlaneTree := shape (size_pos θ) θ

/-- The decorated tree `(S(θ), C(θ))`: the shape of `θ` and the numbers `L_i(θ)`. -/
noncomputable def decoration {n : ℕ} (θ : NoncrossingTree n) : DecoratedPlaneTree n :=
  noncrossingTreeEquiv_decoratedPlaneTree (size_pos θ) θ

/-- The position `j` of the vertex `u(i)`, the `i`-th vertex of the shape of `θ` in lexicographical
order: `u(i)` is the complex number `e^{-2πi j/n}`. -/
noncomputable def vertexPos {n : ℕ} (θ : NoncrossingTree n) (i : Fin n) : Fin n :=
  vertexClock (size_pos θ) (decoration θ) i

/-- The number `k_i` of children of `u(i)`. -/
noncomputable def numChildren {n : ℕ} (θ : NoncrossingTree n) (i : Fin n) : ℕ :=
  (treeShape θ).degrees.getD i.1 0

/-- The number `L_i(θ)` of children of `u(i)` lying to its left. It is `0` at the root; elsewhere it
is characterized by `proposition2_1_left`. -/
noncomputable def numLeft {n : ℕ} (θ : NoncrossingTree n) (i : Fin n) : ℕ := (decoration θ).2.1 i

/-- `ψ` carries the plane tree `τ` onto the noncrossing tree `θ`: `ψ i` is the position in `θ` of
the `i`-th vertex of `τ` in lexicographical order. The root is at the complex number `1`, the edges
correspond, and the children of a vertex are ordered clockwise around it, starting from the edge to
its parent, and from the complex number `1` itself for the root. -/
def IsShapeLabelling {n : ℕ} (θ : NoncrossingTree n) (τ : PlaneTree) (ψ : Fin n → Fin n) : Prop :=
  τ.size = n ∧ Function.Bijective ψ ∧
    (∀ i : Fin n, (i : ℕ) = 0 → (ψ i : ℕ) = 0) ∧
    (∀ a b : Fin n, s(a, b) ∈ θ.edges ↔
      ∃ (i j : Fin n) (u : List ℕ) (k : ℕ), τ.vertices[(i : ℕ)]? = some u ∧
        τ.vertices[(j : ℕ)]? = some (u ++ [k]) ∧ s(a, b) = s(ψ i, ψ j)) ∧
    ∀ (i p j j' : Fin n) (u : List ℕ) (k k' : ℕ), τ.vertices[(i : ℕ)]? = some u →
      ((u = [] ∧ p = i) ∨ (u ≠ [] ∧ τ.vertices[(p : ℕ)]? = some u.dropLast)) →
      τ.vertices[(j : ℕ)]? = some (u ++ [k]) → τ.vertices[(j' : ℕ)]? = some (u ++ [k']) →
      k < k' → ((ψ j : ℕ) + n - (ψ p : ℕ)) % n < ((ψ j' : ℕ) + n - (ψ p : ℕ)) % n

/-! ## Simply generated noncrossing trees -/

/-- The weight `Ω^w(θ) = ∏ w(deg u)`, over the vertices `u` of `θ`. -/
noncomputable def treeWeight (w : ℕ → ℝ≥0) {n : ℕ} (θ : NoncrossingTree n) : ℝ≥0∞ :=
  ∏ v, (w (vertexDegree θ v) : ℝ≥0∞)

/-- The partition function `Z_n^w`. -/
noncomputable def partitionSum (w : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∑ θ : NoncrossingTree n, treeWeight w θ

/-- The law `P_n^w` of the simply generated noncrossing tree with `n` vertices. It is used for the
integers `n ≥ 2` with `Z_n^w > 0`. -/
noncomputable def simplyGeneratedLaw (w : ℕ → ℝ≥0) (n : ℕ) : Measure (NoncrossingTree n) :=
  (partitionSum w n)⁻¹ • ∑ θ : NoncrossingTree n, treeWeight w θ • Measure.dirac θ

/-- `μ(k) = (k+1) w(k+1) b^k / ∑_ℓ (ℓ+1) w(ℓ+1) b^ℓ` for `k ≥ 0`. -/
def IsNodeOffspring (w : ℕ → ℝ≥0) (b : ℝ) (μ : PMF ℕ) : Prop :=
  ∀ k : ℕ, (μ k).toReal =
    ((k : ℝ) + 1) * w (k + 1) * b ^ k / ∑' l : ℕ, ((l : ℝ) + 1) * w (l + 1) * b ^ l

/-- `μ_∅(0) = 0` and `μ_∅(k) = w(k) b^k / ∑_{ℓ ≥ 1} w(ℓ) b^ℓ` for `k ≥ 1`. -/
def IsRootOffspring (w : ℕ → ℝ≥0) (b : ℝ) (μ₀ : PMF ℕ) : Prop :=
  μ₀ 0 = 0 ∧ ∀ k : ℕ, 1 ≤ k →
    (μ₀ k).toReal = w k * b ^ k / ∑' l : ℕ, (w (l + 1) : ℝ) * b ^ (l + 1)

/-- The equation `∑_{k ≥ 0} (k+1)(k-1) w(k+1) b^k = 0`, the series being summable. -/
def CriticalEquation (w : ℕ → ℝ≥0) (b : ℝ) : Prop :=
  HasSum (fun k : ℕ => ((k : ℝ) + 1) * ((k : ℝ) - 1) * w (k + 1) * b ^ k) 0

/-- The radius `ρ = (limsup w(k)^{1/k})⁻¹`, in `[0, ∞]`. -/
noncomputable def weightRadius (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  (limsup (fun k : ℕ => (w k : ℝ≥0∞) ^ (1 / (k : ℝ))) atTop)⁻¹

/-- The function `Ψ(x) = ∑ k(k+1) w(k+1) x^k / ∑ (k+1) w(k+1) x^k`, used for `0 ≤ x < ρ`. -/
noncomputable def Psi (w : ℕ → ℝ≥0) (x : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * ((k : ℝ) + 1) * w (k + 1) * x ^ k) /
    ∑' k : ℕ, ((k : ℝ) + 1) * w (k + 1) * x ^ k

/-- The set `NC_n^A` of noncrossing trees with `n` vertices whose degrees all belong to `A`. -/
def degreeConstrained (A : Set ℕ) (n : ℕ) : Set (NoncrossingTree n) :=
  {θ | ∀ v, vertexDegree θ v ∈ A}

/-! ## Bienaymé–Galton–Watson trees -/

/-- The law `BGW^{μ_∅,μ}` of the modified Bienaymé–Galton–Watson tree: the root has offspring law
`μ₀` and the other vertices have offspring law `μ`. -/
noncomputable def modifiedLaw (μ₀ μ : PMF ℕ) : Measure PlaneTree :=
  Measure.sum fun t => (μ₀ t.rootDegree * (t.degrees.tail.map fun k => μ k).prod) • Measure.dirac t

/-- The law `BGW^μ` of the Bienaymé–Galton–Watson tree: `t` has mass `∏ μ(k_u)`. -/
noncomputable def bgwLaw (μ : PMF ℕ) : Measure PlaneTree :=
  Measure.sum fun t => PlaneTree.weight (fun k => μ k) t • Measure.dirac t

/-- The trees with `n` vertices. -/
def sizeSet (n : ℕ) : Set PlaneTree := {t | t.size = n}

/-- The law `BGW_n^{μ_∅,μ}`, conditioned on having `n` vertices. -/
noncomputable def condModifiedLaw (μ₀ μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  (modifiedLaw μ₀ μ)[|sizeSet n]

/-- The law `BGW_n^μ`, conditioned on having `n` vertices. -/
noncomputable def condBgwLaw (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree := (bgwLaw μ)[|sizeSet n]

/-- The law of a forest of `j` independent trees with law `BGW^μ`. -/
noncomputable def forestLaw (μ : PMF ℕ) (j : ℕ) : Measure (Fin j → PlaneTree) :=
  Measure.pi fun _ => bgwLaw μ

/-- The forests with `n` vertices in total. -/
def forestSizeSet (j n : ℕ) : Set (Fin j → PlaneTree) := {F | ∑ i, (F i).size = n}

/-- The size `M(t)` of the largest subtree grafted on the root of `t`; `0` for a single vertex. -/
def maxRootSubtree (t : PlaneTree) : ℕ := (t.children.map PlaneTree.size).foldr max 0

/-- `μ` is critical, `μ(1) ≠ 1`, and `μ` is in the domain of attraction of a stable law of index
`α ∈ (1,2]`: for some scaling sequence `B`, nondecreasing and positive, the walk with steps
`μ(· + 1)` satisfies `W_n / B_n → X_α(1)` in law. The paper's conditions (finite variance, or
regularly varying tail) imply this: `isAttracted_of_finiteVariance`, `isAttracted_of_tail`. -/
def IsAttracted (μ : PMF ℕ) (α : ℝ) : Prop := ∃ B : ℕ → ℝ, StableDomain μ α B

/-- The path `s ↦ W_{⌊ns⌋}(t) / B` on `[0,1]`, with `n = |t|` and `W(t)` the Łukasiewicz path. -/
noncomputable def lukPath (t : PlaneTree) (B : ℝ) : D 1 ℝ := stepPath t.increments B

/-- The uniform noncrossing embedding `Θ^U(t)` of a tree `t` with `n` vertices: the uniform law on
the noncrossing trees of shape `t`. -/
noncomputable def uniformEmbedding (n : ℕ) (t : PlaneTree) : Measure (NoncrossingTree n) :=
  uniformOn {θ | treeShape θ = t}

/-! ## Chord families, laminations and triangulations -/

/-- The union of the chords of a family, a family being a set of pairs of times. -/
def chordUnion (E : Set (unitInterval × unitInterval)) : Set ClosedDisk := ⋃ p ∈ E, chord p.1 p.2

/-- A family of noncrossing chords with closed union that is maximal: a chord that crosses no chord
of the family is a chord of the family. Maximality is a property of the family and not of the union:
the closed disk is the union of a family of parallel chords, and contains all the others. -/
structure IsTriangulation (E : Set (unitInterval × unitInterval)) : Prop where
  noncrossing : NonCrossingFamily E
  isClosed : IsClosed (chordUnion E)
  maximal : ∀ p : unitInterval × unitInterval, (∀ q ∈ E, NonCrossingPair p q) →
    ∃ q ∈ E, chord p.1 p.2 = chord q.1 q.2

/-- The standing assumptions on the path `Z` coding a lamination: `Z(0) = Z(1) = 0`, `Z > 0` on
`(0,1)`, no negative jump (these are (H0)), and (H1) to (H4). In (H0) the paper asks for nonnegative
jumps on `(0,1)`; here this is asked at time `1` too, that is, `Z(1-) = 0`. Otherwise the
special vertex of a face may be undefined: take `Z(t) = t` on `[0,1/2)`, `Z(t) = 2 - t` on `[1/2,1)`
and `Z(1) = 0`. -/
structure IsCodingPath (Z : D 1 ℝ) : Prop where
  zero : Z 0 = 0
  one : Z 1 = 0
  pos : ∀ t, 0 < t → t < 1 → 0 < Z t
  jump_nonneg : ∀ t, Function.leftLim Z t ≤ Z t
  h1 : DistinctIntervalMinima Z
  h2 : DropsAfterPositiveJump Z
  h3 : DropsBeforePositiveJump Z
  h4 : JumpsBeforeLocalMinimum Z

/-- The set `A(L)` of the endpoints, on the unit circle, of the nondegenerate chords contained
in `L`. -/
def endpointSet (L : NonemptyCompacts ClosedDisk) : Set ClosedDisk :=
  boundaryPoint '' laminationEndpointTimes L

/-- The law of `L^U_α`: the uniform `α`-stable triangulation for `α < 2`, and the Brownian
triangulation for `α = 2`. -/
noncomputable def uniformTriangulationLaw (α : ℝ) : Measure (NonemptyCompacts ClosedDisk) :=
  open Classical in
  if α < 2 then (uniformStableTriangulationLaw α : Measure (NonemptyCompacts ClosedDisk))
  else (brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk))

/-- Two times joined by a chord in the sense of Curien and Le Gall for a continuous `f`: `s` and `t`
are equivalent (`f(s) = f(t) = min_{[s ∧ t, s ∨ t]} f`) and either `f` is larger strictly between
them, or they are the smallest and largest elements of their class. -/
def curienLeGallRelation (f : C(unitInterval, ℝ)) : Set (unitInterval × unitInterval) :=
  {p | p ∈ continuousChordRelation f ∧
    ((∀ r, min p.1 p.2 < r → r < max p.1 p.2 → f p.1 < f r) ∨
      ∀ r, (p.1, r) ∈ continuousChordRelation f → min p.1 p.2 ≤ r ∧ r ≤ max p.1 p.2)}

/-! ## Longest chords -/

/-- The angular length `min(|t-s|, 1-|t-s|)` of the chord between the times `s` and `t`. -/
noncomputable def chordLength (s t : unitInterval) : ℝ :=
  min |(t : ℝ) - s| (1 - |(t : ℝ) - s|)

/-- The length `Λ(L)` of the longest chord contained in `L`. -/
noncomputable def longestChord (L : NonemptyCompacts ClosedDisk) : ℝ :=
  sSup {x | ∃ s t : unitInterval, chord s t ⊆ (L : Set ClosedDisk) ∧ x = chordLength s t}

/-- The length `Λ(θ)` of the longest edge of a noncrossing tree. -/
noncomputable def treeLongestChord {n : ℕ} (θ : NoncrossingTree n) : ℝ :=
  sSup {x | ∃ a b : Fin n, s(a, b) ∈ θ.edges ∧ x = chordLength (clockTime a) (clockTime b)}

/-- The density `(1/π) (3x-1) / (x²(1-x)²√(1-2x))` on `[1/3, 1/2]`. -/
noncomputable def longestChordDensity (x : ℝ) : ℝ :=
  (Icc (1 / 3 : ℝ) (1 / 2)).indicator
    (fun x => 1 / Real.pi * ((3 * x - 1) / (x ^ 2 * (1 - x) ^ 2 * √(1 - 2 * x)))) x

/-- The law with density `longestChordDensity`. -/
noncomputable def longestChordLaw : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (longestChordDensity x)

/-- The complex number `e^{-2πi x}`. -/
noncomputable def circlePoint (x : ℝ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I * x)

end TriangulatingStableLaminations
