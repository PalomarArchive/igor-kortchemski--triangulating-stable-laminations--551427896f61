module

public import Mathlib

/-!
# Theorems 1.1, 1.4 and 3.4 of *Triangulating stable laminations*

This file restates, importing only Mathlib, three results of the Lean formalization of
I. Kortchemski and C. Marzouk, *Triangulating stable laminations*, together with every definition
they reach: the limits of simply generated noncrossing trees (Theorem 1.1), the enumeration of
noncrossing trees with constrained degrees (Theorem 1.4) and the Hausdorff dimensions of the
triangulated stable laminations (Theorem 3.4). A checker compares this text mechanically with the
formalization, and readers can read it as the statement of what is proved.

Conventions.
* The boundary point of the disk at time `t ∈ [0,1]` is `exp(-2iπt)`. A noncrossing tree with `n`
  vertices is drawn on the points `exp(-2iπj/n)`, `0 ≤ j < n`.
* A compact subset of the closed disk coded by a set `R` of pairs of times is the closure of the
  union of the chords `[exp(-2iπs), exp(-2iπt)]`, `(s,t) ∈ R`, and of the point `1`.
* Random compact sets are laws on the nonempty compact subsets of the closed unit disk, with the
  Hausdorff topology and its Borel σ-algebra; convergence in law refers to this topology.
* Paths live in the Skorokhod space `D` of càdlàg functions, with the J1 metric. Left limits at time
  `0` are Lean's: the left limit of `Z` at `0` is `Z 0`.
* The law of the normalized excursion of the stable process is built from the process on `[0,∞)`:
  its Itô excursion measure above the infimum, restricted to lifetimes larger than `1`, is carried
  to lifetime `1` by the scaling and multiplied by a constant to have mass one.
* The Brownian triangulation is coded by the Vervaat transform of a Brownian bridge.
* Outside the range of parameters where an object makes sense, its definition gives a default value,
  such as a Dirac mass for the stable law. The hypotheses of the three results exclude these cases.

Holes. A `sorry` stands for a proof that is omitted in this statement-only file. It occurs for
* the three results, and one fact that shows that `levyExcLaw` is not a default value,
  `isProbabilityMeasure_unitExcursionMeasure`;
* well-definedness facts used inside definitions: the construction holes `..._proof_N`, and named
  lemmas such as `isCadlag_stopLoc`;
* existence theorems from which a definition chooses its value: `exists_jumpStoppingTimes`,
  `exists_firstMinimum`, `exists_continuous_modification`, and the existence of the stable process
  (`stableProcessLaw._proof_2`, `stableLocalLaw._proof_3`);
* one definition, the metric structure `BGW.Skorokhod.instMetricSpace` on `D` (its axioms), and the
  theorem `dist_eq_j1Dist`, which pins its distance to the J1 distance.

Spelling. Explicit instance arguments, local or erased instances, local notations and macros (`≤ᵣ`,
`twoReal[...]`, `minU[...]`, and so on) and `set_option bootstrap.genMatcherCode false in` only fix
which of several equal instance paths, or which auxiliary name, is used; they change no value.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open MeasureTheory ProbabilityTheory Filter Set Topology Complex TopologicalSpace
open scoped ENNReal NNReal Topology Classical Sym2 BoundedContinuousFunction

-- Local spellings of order, numerals and field operations on `ℝ` through explicit instance paths.
-- They are only spellings: they change no value.
local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
local infix:50 " <ᵣ " => @LT.lt ℝ (@Preorder.toLT ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder))
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))
local notation "invRField" => @Inv.inv ℝ Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv
local notation "mulRSemiring" => @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@MulZeroClass.toMul ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "zeroRField" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero)
local notation "zeroRSemiring" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  (@MulZeroClass.toZero ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "coeNNSemiring" => @Subtype.val ℝ (fun x => @LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder)) zeroRSemiring x)
local notation "infR" => @Lattice.toSemilatticeInf ℝ (@DistribLattice.toLattice ℝ (@instDistribLatticeOfLinearOrder ℝ Real.linearOrder))
local notation "minR" => @Min.min ℝ (@SemilatticeInf.toMin ℝ infR)
-- The compatibility of the scalar multiplications of `[0,∞]` used to multiply a measure by a number.
local notation "scalarTowerENN" => @IsScalarTower ENNReal ENNReal ENNReal
  (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
    (@Algebra.id ENNReal ENNReal.instCommSemiring))
  (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal
    (@instDistribOfSemiring ENNReal (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring))))
  (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
    (@Algebra.id ENNReal ENNReal.instCommSemiring))

-- Mathlib gives the metric of `ℂ` through its structure of normed field and through its structure of
-- C*-algebra. Both give the same metric. The definitions below use the first one by default;
-- `attribute [local instance] CommCStarAlgebra.toNormedCommRing` marks those that use the second.
attribute [-instance] CommCStarAlgebra.toNormedCommRing
-- In the same way, suprema of σ-algebras are taken through the conditionally complete structure.
attribute [-instance] CompletePartialOrder.toSupSet
local notation "complexPseudoMetricNF" => @SeminormedRing.toPseudoMetricSpace ℂ
  (@SeminormedCommRing.toSeminormedRing ℂ
    (@NormedCommRing.toSeminormedCommRing ℂ
      (@NormedField.toNormedCommRing ℂ Complex.instNormedField)))
macro "twoComplex[" h:term "]" : term =>
  `(@OfNat.ofNat ℂ (nat_lit 2) (@instOfNatAtLeastTwo ℂ (nat_lit 2) Complex.instNatCast $h))
-- `min` and `max` on `unitInterval` through the `Subtype` instances, with the order arguments
-- given by the auxiliary lemmas named at each use. Only a spelling; it changes no value.
macro "minU[" h:term "]" : term =>
  `(@Min.min unitInterval (@Subtype.instMin ℝ Real.instMin $h fun x => x ∈ unitInterval))
macro "maxU[" h:term "]" : term =>
  `(@Max.max unitInterval (@Subtype.instMax ℝ Real.instMax $h fun x => x ∈ unitInterval))

namespace BGW.Skorokhod
end BGW.Skorokhod
namespace BGW.StableTrees
end BGW.StableTrees
open BGW BGW.Skorokhod BGW.StableTrees

/-! ## Noncrossing trees -/

namespace BGW.Combinatorics.Dissection
/-- Going around the circle from the label `a`, one meets `b`, different from `a`, before `c`. -/
def CyclicBetween {n : ℕ} (a b c : Fin (n+1)) : Prop :=
  0 < (b-a).val ∧ (b-a).val < (c-a).val

/-- The chords `e` and `f` cross: each one separates the endpoints of the other. -/
def Cross {n : ℕ} (e f : Sym2 (Fin (n+1))) : Prop :=
  ∃ a b c d : Fin (n+1), e = s(a,c) ∧ f = s(b,d) ∧
    CyclicBetween a b c ∧ CyclicBetween c d a

end BGW.Combinatorics.Dissection

namespace BGW.Combinatorics.NonCrossingTree
/-- The chords `e` and `f` between `n` labels cross. -/
def ChordCross {n : ℕ} : Sym2 (Fin n) → Sym2 (Fin n) → Prop :=
  match n with
  | 0 => fun _ _ => False
  | _ + 1 => fun e f => Dissection.Cross e f

/-- The graph on `n` labels whose edges are the chords of a finite set. -/
def chordGraph {n : ℕ} (edges : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 (Fin n)))

/-- A noncrossing tree with `n` vertices: a tree on the labels `0, …, n-1`, the label `j` being the
point `exp(-2iπj/n)`, whose edges are chords that do not cross. -/
structure NoncrossingTree (n : ℕ) where
  edges : Finset (Sym2 (Fin n))
  noLoops : ∀ e ∈ edges, ¬e.IsDiag
  isTree : (chordGraph edges).IsTree
  noncrossing : ∀ e ∈ edges, ∀ f ∈ edges, ¬ChordCross e f

theorem NoncrossingTree.ext {n : ℕ} {θ θ' : NoncrossingTree n} (h : θ.edges = θ'.edges) : θ = θ' := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.

/-- There are finitely many noncrossing trees with `n` vertices. -/
noncomputable instance noncrossingTreeFintype (n : ℕ) : Fintype (NoncrossingTree n) := by
  classical
  refine Fintype.ofInjective (fun θ : NoncrossingTree n => θ.edges) ?_
  intro s t h
  exact NoncrossingTree.ext h

end BGW.Combinatorics.NonCrossingTree

/-! ## Skorokhod space -/

namespace BGW.Skorokhod
/-- The space `D([0,T], E)` of càdlàg functions. -/
structure D (T : ℝ) (E : Type*) [TopologicalSpace E] where
    toFun : Set.Icc (0 : ℝ) T → E
    isCadlag' : IsCadlag toFun

theorem instFunLikeDElemRealIccOfNat._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E]
    (f g : D T E), f.toFun = g.toFun → f = g := by sorry

variable {T : ℝ} {E : Type*}

instance instFunLikeDElemRealIccOfNat [TopologicalSpace E] : FunLike (D T E) (Set.Icc (0 : ℝ) T) E where
  coe := D.toFun
  coe_injective f g h := BGW.Skorokhod.instFunLikeDElemRealIccOfNat._proof_1 f g h
end BGW.Skorokhod
local notation "unitHorizons" => (fun n => @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat ℝ (nat_lit 1) (@One.toOfNat1 ℝ Real.instOne)))
local notation "paths[" T "]" => @BGW.Skorokhod.D T ℝ (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))
/-- The time changes: increasing bijections of `[0,T]`. -/
abbrev BGW.Skorokhod.TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T
/-- The J1 distance: the infimum, over the time changes `σ`, of the larger of `sup |σ(t) - t|` and
`sup d(f(t), g(σ(t)))`. -/
noncomputable def BGW.Skorokhod.j1Dist.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : PseudoMetricSpace E] (f : D T E) (g : D T E) : ℝ :=
  ⨅ σ : TimeChange T, max (⨆ t : Icc (0 : ℝ) T, |(σ t : ℝ) - (t : ℝ)|) (⨆ t : Icc (0 : ℝ) T, dist (f t) (g (σ t)))
/-- The metric space `D([0,T], E)`: a definition hole, pinned to the J1 distance by `dist_eq_j1Dist`. -/
noncomputable def BGW.Skorokhod.instMetricSpace.{u_1} : {T : ℝ} → {E : Type u_1} → [inst : MetricSpace E] → MetricSpace (D T E) :=
  fun {T} {E} [inst : MetricSpace E] => { dist := j1Dist, dist_self := by sorry, dist_comm := by sorry, dist_triangle := by sorry, eq_of_dist_eq_zero := by sorry }
attribute [instance, instance_reducible] BGW.Skorokhod.instMetricSpace
theorem BGW.Skorokhod.dist_eq_j1Dist {T : ℝ} {E : Type*} [MetricSpace E] (f g : D T E) : dist f g = j1Dist f g := by sorry -- Pins the metric of `instMetricSpace`, a definition hole, to the J1 distance.
/-- The Borel σ-algebra of the J1 topology. -/
noncomputable def BGW.Skorokhod.instMeasurableSpace.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : MetricSpace E] : MeasurableSpace (D T E) :=
  borel (D T E)
attribute [instance, instance_reducible] BGW.Skorokhod.instMeasurableSpace

/-! ## Stable laws -/

theorem BGW.StableTrees.Scalar.stableDensity._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The characteristic function `exp((-iθ)^α)` of the stable law `X_α(1)`. -/
noncomputable def BGW.StableTrees.Scalar.stableCF (α : ℝ) (θ : ℝ) : ℂ := cexp ((-((↑θ : ℂ) * I)) ^ (↑α : ℂ))
/-- The density of the stable law, by Fourier inversion. -/
noncomputable def BGW.StableTrees.Scalar.stableDensity (α : ℝ) (x : ℝ) : ℝ :=
  (1 : ℝ) / (twoReal[BGW.StableTrees.Scalar.stableDensity._proof_1] * Real.pi) * (∫ (θ : ℝ), Scalar.stableCF α θ * cexp (-((↑θ : ℂ) * (↑x : ℂ) * I))).re
theorem BGW.StableTrees.stableLaw._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.stableLaw._proof_1 : ∀ θ : ℝ, 1 < θ ∧ θ ≤ 2 → @IsProbabilityMeasure ℝ Real.measurableSpace
    (@Measure.withDensity ℝ (@MeasureSpace.toMeasurableSpace ℝ _) volume fun x => ENNReal.ofReal (Scalar.stableDensity θ x)) := by sorry
theorem BGW.StableTrees.stableLaw._proof_3 : IsProbabilityMeasure (Measure.dirac (0 : ℝ)) := by sorry
/-- The law of `X_θ(1)`, for `1 < θ ≤ 2` (the Dirac mass at `0` for other values of `θ`). -/
noncomputable def BGW.StableTrees.stableLaw (θ : ℝ) : ProbabilityMeasure ℝ :=
  if hθ : (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLaw._proof_2] then
    (⟨volume.withDensity fun (x : ℝ) => ENNReal.ofReal (Scalar.stableDensity θ x), stableLaw._proof_1 θ hθ⟩ :
      { μ : Measure ℝ // IsProbabilityMeasure μ })
  else (⟨Measure.dirac (0 : ℝ), stableLaw._proof_3⟩ : { μ : Measure ℝ // IsProbabilityMeasure μ })
/-- The law of `X_θ(t)`, that is of `t^(1/θ) X_θ(1)`. -/
noncomputable def BGW.StableTrees.stableLawAt (θ : ℝ) (t : ℝ) : ProbabilityMeasure ℝ := (stableLaw θ).map fun (x : ℝ) => t ^ ((1 : ℝ) / θ) * x
namespace BGW.StableTrees
/-- `P` is the law on `D([0,T])` of the stable Lévy process `X_θ`: it starts from `0` and its
increments are independent, with laws `stableLawAt`. -/
structure IsStableLevyLaw (θ T : ℝ) (P : ProbabilityMeasure (D T ℝ)) : Prop where
    start : ∀ h : 0 ≤ T, ∀ᵐ f : D T ℝ ∂(P : Measure (D T ℝ)), f ⟨0, le_rfl, h⟩ = 0
    increments : ∀ (k : ℕ) (t : Fin (k + 1) → Set.Icc (0 : ℝ) T),
    StrictMono t → (t 0 : ℝ) = 0 →
    Measure.map (fun f : D T ℝ => fun i : Fin k => f (t i.succ) - f (t i.castSucc))
      (P : Measure (D T ℝ)) =
      Measure.pi (fun i : Fin k =>
        (stableLawAt θ ((t i.succ : ℝ) - t i.castSucc) : Measure ℝ))
end BGW.StableTrees
theorem BGW.StableTrees.stableProcessLaw._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.stableProcessLaw._proof_2 : ∀ (θ T : ℝ), ((1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ (0 : ℝ) < T → ∃ (P : ProbabilityMeasure (D T ℝ)), IsStableLevyLaw θ T P := by sorry
theorem BGW.Skorokhod.ofContinuous._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)),
  IsCadlag (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E) := by sorry
noncomputable def BGW.Skorokhod.ofContinuous.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)) : D T E :=
  { toFun := (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E), isCadlag' := ofContinuous._proof_1 f : D T E }
theorem BGW.StableTrees.stableProcessLaw._proof_3 : ∀ (T : ℝ), IsProbabilityMeasure (Measure.dirac (ofContinuous (ContinuousMap.const (↑(Icc (0 : ℝ) T) : Type) (0 : ℝ)))) := by sorry
/-- The law of the stable Lévy process `X_θ` on `[0,T]`. -/
noncomputable def BGW.StableTrees.stableProcessLaw (θ : ℝ) (T : ℝ) : ProbabilityMeasure (D T ℝ) :=
  if h : ((1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ (0 : ℝ) < T then Classical.choose (stableProcessLaw._proof_2 θ T h)
  else
    (⟨Measure.dirac (ofContinuous (ContinuousMap.const (↑(Icc (0 : ℝ) T) : Type) (0 : ℝ))), stableProcessLaw._proof_3 T⟩ :
      { μ : Measure (D T ℝ) // IsProbabilityMeasure μ })

/-! ## Local paths and the local stable law -/

/-- The càdlàg functions on `[0,∞)`. -/
noncomputable def BGW.Skorokhod.DLoc : Type := { f : ℝ≥0 → ℝ // IsCadlag f }
attribute [reducible] BGW.Skorokhod.DLoc
noncomputable def BGW.Skorokhod.DLoc.eval (t : ℝ≥0) (f : DLoc) : ℝ := (↑f : ℝ≥0 → ℝ) t
/-- The σ-algebra generated by the evaluations `f ↦ f(t)`. -/
noncomputable def BGW.Skorokhod.DLoc.instMeasurableSpace : MeasurableSpace DLoc :=
  ⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance
attribute [instance, instance_reducible] BGW.Skorokhod.DLoc.instMeasurableSpace
theorem BGW.Skorokhod.restrict._proof_2 : ∀ {T a : ℝ}, a ≤ T → ∀ (t : (↑(Icc (0 : ℝ) a) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T := by sorry
theorem BGW.Skorokhod.restrict._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
    (f : (↑(Icc (0 : ℝ) T) : Type) → E)
      (⟨(↑t : ℝ), (⟨t.property.left, LE.le.trans t.property.right haT⟩ : (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T)⟩ :
        { x : ℝ // x ∈ Icc (0 : ℝ) T }) := by sorry
/-- The restriction to `[0,a]` of a path on `[0,T]`. -/
noncomputable def BGW.Skorokhod.restrict.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E) : D a E :=
  {
    toFun := fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
      (f : (↑(Icc (0 : ℝ) T) : Type) → E) (⟨(↑t : ℝ), restrict._proof_2 haT t⟩ : { x : ℝ // x ∈ Icc (0 : ℝ) T }),
    isCadlag' := restrict._proof_1 haT f : D a E }
theorem BGW.Skorokhod.CompatiblePaths._proof_1 : ∀ (b : ℕ → ℝ), StrictMono b → ∀ (n : ℕ), b n ≤ᵣ b n.succ := by sorry
/-- The sequences of paths on `[0, b 0]`, `[0, b 1]`, …, each one extending the previous one. -/
noncomputable def BGW.Skorokhod.CompatiblePaths (b : ℕ → ℝ) (hb : StrictMono b) : Type :=
  { p : (n : ℕ) → D (b n) ℝ // ∀ (n : ℕ), Skorokhod.restrict (CompatiblePaths._proof_1 b hb n) (p (n + (1 : ℕ))) = p n }
attribute [reducible] BGW.Skorokhod.CompatiblePaths
theorem BGW.Skorokhod.strictMono_succHorizon : StrictMono fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ) := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
noncomputable def BGW.Skorokhod.instMeasurableSpaceCompatiblePaths (b : ℕ → ℝ) (hb : StrictMono b) : MeasurableSpace (CompatiblePaths b hb) :=
  (inferInstance : MeasurableSpace (Subtype _))
attribute [instance, instance_reducible] BGW.Skorokhod.instMeasurableSpaceCompatiblePaths
noncomputable def BGW.Skorokhod.CompatiblePaths.coord {b : ℕ → ℝ} {hb : StrictMono b} (n : ℕ) (p : CompatiblePaths b hb) : D (b n) ℝ :=
  (↑p : (n : ℕ) → D (b n) ℝ) n
theorem BGW.StableTrees.stableLocalLaw._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
-- The compatible sequences of paths on `[0,1]`, `[0,2]`, …
local notation "unitPaths" => CompatiblePaths (fun n : ℕ => (n : ℝ) + 1) strictMono_succHorizon
theorem BGW.StableTrees.stableLocalLaw._proof_3 : ∀ θ : ℝ, 1 < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLocalLaw._proof_2] →
    ∃ P : ProbabilityMeasure unitPaths, ∀ n : ℕ, Measure.map (CompatiblePaths.coord n) (P : Measure unitPaths) =
      (stableProcessLaw θ ((n : ℝ) + 1) : Measure (D ((n : ℝ) + 1) ℝ)) := by sorry
theorem BGW.Skorokhod.DLoc.toCompatible._proof_3 : ∀ (n : ℕ), (↑n : ℝ) + (1 : ℝ) ≤ᵣ (↑n.succ : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.restrict._proof_2 : ∀ (T : ℝ≥0) (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.restrict._proof_1 : ∀ (T : ℝ≥0) (f : DLoc),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
    (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), t.property.left⟩ : { r : ℝ // (0 : ℝ) ≤ r }) := by sorry
/-- The restriction to `[0,T]` of a path on `[0,∞)`. -/
noncomputable def BGW.Skorokhod.DLoc.restrict (T : ℝ≥0) (f : DLoc) : D (↑T : ℝ) ℝ :=
  {
    toFun := fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
      (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), DLoc.restrict._proof_2 T t⟩ : { r : ℝ // (0 : ℝ) ≤ r }),
    isCadlag' := DLoc.restrict._proof_1 T f : D (↑T : ℝ) ℝ }
theorem BGW.Skorokhod.DLoc.toCompatible._proof_1 : ∀ (n : ℕ), (0 : ℝ) ≤ (↑n : ℝ) + (1 : ℝ) := by sorry
-- The restriction to `[0,n+1]` of a path on `[0,n+2]`, the restrictions of `f` to `[0,1]`, `[0,2]`, …, and the
-- condition defining `unitPaths`.
local notation "restrictTo[" n "," h "]" => @Skorokhod.restrict (unitHorizons (Nat.succ n)) ℝ _ (unitHorizons n) h
local macro "restrictions[" f:term "]" : term =>
  `((fun n : ℕ => DLoc.restrict ⟨(n : ℝ) + 1, DLoc.toCompatible._proof_1 n⟩ $f))
local macro "isCompatible" : term => `((fun p : (n : ℕ) → paths[(unitHorizons n)] =>
  ∀ n : ℕ, restrictTo[n, DLoc.toCompatible._proof_3 n] (p (n + 1)) = p n))
theorem BGW.Skorokhod.DLoc.toCompatible._proof_2 : ∀ (f : DLoc) (n : ℕ), @Eq (paths[(unitHorizons n)])
    (restrictTo[n, CompatiblePaths._proof_1 unitHorizons strictMono_succHorizon n] (restrictions[f] (n + 1)))
    (restrictions[f] n) := by sorry
/-- The restrictions of a path to `[0,1]`, `[0,2]`, … -/
noncomputable def BGW.Skorokhod.DLoc.toCompatible : DLoc → unitPaths :=
  fun f => @Subtype.mk ((n : ℕ) → paths[(unitHorizons n)]) isCompatible restrictions[f] (DLoc.toCompatible._proof_2 f)
theorem BGW.Skorokhod.DLoc.glue._proof_3 : ∀ (t : ℝ≥0), (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ (↑⌈(↑t : ℝ)⌉₊ : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.glue._proof_1 : ∀ (t : ℝ≥0), (↑t : ℝ) ≤ᵣ (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊ := by sorry
theorem BGW.Skorokhod.DLoc.glue._proof_2 : ∀ (p : unitPaths), IsCadlag fun t : ℝ≥0 =>
    (p.1 ⌈(t : ℝ)⌉₊ : Icc (0 : ℝ) (unitHorizons ⌈(t : ℝ)⌉₊) → ℝ)
      ⟨(t : ℝ), (⟨t.property, DLoc.glue._proof_1 t⟩ : (0 : ℝ) ≤ᵣ (t : ℝ) ∧ (t : ℝ) ≤ᵣ unitHorizons ⌈(t : ℝ)⌉₊)⟩ := by sorry
/-- The path on `[0,∞)` with given restrictions to `[0,1]`, `[0,2]`, … -/
noncomputable def BGW.Skorokhod.DLoc.glue : unitPaths → DLoc :=
  fun p => ⟨fun t => (@Subtype.val _ isCompatible p ⌈(t : ℝ)⌉₊ : Icc (0 : ℝ) (unitHorizons ⌈(t : ℝ)⌉₊) → ℝ)
    ⟨(t : ℝ), DLoc.glue._proof_3 t⟩, DLoc.glue._proof_2 p⟩
theorem BGW.Skorokhod.DLoc.glue_toCompatible : ∀ (f : DLoc), DLoc.glue f.toCompatible = f := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
theorem BGW.Skorokhod.DLoc.toCompatible_glue : ∀ (p : unitPaths), (DLoc.glue p).toCompatible = p := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
-- The bijection between the paths on `[0,∞)` and the compatible sequences of paths on `[0,1]`, `[0,2]`, …
local notation "pathEquiv" => Equiv.mk DLoc.toCompatible DLoc.glue DLoc.glue_toCompatible DLoc.toCompatible_glue
theorem BGW.Skorokhod.DLoc.measurableEquivCompatible._proof_1 : Measurable (pathEquiv : DLoc → unitPaths) := by sorry
theorem BGW.Skorokhod.DLoc.measurableEquivCompatible._proof_2 : Measurable ((pathEquiv).symm : unitPaths → DLoc) := by sorry
noncomputable def BGW.Skorokhod.DLoc.measurableEquivCompatible : DLoc ≃ᵐ unitPaths :=
  let __Equiv : DLoc ≃ unitPaths := pathEquiv
  { toEquiv := __Equiv, measurable_toFun := DLoc.measurableEquivCompatible._proof_1,
    measurable_invFun := DLoc.measurableEquivCompatible._proof_2 : DLoc ≃ᵐ unitPaths }
theorem BGW.Skorokhod.DLoc.zero._proof_1 : IsCadlag fun (x : ℝ≥0) => (0 : ℝ) := by sorry
noncomputable def BGW.Skorokhod.DLoc.zero : DLoc := (⟨fun (x : ℝ≥0) => (0 : ℝ), DLoc.zero._proof_1⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.StableTrees.stableLocalLaw._proof_4 : IsProbabilityMeasure (Measure.dirac DLoc.zero) := by sorry
/-- The law of the stable Lévy process `X_θ` on `[0,∞)`: its restrictions to `[0,1]`, `[0,2]`, … have
the laws `stableProcessLaw`. -/
noncomputable def BGW.StableTrees.stableLocalLaw (θ : ℝ) : ProbabilityMeasure DLoc :=
  if hθ : (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLocalLaw._proof_2] then
    (Classical.choose (stableLocalLaw._proof_3 θ hθ)).map (DLoc.measurableEquivCompatible.symm : unitPaths → DLoc)
  else (⟨Measure.dirac DLoc.zero, stableLocalLaw._proof_4⟩ : { μ : Measure DLoc // IsProbabilityMeasure μ })

/-! ## Excursions, the Itô excursion measure and the normalized excursion -/

/-- The path `p.1` starts from `0`, is nonnegative and vanishes from the positive time `p.2` on. -/
noncomputable def BGW.StableTrees.IsExcursionTag (p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)) : Prop :=
  (↑p.1 : ℝ≥0 → ℝ) (0 : ℝ≥0) = (0 : ℝ) ∧
    (∀ (t : ℝ≥0), (0 : ℝ) ≤ (↑p.1 : ℝ≥0 → ℝ) t) ∧ ∀ (t : ℝ≥0), (↑p.2 : ℝ≥0) ≤ t → (↑p.1 : ℝ≥0 → ℝ) t = (0 : ℝ)
/-- An excursion: a nonnegative path started from `0`, with a positive time, its lifetime, from which it
vanishes. The type does not ask that this time be the first zero. -/
noncomputable def BGW.StableTrees.Excursion : Type := { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p }
attribute [reducible] BGW.StableTrees.Excursion
noncomputable def BGW.StableTrees.instMeasurableSpaceExcursion : MeasurableSpace Excursion :=
  (inferInstance : MeasurableSpace {p : DLoc × Set.Ioi (0 : ℝ≥0) // IsExcursionTag p})
attribute [instance, instance_reducible] BGW.StableTrees.instMeasurableSpaceExcursion
theorem BGW.StableTrees.zeroLoc._proof_1 : IsCadlag fun (x : ℝ≥0) => (0 : ℝ) := by sorry
noncomputable def BGW.StableTrees.zeroLoc : DLoc := (⟨fun (x : ℝ≥0) => (0 : ℝ), zeroLoc._proof_1⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.StableTrees.junkExcursion._proof_2 : (1 : ℝ≥0) ∈ Ioi (0 : ℝ≥0) := by sorry
theorem BGW.StableTrees.junkExcursion._proof_1 : IsExcursionTag (zeroLoc, (⟨(1 : ℝ≥0), mem_Ioi.mpr (@one_pos NNReal NNReal.instZero NNReal.instOne NNReal.instPartialOrder
  (@FloorSemiring.instZeroLEOneClass NNReal NNReal.instSemiring NNReal.instPartialOrder NNReal.instFloorSemiring)
  (@NeZero.charZero_one NNReal (@AddCommMonoidWithOne.toAddMonoidWithOne NNReal (@NonAssocSemiring.toAddCommMonoidWithOne NNReal
  (@Semiring.toNonAssocSemiring NNReal NNReal.instSemiring))) (@FloorSemiring.instCharZero NNReal NNReal.instSemiring
  NNReal.instPartialOrder NNReal.instFloorSemiring)))⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by sorry
/-- The zero path with lifetime `1`, a value for undefined excursions. -/
noncomputable def BGW.StableTrees.junkExcursion : Excursion :=
  (⟨(zeroLoc, (⟨(1 : ℝ≥0), junkExcursion._proof_2⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })), junkExcursion._proof_1⟩ :
    { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
theorem BGW.StableTrees.toProbOrJunk._proof_1 : IsProbabilityMeasure (Measure.dirac junkExcursion) := by sorry
/-- The measure `μ` if it has total mass one, and a Dirac mass otherwise. -/
noncomputable def BGW.StableTrees.toProbOrJunk (μ : Measure Excursion) : ProbabilityMeasure Excursion :=
  if h : IsProbabilityMeasure μ then (⟨μ, h⟩ : { μ : Measure Excursion // IsProbabilityMeasure μ })
  else (⟨Measure.dirac junkExcursion, toProbOrJunk._proof_1⟩ : { μ : Measure Excursion // IsProbabilityMeasure μ })
theorem BGW.StableTrees.unitExcursionMeasure._proof_1 : scalarTowerENN := by sorry
theorem BGW.StableTrees.isCadlag_scaleLoc : ∀ (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (f : DLoc),
  IsCadlag fun (t : ℝ≥0) => (↑c : ℝ) ^ ((1 : ℝ) / θ) * (↑f : ℝ≥0 → ℝ) (t / (↑c : ℝ).toNNReal) := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
/-- The stable scaling `t ↦ c^(1/θ) f(t/c)`. -/
noncomputable def BGW.StableTrees.scaleLoc (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (f : DLoc) : DLoc :=
  (⟨fun (t : ℝ≥0) => (↑c : ℝ) ^ ((1 : ℝ) / θ) * (↑f : ℝ≥0 → ℝ) (t / (↑c : ℝ).toNNReal), isCadlag_scaleLoc θ c f⟩ :
    { f : ℝ≥0 → ℝ // IsCadlag f })
noncomputable def BGW.StableTrees.Excursion.path (e : Excursion) : DLoc := (↑e : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)).1
noncomputable def BGW.StableTrees.Excursion.lifetime (e : Excursion) : ℝ≥0 := (↑(↑e : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)).2 : ℝ≥0)
theorem BGW.StableTrees.excursionScale._proof_1 : ∀ (c : Set.Ioi (0 : ℝ)) (e : Excursion), zeroRSemiring <ᵣ mulRSemiring (coeNNSemiring (Real.toNNReal c.val)) (coeNNSemiring e.lifetime) := by sorry
theorem BGW.StableTrees.Excursion.lifetime_pos : ∀ (e : Excursion), (0 : ℝ≥0) < e.lifetime := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
theorem BGW.StableTrees.isExcursionTag_scale : ∀ (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (e : Excursion),
  IsExcursionTag
    (scaleLoc θ c e.path,
      (⟨(↑c : ℝ).toNNReal * e.lifetime, mul_pos (Real.toNNReal_pos.mpr c.property) (Excursion.lifetime_pos e)⟩ :
        { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
noncomputable def BGW.StableTrees.excursionScale (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (e : Excursion) : Excursion :=
  (⟨(scaleLoc θ c e.path,
        (⟨(↑c : ℝ).toNNReal * e.lifetime, excursionScale._proof_1 c e⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })),
      isExcursionTag_scale θ c e⟩ :
    { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
theorem BGW.StableTrees.normalizeExc._proof_1 : ∀ (e : Excursion), zeroRField <ᵣ invRField (↑e.lifetime : ℝ) := by sorry
/-- The excursion rescaled to have lifetime `1`. -/
noncomputable def BGW.StableTrees.normalizeExc (θ : ℝ) (e : Excursion) : Excursion :=
  excursionScale θ (⟨(↑e.lifetime : ℝ)⁻¹, normalizeExc._proof_1 e⟩ : { x : ℝ // x ∈ Ioi (0 : ℝ) }) e
noncomputable def BGW.Skorokhod.DLoc.strictPassageBelow (x : ℝ) (f : DLoc) : WithTop ℝ≥0 :=
  ⨅ (t : ℝ≥0), ⨅ (_ : (↑f : ℝ≥0 → ℝ) t < x), (↑t : WithTop ℝ≥0)
/-- The first passage time `inf {t : f(t) < -x}`, possibly infinite. -/
noncomputable def BGW.StableTrees.firstPassageBelow (x : ℝ≥0) (f : DLoc) : WithTop ℝ≥0 := DLoc.strictPassageBelow (-(↑x : ℝ)) f
/-- The left limit at `x` of the first passage times. -/
noncomputable def BGW.StableTrees.passageTimeMinus (x : ℝ≥0) (f : DLoc) : ℝ≥0 :=
  WithTop.untopD (0 : ℝ≥0) (⨆ (y : (↑(Iio x) : Type)), firstPassageBelow (↑y : ℝ≥0) f)
noncomputable def BGW.StableTrees.passageTime (x : ℝ≥0) (f : DLoc) : ℝ≥0 := WithTop.untopD (0 : ℝ≥0) (firstPassageBelow x f)
/-- The levels `x` at which an excursion of `f` above its running infimum starts. -/
noncomputable def BGW.StableTrees.passageJumpSet (f : DLoc) : Set ℝ≥0 := {x : ℝ≥0 | (0 : ℝ≥0) < x ∧ passageTimeMinus x f < passageTime x f}
/-- `f` makes an excursion above the level `f(g) = f(d)` between the times `g < d`. -/
noncomputable def BGW.StableTrees.cutValid (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : Prop :=
  g < d ∧ (↑f : ℝ≥0 → ℝ) d = (↑f : ℝ≥0 → ℝ) g ∧ ∀ (t : ℝ≥0), g ≤ t → t ≤ d → (↑f : ℝ≥0 → ℝ) g ≤ (↑f : ℝ≥0 → ℝ) t
theorem BGW.StableTrees.isCadlag_stopLoc : ∀ (a : ℝ≥0) (f : DLoc), IsCadlag fun (t : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (min t a) := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
noncomputable def BGW.StableTrees.stopLoc (a : ℝ≥0) (f : DLoc) : DLoc :=
  (⟨fun (t : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (min t a), isCadlag_stopLoc a f⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.Skorokhod.DLoc.shift._proof_2 : ∀ (s : ℝ≥0) (f : DLoc), IsCadlag fun (u : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (s + u) - (↑f : ℝ≥0 → ℝ) s := by sorry
noncomputable def BGW.Skorokhod.DLoc.shift (s : ℝ≥0) (f : DLoc) : DLoc :=
  (⟨fun (u : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (s + u) - (↑f : ℝ≥0 → ℝ) s, DLoc.shift._proof_2 s f⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
noncomputable def BGW.StableTrees.cutPath (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : DLoc := stopLoc (d - g) (DLoc.shift g f)
theorem BGW.StableTrees.excursionCut._proof_1 : ∀ (g d : NNReal) (f : DLoc), cutValid g d f → @LT.lt NNReal (@Preorder.toLT NNReal (@PartialOrder.toPreorder NNReal
  NNReal.instPartialOrder)) (@OfNat.ofNat NNReal (nat_lit 0) (@Zero.toOfNat0 NNReal (@AddZero.toZero NNReal (@AddZeroClass.toAddZero
  NNReal (@AddMonoid.toAddZeroClass NNReal (@AddCommMonoid.toAddMonoid NNReal (@Semiring.toAddCommMonoid NNReal
  NNReal.instSemiring))))))) (@HSub.hSub NNReal NNReal NNReal (@instHSub NNReal NNReal.instSub) d g) := by sorry
theorem BGW.StableTrees.isExcursionTag_cutPath : ∀ {g d : ℝ≥0} {f : DLoc} (h : cutValid g d f),
  IsExcursionTag (cutPath g d f, (⟨d - g, tsub_pos_of_lt h.left⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
/-- The excursion `t ↦ f((g + t) ∧ d) - f(g)` of `f` between the times `g` and `d`. -/
noncomputable def BGW.StableTrees.excursionCut (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : Excursion :=
  if h : cutValid g d f then
    (⟨(cutPath g d f, (⟨d - g, excursionCut._proof_1 g d f h⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })),
        isExcursionTag_cutPath h⟩ :
      { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
  else junkExcursion
/-- The excursion of `f` above its running infimum at the level `-x`. -/
noncomputable def BGW.StableTrees.jumpExcursion (x : ℝ≥0) (f : DLoc) : Excursion := excursionCut (passageTimeMinus x f) (passageTime x f) f
/-- The point measure of the excursions of `f` above its running infimum, indexed by their levels. -/
noncomputable def BGW.StableTrees.excursionPointMeasure (f : DLoc) : Measure (ℝ≥0 × Excursion) :=
  if (passageJumpSet f).Countable then
    Measure.sum fun (x : (↑(passageJumpSet f) : Type)) => Measure.dirac ((↑x : ℝ≥0), jumpExcursion (↑x : ℝ≥0) f)
  else (0 : Measure (ℝ≥0 × Excursion))
/-- The Itô excursion measure of `X_θ` above its running infimum: the intensity measure of the
excursions with level in `(0,1]`. -/
noncomputable def BGW.StableTrees.excursionMeasure (θ : ℝ) : Measure Excursion :=
  (Measure.map
      (fun (f : DLoc) => Measure.map Prod.snd ((excursionPointMeasure f).restrict (Ioc (0 : ℝ≥0) (1 : ℝ≥0) ×ˢ univ)))
      (↑(stableLocalLaw θ) : Measure DLoc)).join
/-- The excursion measure restricted to the excursions with lifetime larger than `a`. -/
noncomputable def BGW.StableTrees.excursionTail (θ : ℝ) (a : ℝ) : Measure Excursion :=
  (excursionMeasure θ).restrict {e : Excursion | a < (↑e.lifetime : ℝ)}
attribute [local instance high] BGW.StableTrees.unitExcursionMeasure._proof_1 in
/-- The image of the excursion measure, restricted to lifetimes larger than `1`, by the scaling to
lifetime `1`, multiplied by `Γ(1 - 1/θ)` to have total mass one. -/
noncomputable def BGW.StableTrees.unitExcursionMeasure (θ : ℝ) : Measure Excursion :=
  ENNReal.ofReal (Real.Gamma (1 - 1 / θ)) • Measure.map (normalizeExc θ) (excursionTail θ 1)
/-- The normalized unit excursion measure has total mass one, so `unitExcursionLaw θ` is
`unitExcursionMeasure θ` itself and not the default Dirac mass of `toProbOrJunk`. -/
theorem BGW.StableTrees.isProbabilityMeasure_unitExcursionMeasure {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    IsProbabilityMeasure (unitExcursionMeasure θ) := by sorry
/-- The law of the excursion with lifetime `1`: `unitExcursionMeasure θ`, which has mass one. -/
noncomputable def BGW.StableTrees.unitExcursionLaw (θ : ℝ) : ProbabilityMeasure Excursion := toProbOrJunk (unitExcursionMeasure θ)
noncomputable def BGW.StableTrees.excursionRestrict (T : ℝ≥0) (e : Excursion) : D (↑T : ℝ) ℝ := DLoc.restrict T e.path
/-- Law of the normalized excursion `X^ex_θ` of the spectrally positive `θ`-stable Lévy process
`X_θ` with `E exp(-λ X_θ(t)) = exp(t λ^θ)`, as a random path in `D([0,1])`. -/
noncomputable def BGW.StableTrees.levyExcLaw (θ : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (unitExcursionLaw θ).map (excursionRestrict 1)

/-! ## A measurable enumeration of the jumps of a path -/

namespace BGW.Skorokhod
-- The order and the suprema `⨆` of σ-algebras on `DLoc` through the complete lattice structure.
local notation "leσ" => @LE.le (MeasurableSpace DLoc) (@Preorder.toLE _ (@PartialOrder.toPreorder _
  (@CompleteSemilatticeInf.toPartialOrder _ (@CompleteLattice.toCompleteSemilatticeInf _ MeasurableSpace.instCompleteLattice))))
local notation "supσ" => @iSup (MeasurableSpace DLoc) _ (@CompleteSemilatticeSup.toSupSet _
  (@CompleteLattice.toCompleteSemilatticeSup _ MeasurableSpace.instCompleteLattice))
theorem DLoc.rawFiltration._proof_1 : ∀ (s t : ℝ≥0), s ≤ t →
    leσ (supσ fun i : ℝ≥0 => supσ fun _ : i ≤ s => MeasurableSpace.comap (DLoc.eval i) inferInstance)
      (supσ fun i : ℝ≥0 => supσ fun _ : i ≤ t => MeasurableSpace.comap (DLoc.eval i) inferInstance) := by sorry
theorem DLoc.rawFiltration._proof_2 : ∀ (t : ℝ≥0),
    leσ (supσ fun i : ℝ≥0 => supσ fun _ : i ≤ t => MeasurableSpace.comap (DLoc.eval i) inferInstance)
      (inferInstance : MeasurableSpace DLoc) := by sorry
/-- The natural filtration `F_t = σ(f(s), s ≤ t)`. -/
noncomputable def DLoc.rawFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace DLoc) where
  seq t := ⨆ s ≤ t, MeasurableSpace.comap (DLoc.eval s) inferInstance
  mono' := DLoc.rawFiltration._proof_1
  le' := DLoc.rawFiltration._proof_2
/-- The right-continuous filtration `⋂_{u > t} F_u`. -/
noncomputable def DLoc.filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace DLoc) :=
  DLoc.rawFiltration.rightCont

/-- There are countably many stopping times such that every time `t > 0` at which a path jumps, upwards
or downwards, is one of them. -/
theorem exists_jumpStoppingTimes :
    ∃ J : ℕ → DLoc → WithTop ℝ≥0,
      (∀ n, IsStoppingTime DLoc.filtration (J n)) ∧
      ∀ (f : DLoc) (t : ℝ≥0), 0 < t → f.1 t ≠ Function.leftLim f.1 t →
        ∃ n, J n f = (t : WithTop ℝ≥0) := by
  sorry -- Existence theorem from which `localJumpTimeCover` chooses its value.

theorem extendToDLoc._proof_1 : ∀ (T u : ℝ≥0), (0 : ℝ) ≤ᵣ min (u : ℝ) T ∧ min (u : ℝ) T ≤ᵣ (T : ℝ) := by sorry
theorem extendToDLoc._proof_2 : ∀ (T : ℝ≥0) (x : {r : ℝ // 0 ≤ r}), (0 : ℝ) ≤ᵣ minR (x : ℝ) T ∧ minR (x : ℝ) T ≤ᵣ (T : ℝ) := by sorry
theorem extendToDLoc._proof_3 : ∀ (T : ℝ≥0), Continuous fun x : {r : ℝ // 0 ≤ r} =>
    (⟨minR (x : ℝ) T, extendToDLoc._proof_2 T x⟩ : Set.Icc (0 : ℝ) T) := by sorry
theorem extendToDLoc._proof_4 : ∀ (T : ℝ≥0) (f : D (T : ℝ) ℝ),
    @Continuous ℝ≥0 (Set.Icc (0 : ℝ) T) _ _ (fun u => ⟨min (u : ℝ) T, extendToDLoc._proof_1 T u⟩) →
      IsCadlag fun u : ℝ≥0 => f ⟨min (u : ℝ) T, extendToDLoc._proof_1 T u⟩ := by sorry
/-- The path on `[0,∞)` equal to `f` on `[0,T]` and constant from the time `T` on. -/
noncomputable def extendToDLoc (T : ℝ≥0) (f : D (T : ℝ) ℝ) : DLoc :=
  let κ : ℝ≥0 → Set.Icc (0 : ℝ) (T : ℝ) := fun u => ⟨min (u : ℝ) T, extendToDLoc._proof_1 T u⟩
  have hκ : Continuous κ := extendToDLoc._proof_3 T
  ⟨fun u => f (κ u), extendToDLoc._proof_4 T f hκ⟩

/-- A sequence of stopping times given by `exists_jumpStoppingTimes`. -/
noncomputable def localJumpTimeCover (n : ℕ) : DLoc → WithTop ℝ≥0 :=
  (Classical.choose exists_jumpStoppingTimes) n

theorem clampUnitTime._proof_1 : ∀ (u : ℝ≥0), (0 : ℝ) ≤ᵣ min (u : ℝ) 1 ∧ min (u : ℝ) 1 ≤ᵣ 1 := by sorry
noncomputable def clampUnitTime (u : ℝ≥0) : unitInterval := ⟨min (u : ℝ) 1, clampUnitTime._proof_1 u⟩

/-- A sequence of random times in `[0,1]` containing all the jump times of `f`. Some of them may not be
jump times. -/
noncomputable def unitJumpTimeCover (n : ℕ) (f : D 1 ℝ) : unitInterval :=
  clampUnitTime ((localJumpTimeCover n (extendToDLoc 1 f)).untopD 0)

/-- The jump `f(t) - f(t-)`. -/
noncomputable def pathJump (f : D 1 ℝ) (t : unitInterval) : ℝ := f t - Function.leftLim f t

/-- The infimum of `Z` on `[a,b]`. -/
noncomputable def unitWindowInf (Z : D 1 ℝ) (a b : ℝ) : ℝ :=
  sInf (Z '' {t : unitInterval | (t : ℝ) ∈ Set.Icc a b})

/-- `s < t` and `t = inf {u > s : Z u ≤ Z (s-)}`, where `Z (s-)` is the left limit of `Z` at `s`. -/
def IsUnitFirstReturn (Z : D 1 ℝ) (s t : unitInterval) : Prop :=
  s < t ∧ (t : ℝ) = sInf (Subtype.val '' {u : unitInterval | s < u ∧ Z u ≤ Function.leftLim Z s})

end BGW.Skorokhod

/-! ## Disk geometry and path-coded laminations -/

namespace BGW.Laminations
/-- The closed unit disk of `ℂ`. -/
abbrev ClosedDisk := @Metric.closedBall ℂ complexPseudoMetricNF 0 1

attribute [local instance] CommCStarAlgebra.toNormedCommRing in
/-- The Borel σ-algebra of the Hausdorff topology on the nonempty compact subsets of the disk. -/
noncomputable scoped instance instMeasurableSpaceLaminationCompacts :
    MeasurableSpace (NonemptyCompacts ClosedDisk) := borel _

theorem boundaryPoint._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem boundaryPoint._proof_1 : ∀ (t : unitInterval), Complex.exp (-2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) ∈ ClosedDisk := by sorry
/-- The point `exp(-2iπt)`. -/
noncomputable def boundaryPoint (t : unitInterval) : ClosedDisk :=
  ⟨Complex.exp (-twoComplex[boundaryPoint._proof_2] * Real.pi * Complex.I * ((t : ℝ) : ℂ)),
    boundaryPoint._proof_1 t⟩

/-- The chord `[exp(-2iπs), exp(-2iπt)]`. -/
noncomputable def chord (s t : unitInterval) : Set ClosedDisk :=
  {z | (z : ℂ) ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ)}

/-- The union of the chords of a family `E` of pairs of times, and of the point `1`. -/
noncomputable def codedSet (E : Set (unitInterval × unitInterval)) : Set ClosedDisk :=
  chord 0 0 ∪ ⋃ p ∈ E, chord p.1 p.2

theorem codedCompactsOfRelation._proof_1 : ∀ (E : Set (unitInterval × unitInterval)), IsCompact (closure (codedSet E)) := by sorry
theorem codedCompactsOfRelation._proof_2 : ∀ (E : Set (unitInterval × unitInterval)), (closure (codedSet E)).Nonempty := by sorry
/-- The closure of `codedSet E`, as a nonempty compact subset of the disk. -/
noncomputable def codedCompactsOfRelation (E : Set (unitInterval × unitInterval)) : NonemptyCompacts ClosedDisk where
  carrier := closure (codedSet E)
  isCompact' := codedCompactsOfRelation._proof_1 E
  nonempty' := codedCompactsOfRelation._proof_2 E

abbrev IsFirstReturn (Z : D 1 ℝ) (s t : unitInterval) : Prop := BGW.Skorokhod.IsUnitFirstReturn Z s t

/-- The pairs `(s,t)` such that `s = t`, or `s < t` and `t = inf {u > s : Z u ≤ Z (s-)}`, or the same
with `s` and `t` exchanged. They code the lamination `L(Z)`. -/
def cadlagChordRelation (Z : D 1 ℝ) : Set (unitInterval × unitInterval) :=
  {p | p.1 = p.2 ∨ IsFirstReturn Z p.1 p.2 ∨ IsFirstReturn Z p.2 p.1}

/-! ## Triangulated laminations and the uniform stable triangulation -/

noncomputable abbrev cadlagWindowInf (Z : D 1 ℝ) (a b : ℝ) : ℝ := BGW.Skorokhod.unitWindowInf Z a b

theorem jumpLabelPoint._proof_1 : Fact (@LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ
    (@ConditionallyCompletePartialOrderSup.toPartialOrder ℝ _))) 0 1) := by sorry
attribute [local instance] jumpLabelPoint._proof_1 in
/-- The special vertex `p_u(x)` of the face of a jump time `u`, for a label `x ∈ [0,1]`: the first time
`r ≥ u` such that `Z r ≤ Z u - x ΔZ_u`, where `ΔZ_u` is the jump at `u`. There is equality at that time
if `Z` has no negative jump. -/
noncomputable def jumpLabelPoint (Z : D 1 ℝ) (u x : unitInterval) : unitInterval :=
  sInf {r : unitInterval | u ≤ r ∧ Z r ≤ Z u - (Z u - Function.leftLim Z u) * (x : ℝ)}

/-- The vertices of the face of a jump time `u`: the times `r ∈ [u, p_u(1)]` such that `Z r` is the
infimum of `Z` on `[u,r]`. -/
def faceBoundary (Z : D 1 ℝ) (u : unitInterval) : Set unitInterval :=
  {r | u ≤ r ∧ r ≤ jumpLabelPoint Z u 1 ∧ Z r = cadlagWindowInf Z (u : ℝ) (r : ℝ)}

/-- The chords added in the faces: for every time `u` of a positive jump, the special vertex
`p_u(ℓ(u))` is joined to all the vertices of the face. Pairs are taken in both orders. -/
def faceFanRelation (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval) : Set (unitInterval × unitInterval) :=
  {p | ∃ u, 0 < Z u - Function.leftLim Z u ∧ ∃ r ∈ faceBoundary Z u,
    p = (jumpLabelPoint Z u (ℓ u), r) ∨ p = (r, jumpLabelPoint Z u (ℓ u))}

/-- The chords of `L(Z)` and those added in its faces according to the labelling `ℓ`. -/
def triangulatedChordRelation (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval) : Set (unitInterval × unitInterval) :=
  cadlagChordRelation Z ∪ faceFanRelation Z ℓ

/-- The compact set `L(Z,ℓ)`: the lamination `L(Z)` triangulated according to the labelling `ℓ` of the
jumps of `Z`. -/
noncomputable def triangulatedCompacts (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (triangulatedChordRelation Z ℓ)

theorem seqJumpLabellingOf._proof_1 : ∀ (e : ℕ → D 1 ℝ → unitInterval) (Z : D 1 ℝ) (u : unitInterval),
    (0 < pathJump Z u ∧ ∃ n, e n Z = u) → ∃ n, e n Z = u := by sorry
open scoped Classical in
/-- The labelling of the jumps of `Z` by a sequence `ω`, given an enumeration `e` of times: the label of
a time `u` of a positive jump is `ω n`, with `n` the smallest index such that `e n Z = u`; the other
labels are `0`. -/
noncomputable def seqJumpLabellingOf (e : ℕ → D 1 ℝ → unitInterval) (Z : D 1 ℝ)
    (ω : ℕ → unitInterval) : unitInterval → unitInterval := fun u =>
  if h : 0 < pathJump Z u ∧ ∃ n, e n Z = u then ω (Nat.find (seqJumpLabellingOf._proof_1 e Z u h)) else 0

/-- The Borel σ-algebra of the Hausdorff topology on the nonempty compact subsets of the disk. -/
noncomputable local instance laminationCompactsMeasurableSpace :
    MeasurableSpace (NonemptyCompacts ClosedDisk) := borel _

theorem uniformStableTriangulationLawOf._proof_1 : ∀ (θ : ℝ) (e : ℕ → D 1 ℝ → unitInterval),
    IsProbabilityMeasure (((levyExcLaw θ : Measure (D 1 ℝ)).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).map
        (fun p => triangulatedCompacts p.1 (seqJumpLabellingOf e p.1 p.2))) := by sorry
/-- The pushforward of the product of the excursion law and the law of an independent sequence of
uniform labels on `[0,1]` by `(Z, ω) ↦ triangulatedCompacts Z (seqJumpLabellingOf e Z ω)`.
For `1 < θ < 2`, this is the law of `L(X^ex_θ, ℓ)` with independent uniform labels on the
positive jumps conditional on the excursion, provided `e` covers every positive jump almost surely
under the excursion law and the displayed compact-valued map is almost everywhere measurable under
the product law. If this measurability condition fails, `Measure.map` returns its default Dirac mass. -/
noncomputable def uniformStableTriangulationLawOf (θ : ℝ)
    (e : ℕ → D 1 ℝ → unitInterval) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨((levyExcLaw θ : Measure (D 1 ℝ)).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).map
        (fun p : D 1 ℝ × (ℕ → unitInterval) => triangulatedCompacts p.1 (seqJumpLabellingOf e p.1 p.2)),
    uniformStableTriangulationLawOf._proof_1 θ e⟩

/-- The law of the uniform `θ`-stable triangulation, for `1 < θ < 2`. -/
noncomputable def uniformStableTriangulationLaw (θ : ℝ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  uniformStableTriangulationLawOf θ unitJumpTimeCover

attribute [-instance] laminationCompactsMeasurableSpace

end BGW.Laminations

/-! ## Brownian motion -/

namespace MeasureTheory
theorem projectiveLimit._proof_1.{u_1, u_2} : ∀ {ι : Type u_2} {α : ι → Type u_1} [inst : ∀ i, MeasurableSpace (α i)],
    @LE.le (MeasurableSpace.{max u_2 u_1} (∀ i, α i)) (@Preorder.toLE (MeasurableSpace.{max u_2 u_1} (∀ i, α i))
      (@PartialOrder.toPreorder (MeasurableSpace.{max u_2 u_1} (∀ i, α i)) MeasurableSpace.instPartialOrder))
      MeasurableSpace.pi (MeasurableSpace.generateFrom.{max u_2 u_1} (measurableCylinders α)) := by sorry
variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {P : ∀ J : Finset ι, Measure (Π j : J, α j)}
variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)] [∀ I, IsFiniteMeasure (P I)]
theorem isSigmaSubadditive_projectiveFamilyContent (hP : IsProjectiveMeasureFamily P) : (projectiveFamilyContent hP).IsSigmaSubadditive := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
/-- The projective limit (Kolmogorov extension) of a projective family of finite measures. -/
noncomputable def projectiveLimit (P : ∀ J : Finset ι, Measure (Π j : J, α j)) [∀ i, IsFiniteMeasure (P i)] (hP : IsProjectiveMeasureFamily P) :
    Measure (Π i, α i) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders projectiveLimit._proof_1 (isSigmaSubadditive_projectiveFamilyContent hP)
end MeasureTheory

namespace ProbabilityTheory
/-- A process with the finite-dimensional laws of Brownian motion has a modification that is locally
Hölder continuous with every exponent less than `1/2`. -/
theorem IsPreBrownianReal.exists_continuous_modification.{u_2} {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsPreBrownianReal X P) : ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))), ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := by
  sorry -- Existence theorem from which `IsPreBrownianReal.mk` chooses its value.
theorem IsPreBrownianReal.mk._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- A continuous modification of a process with the finite-dimensional laws of Brownian motion. -/
protected noncomputable def IsPreBrownianReal.mk.{u_2} {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (X : ℝ≥0 → Ω → ℝ)
    (h : IsPreBrownianReal X P) : ℝ≥0 → Ω → ℝ :=
  @Exists.choose (ℝ≥0 → Ω → ℝ) (fun Y => (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β)
      (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (twoReal[IsPreBrownianReal.mk._proof_1] * (n + 2 : ℕ))), ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U)
    h.exists_continuous_modification
/-- The covariance matrix `(s ∧ t)` of Brownian motion at finitely many times. -/
def brownianCovMatrix (I : Finset ℝ≥0) : Matrix I I ℝ := Matrix.of fun s t ↦ min s.1 t.1
theorem gaussianProjectiveFamily._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The finite-dimensional laws of Brownian motion. -/
noncomputable def gaussianProjectiveFamily (I : Finset ℝ≥0) : Measure (I → ℝ) := multivariateGaussian 0 (brownianCovMatrix I) |>.map
  (MeasurableEquiv.toLp (@OfNat.ofNat ℝ≥0∞ (nat_lit 2) (@instOfNatAtLeastTwo ℝ≥0∞ (nat_lit 2) _ gaussianProjectiveFamily._proof_1)) (I → ℝ)).symm
theorem isProjectiveMeasureFamily_gaussianProjectiveFamily : IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := by
  sorry -- Well-definedness fact used in a definition; its proof is omitted here.
theorem gaussianLimit._proof_1 : ∀ (i : ℝ≥0), TopologicalSpace.IsCompletelyPseudoMetrizableSpace ℝ := by sorry
theorem gaussianLimit._proof_2 : ∀ (i : Finset ℝ≥0), IsFiniteMeasure (gaussianProjectiveFamily i) := by sorry
/-- The law on the functions from `[0,∞)` to `ℝ` with the finite-dimensional laws of Brownian motion. -/
noncomputable def gaussianLimit : Measure (ℝ≥0 → ℝ) := @projectiveLimit ℝ≥0 (fun _ => ℝ) _ _ _ gaussianLimit._proof_1 _ gaussianProjectiveFamily
  gaussianLimit._proof_2 isProjectiveMeasureFamily_gaussianProjectiveFamily
def preBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
theorem isPreBrownianReal_preBrownian : IsPreBrownianReal preBrownian gaussianLimit := by sorry -- Well-definedness fact used in a definition; its proof is omitted here.
/-- Brownian motion, with continuous paths, on the probability space `(ℝ≥0 → ℝ, gaussianLimit)`. -/
noncomputable def brownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := isPreBrownianReal_preBrownian.mk
end ProbabilityTheory

/-! ## The Brownian triangulation -/

namespace BGW.ContinuumTrees

noncomputable def BrownianBridge.time (t : unitInterval) : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
theorem BrownianBridge.path._proof_1 : ∀ (ω : ℝ≥0 → ℝ), Continuous fun t : unitInterval =>
    brownian (BrownianBridge.time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω) := by sorry
/-- The Brownian bridge `B_t - B_0 - t (B_1 - B_0)`, `0 ≤ t ≤ 1`. -/
noncomputable def BrownianBridge.path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) where
  toFun t := brownian (BrownianBridge.time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω)
  continuous_toFun := BrownianBridge.path._proof_1 ω

/-- The minimum of `g` between the times `s` and `t`. -/
noncomputable def Coding.intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  sInf (g '' Set.uIcc s t)

theorem Coding.circularShift._proof_1 : ∀ (r t : unitInterval), Int.fract ((r : ℝ) + t) ∈ unitInterval := by sorry
/-- The time `r + t` modulo `1`. -/
noncomputable def Coding.circularShift (r t : unitInterval) : unitInterval :=
  ⟨Int.fract ((r : ℝ) + t), Coding.circularShift._proof_1 r t⟩

namespace Vervaat
/-- A continuous function on `[0,1]` has a first time of minimum. -/
theorem exists_firstMinimum (g : C(unitInterval, ℝ)) : ∃ r, IsLeast {t : unitInterval | g t = Coding.intervalMin g 0 1} r := by
  sorry -- Existence theorem from which `firstMinimum` chooses its value.
/-- The first time at which `g` attains its minimum. -/
noncomputable def firstMinimum (g : C(unitInterval, ℝ)) : unitInterval :=
  (exists_firstMinimum g).choose

theorem rotate._proof_1 : ∀ (g : C(unitInterval, ℝ)), g 0 = g 1 →
    ∀ (r : unitInterval), Continuous fun t : unitInterval => g (Coding.circularShift r t) := by sorry
/-- The path `t ↦ g(r + t)`, for a loop `g`, times being taken modulo `1`. -/
noncomputable def rotate (g : C(unitInterval, ℝ)) (hloop : g 0 = g 1) (r : unitInterval) : C(unitInterval, ℝ) where
  toFun t := g (Coding.circularShift r t)
  continuous_toFun := rotate._proof_1 g hloop r

theorem vervaat._proof_1 : ∀ (g : {g : C(unitInterval, ℝ) // g 0 = g 1}), g.1 0 = g.1 1 := by sorry
theorem vervaat._proof_2 : ∀ (g : {g : C(unitInterval, ℝ) // g 0 = g 1}),
    Continuous (⇑(rotate g.1 (vervaat._proof_1 g) (firstMinimum g.1)) -
      fun _ : unitInterval => Coding.intervalMin g.1 0 1) := by sorry
/-- The Vervaat transform of a loop `g`: time is shifted to the first time of minimum of `g`, and the
minimum is subtracted. -/
noncomputable def vervaat (g : {g : C(unitInterval, ℝ) // g 0 = g 1}) : C(unitInterval, ℝ) where
  toFun t := rotate g.1 (vervaat._proof_1 g) (firstMinimum g.1) t - Coding.intervalMin g.1 0 1
  continuous_toFun := vervaat._proof_2 g

end Vervaat

theorem VervaatBridge.path._proof_1 : ∀ (ω : ℝ≥0 → ℝ), BrownianBridge.path ω 0 = BrownianBridge.path ω 1 := by sorry
/-- The Vervaat transform of the Brownian bridge: a normalized Brownian excursion. -/
noncomputable def VervaatBridge.path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) :=
  Vervaat.vervaat ⟨BrownianBridge.path ω, VervaatBridge.path._proof_1 ω⟩

end BGW.ContinuumTrees

namespace BGW.Laminations

theorem continuousChordRelation._proof_1 : @Std.MinEqOr ℝ Real.instMin := by sorry
theorem continuousChordRelation._proof_2 : @Std.MaxEqOr ℝ Real.instMax := by sorry

/-- The pairs `(s,t)` such that `f(s) = f(t)` is the minimum of `f` between `s` and `t`. -/
def continuousChordRelation (f : C(unitInterval, ℝ)) : Set (unitInterval × unitInterval) :=
  {p | f (minU[continuousChordRelation._proof_1] p.1 p.2) = f (maxU[continuousChordRelation._proof_2] p.1 p.2) ∧
    f (minU[continuousChordRelation._proof_1] p.1 p.2) = BGW.ContinuumTrees.Coding.intervalMin f p.1 p.2}

/-- The compact set coded by a continuous function `f`. -/
noncomputable def continuousCompacts (f : C(unitInterval, ℝ)) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (continuousChordRelation f)

section
attribute [local instance] CommCStarAlgebra.toNormedCommRing

/-- The Brownian triangulation, coded by the normalized Brownian excursion. -/
noncomputable def brownianTriangulation (ω : ℝ≥0 → ℝ) : NonemptyCompacts ClosedDisk :=
  continuousCompacts (BGW.ContinuumTrees.VervaatBridge.path ω)

theorem brownianTriangulationLaw._proof_1 : IsProbabilityMeasure (Measure.map brownianTriangulation gaussianLimit) := by sorry
/-- The law of the Brownian triangulation. -/
noncomputable def brownianTriangulationLaw : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨Measure.map brownianTriangulation gaussianLimit, brownianTriangulationLaw._proof_1⟩

end

/-! ## The compact set drawn by a noncrossing tree, endpoints of chords -/

open BGW.Combinatorics.NonCrossingTree

theorem clockTime._proof_1 : @LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ
    (@SemilatticeInf.toPartialOrder ℝ infR))) 0 1 := by sorry
/-- The time `j/n` of the label `j`. -/
noncomputable def clockTime {n : ℕ} (j : Fin n) : unitInterval :=
  Set.projIcc 0 1 clockTime._proof_1 ((j : ℝ) / n)

/-- The edges of a noncrossing tree, as pairs of times taken in both orders. -/
def noncrossingTreeChordRelation {n : ℕ} (θ : NoncrossingTree n) : Set (unitInterval × unitInterval) :=
  {p | ∃ a b : Fin n, s(a, b) ∈ θ.edges ∧ p = (clockTime a, clockTime b)}

section
attribute [local instance] CommCStarAlgebra.toNormedCommRing

/-- The compact subset of the disk drawn by a noncrossing tree: the union of its edges. -/
noncomputable def noncrossingTreeCompacts {n : ℕ} (θ : NoncrossingTree n) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (noncrossingTreeChordRelation θ)

/-- The times `u` such that `exp(-2iπu)` is an endpoint of a nondegenerate chord contained in `L`. -/
def laminationEndpointTimes (L : NonemptyCompacts ClosedDisk) : Set unitInterval :=
  {u | ∃ v : unitInterval, boundaryPoint u ≠ boundaryPoint v ∧ chord u v ⊆ (L : Set ClosedDisk)}

end

end BGW.Laminations

/-! ## Stable attraction of offspring walks -/

/-- The offspring distribution `μ` is critical: its mean `∑_j j μ_j` equals `1`. -/
def BGW.StableTrees.IsCritical (μ : PMF ℕ) : Prop := ∑' j : ℕ, (j : ℝ≥0∞) * μ j = 1

namespace BGW.StableTrees
/-- The law of `K - 1`, where `K` has law `μ`. -/
noncomputable def stepLaw (μ : PMF ℕ) : Measure ℤ :=
  μ.toMeasure.map (fun k : ℕ => (k : ℤ) - 1)

set_option bootstrap.genMatcherCode false in
/-- The law at time `n` of the random walk started from `0` with step law `stepLaw μ`. -/
noncomputable def walkLaw (μ : PMF ℕ) : ℕ → Measure ℤ
  | 0 => Measure.dirac 0
  | m + 1 => (walkLaw μ m).conv (stepLaw μ)

-- The Bochner integral on `ℝ` with an explicit normed-space instance. Only a spelling; it changes no value.
local notation "intR" => @MeasureTheory.integral ℝ ℝ _ NormedField.toNormedSpace _

/-- `μ` is in the domain of attraction of the `α`-stable law, with norming sequence `a`: `μ` is
critical and non-degenerate (`μ 1 ≠ 1`), `1 < α ≤ 2`, `a` is nondecreasing and positive from
index `1` on, and the centred random walk with step law `μ(· + 1)` (`walkLaw μ n` is its law at
time `n`), rescaled by `a n`, converges weakly to a probability measure `ν` on `ℝ` with
`∫ exp(-λ y) dν(y) = exp(λ^α)` for all `λ > 0`, that is the spectrally positive `α`-stable law. -/
structure StableDomain (μ : PMF ℕ) (α : ℝ) (a : ℕ → ℝ) : Prop where
  critical : IsCritical μ
  nondegenerate : μ 1 ≠ 1
  alpha_mem : 1 < α ∧ α ≤ 2
  monotone : Monotone a
  pos : ∀ n : ℕ, 1 ≤ n → 0 < a n
  converges : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∀ lam : ℝ, 0 < lam → intR ν (fun y => Real.exp (-lam * y)) = Real.exp (lam ^ α)) ∧
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => intR ((walkLaw μ n).map (fun z : ℤ => (z : ℝ) / a n)) (fun x => f x))
        atTop (𝓝 (intR ν (fun x => f x)))

end BGW.StableTrees

/-! ## Simply generated noncrossing trees -/

namespace TriangulatingStableLaminations

open BGW.Laminations BGW.Combinatorics.NonCrossingTree
open scoped BGW.Laminations

/-- Every set of noncrossing trees is measurable. -/
instance instMeasurableSpaceNoncrossingTree_triangulatingStableLaminations (n : ℕ) : MeasurableSpace (NoncrossingTree n) := ⊤

/-- Convergence in law of `P n` to `Q` along the filter `l`: convergence of the integrals of every
bounded continuous function. -/
def ConvergesInLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (P : ℕ → Measure E) (l : Filter ℕ) (Q : Measure E) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂(P n)) l (𝓝 (∫ x, f x ∂Q))

/-- The filter "`n → ∞` along the integers satisfying `p`". -/
def along (p : ℕ → Prop) : Filter ℕ := atTop ⊓ 𝓟 {n | p n}

/-- The degree of the vertex `v` of a noncrossing tree: its number of incident edges. -/
def vertexDegree {n : ℕ} (θ : NoncrossingTree n) (v : Fin n) : ℕ :=
  (θ.edges.filter fun e => v ∈ e).card

/-- The weight `Ω^w(θ) = ∏ w(deg u)`, over the vertices `u` of `θ`. -/
noncomputable def treeWeight (w : ℕ → ℝ≥0) {n : ℕ} (θ : NoncrossingTree n) : ℝ≥0∞ :=
  ∏ v, (w (vertexDegree θ v) : ℝ≥0∞)

/-- The partition function `Z_n^w`. -/
noncomputable def partitionSum (w : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∑ θ : NoncrossingTree n, treeWeight w θ

theorem simplyGeneratedLaw._proof_1 : scalarTowerENN := by sorry
attribute [local instance high] simplyGeneratedLaw._proof_1 in
/-- The law `P_n^w` of the simply generated noncrossing tree with `n` vertices. It is used for the
integers `n ≥ 2` with `Z_n^w > 0`. -/
noncomputable def simplyGeneratedLaw (w : ℕ → ℝ≥0) (n : ℕ) : Measure (NoncrossingTree n) :=
  (partitionSum w n)⁻¹ • ∑ θ : NoncrossingTree n, treeWeight w θ • Measure.dirac θ

/-- `μ(k) = (k+1) w(k+1) b^k / ∑_ℓ (ℓ+1) w(ℓ+1) b^ℓ` for `k ≥ 0`. -/
def IsNodeOffspring (w : ℕ → ℝ≥0) (b : ℝ) (μ : PMF ℕ) : Prop :=
  ∀ k : ℕ, (μ k).toReal =
    ((k : ℝ) + 1) * w (k + 1) * b ^ k / ∑' l : ℕ, ((l : ℝ) + 1) * w (l + 1) * b ^ l

/-- The equation `∑_{k ≥ 0} (k+1)(k-1) w(k+1) b^k = 0`, the series being summable. -/
def CriticalEquation (w : ℕ → ℝ≥0) (b : ℝ) : Prop :=
  HasSum (fun k : ℕ => ((k : ℝ) + 1) * ((k : ℝ) - 1) * w (k + 1) * b ^ k) 0

/-- `μ` is critical, `μ(1) ≠ 1`, and `μ` is in the domain of attraction of a stable law of index
`α ∈ (1,2]`: for some scaling sequence `B`, nondecreasing and positive, the walk with steps
`μ(· + 1)` satisfies `W_n / B_n → X_α(1)` in law. -/
def IsAttracted (μ : PMF ℕ) (α : ℝ) : Prop := ∃ B : ℕ → ℝ, StableDomain μ α B

/-- The set `NC_n^A` of noncrossing trees with `n` vertices whose degrees all belong to `A`. -/
def degreeConstrained (A : Set ℕ) (n : ℕ) : Set (NoncrossingTree n) :=
  {θ | ∀ v, vertexDegree θ v ∈ A}

/-- The number `gcd(A - 1)`: the largest common divisor of the integers `k - 1`, `k ∈ A`. -/
noncomputable def gcdPred (A : Set ℕ) : ℕ := sSup {d | ∀ k ∈ A, d ∣ k - 1}

open Classical in
/-- The sum `∑_{k ≥ 0, k+1 ∈ A} f(k)`. -/
noncomputable def sumPred (A : Set ℕ) (f : ℕ → ℝ) : ℝ := ∑' k : ℕ, if k + 1 ∈ A then f k else 0

theorem enumConst._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The constant `K_A = gcd(A-1) √(∑ (k+1) b^k / (2π ∑ (k+1)(k²-1) b^k)) ∑ (k+1) b^(k+1)`, the sums
being over `k ≥ 0` with `k + 1 ∈ A`. -/
noncomputable def enumConst (A : Set ℕ) (b : ℝ) : ℝ :=
  gcdPred A *
    √(sumPred A (fun k => ((k : ℝ) + 1) * b ^ k) /
      (twoReal[enumConst._proof_1] * Real.pi * sumPred A fun k => ((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1) * b ^ k)) *
    sumPred A fun k => ((k : ℝ) + 1) * b ^ (k + 1)

section
attribute [local instance] CommCStarAlgebra.toNormedCommRing

/-- The set `A(L)` of the endpoints, on the unit circle, of the nondegenerate chords contained
in `L`. -/
def endpointSet (L : NonemptyCompacts ClosedDisk) : Set ClosedDisk :=
  boundaryPoint '' laminationEndpointTimes L

theorem uniformTriangulationLaw._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The law of `L^U_α`: the uniform `α`-stable triangulation for `α < 2`, and the Brownian
triangulation for `α = 2`. -/
noncomputable def uniformTriangulationLaw (α : ℝ) : Measure (NonemptyCompacts ClosedDisk) :=
  open Classical in
  if α < twoReal[uniformTriangulationLaw._proof_1] then
    (uniformStableTriangulationLaw α : Measure (NonemptyCompacts ClosedDisk))
  else (brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk))

/-! ## Main statements -/

/-- Theorem 1.1: the random compact set `L^U_α`, which is the uniform `α`-stable triangulation for
`α < 2` and the Brownian triangulation for `α = 2`, has Hausdorff dimension `1 + 1/α` almost surely,
and simply generated noncrossing trees converge in law to it. -/
theorem theorem1_1 {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    (∀ᵐ L : NonemptyCompacts ClosedDisk ∂(uniformTriangulationLaw α),
      dimH (L : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α)) ∧
    ∀ (w : ℕ → ℝ≥0) (b : ℝ), 0 < b → CriticalEquation w b →
      ∀ μ : PMF ℕ, IsNodeOffspring w b μ → IsAttracted μ α →
        ConvergesInLaw (fun n => (simplyGeneratedLaw w n).map noncrossingTreeCompacts)
          (along fun n => 2 ≤ n ∧ partitionSum w n ≠ 0) (uniformTriangulationLaw α) := by
  sorry

end

open Classical in
/-- Theorem 1.4. For a set `A` of positive integers, assume the sizes `n` admitting a noncrossing
tree with degrees in `A` are unbounded. Along these sizes, the number of such trees is asymptotic to
`K_A (∑_{k+1 ∈ A} (k+1) b^(k-1))^(n-1) n^(-3/2)`, where
`b` is the solution of `∑_{k+1 ∈ A} (k+1)(k-1) b^k = 0` and `K_A` is `enumConst A b`. The existence
of `b` excludes `A = {1}` and `A = {1,2}`. -/
theorem theorem1_4 {A : Set ℕ} (h0 : 0 ∉ A) {b : ℝ} (hb : 0 < b)
    (hroot : HasSum
      (fun k : ℕ => if k + 1 ∈ A then ((k : ℝ) + 1) * ((k : ℝ) - 1) * b ^ k else 0) 0)
    (hsizes : (along fun n => (degreeConstrained A n).Nonempty).NeBot) :
    Tendsto (fun n : ℕ => ((degreeConstrained A n).ncard : ℝ) /
        (enumConst A b * (sumPred A (fun k => ((k : ℝ) + 1) * b ^ ((k : ℤ) - 1))) ^ (n - 1) *
          (n : ℝ) ^ (-(3 / 2) : ℝ)))
      (along fun n => (degreeConstrained A n).Nonempty) (𝓝 1) := by
  sorry

/-- Theorem 3.4: almost surely, for every jumps labelling `ℓ`, the endpoint set of `L(X^ex_α, ℓ)` has
Hausdorff dimension `1/α` and `L(X^ex_α, ℓ)` has Hausdorff dimension `1 + 1/α`. The exceptional event
does not depend on `ℓ`. -/
theorem theorem3_4 {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)), ∀ ℓ : unitInterval → unitInterval,
      dimH (endpointSet (triangulatedCompacts Z ℓ)) = ENNReal.ofReal (1 / α) ∧
        dimH (triangulatedCompacts Z ℓ : Set ClosedDisk) = ENNReal.ofReal (1 + 1 / α) := by
  sorry

end TriangulatingStableLaminations
