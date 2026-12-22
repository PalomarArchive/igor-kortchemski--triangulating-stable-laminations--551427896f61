# Formalization report

Lean 4 formalization of *Triangulating stable laminations* by Igor Kortchemski and Cyril Marzouk.
Names are in the namespace `TriangulatingStableLaminations`. Notation is that of the paper.

## Scope and versions

- **Paper formalized:** the published version, Electron. J. Probab. 21 (2016), no. 11, 1–31,
  doi:10.1214/16-EJP4559, in the PDF of the
  [author's page](https://igor-kortchemski.perso.math.cnrs.fr/articles/tsl.pdf), SHA-256
  `7ccfcd64c9c51234fa300a35d8ecbf53b2a46dae094571c25b7e3e605971a021`.
- **Preprint:** arXiv:1509.02829v1, the only arXiv version on 7 December 2026. It has one counter for all
  numbered items, and does not contain Corollary 4.3. Its numbers are in the table below.
- **In scope:** every theorem, proposition, lemma and corollary, the explicit density of the longest
  chord of the Brownian triangulation, and the precise claims of Remarks 3.2, 3.3, 3.5, 5.2, 5.3,
  5.5, 5.8 and 5.9.
- **Not formalized:** Remark 4.4, a comparison of methods; in Remark 3.3, the converse stated as a
  belief, and the possible codings by the height process; in Remark 3.5, the informal limit of the
  excursions as $\alpha\downarrow1$; the facts that a remark only recalls from other papers, such as the
  coding of the stable laminations by the height process (Remark 3.3) and the name given to the case
  $\ell=0$ (Remark 3.2); Section 6, on iterated laminations, with its questions.

## Result correspondence

The statements are in `TriangulatingStableLaminations/Statements/`, in the file given here: `Main`, `Triangulations`,
`SimplyGenerated` or `Remarks`. "Compared" says whether [Challenge.lean](Challenge.lean) contains
the statement. All are proved.

| Published | arXiv v1 | Lean | File | Compared | Notes |
| --- | --- | --- | --- | --- | --- |
| Theorem 1.1 | Theorems 1, 2 | `theorem1_1` | `Main` | yes | with the dimension of the limit |
| Corollary 1.2 | Corollary 3 | `corollary1_2` | `Main` | no | |
| Formula (1.3) | (3) | `longestChord_brownianTriangulation` | `Main` | no | density of the longest chord for $\alpha=2$, cited in the paper |
| Corollary 1.3 | Example 4 | `corollary1_3`, `corollary1_3_longestChord` | `Main` | no | corrected (C1); the preprint is correct |
| Theorem 1.4 | Theorem 5 | `theorem1_4` | `Main` | yes | assumes unbounded admissible sizes |
| Proposition 2.1 | Proposition 6 | `proposition2_1`, `proposition2_1_shape`, `proposition2_1_left` | `Triangulations` | no | the last two characterize the shape and the labels |
| Proposition 3.1 | Proposition 7 | `proposition3_1` | `Triangulations` | no | condition (H0) corrected (C2) |
| Theorem 3.4 | Theorem 10 | `theorem3_4` | `Triangulations` | yes | one exceptional event for all labellings |
| Formula (3.6) | (10) | `remark3_5_dimensions`, `dimH_uniformTriangulation` | `Remarks`, `Main` | no | dimensions without the labels, for $\alpha<2$ and for $\alpha=2$ |
| Proposition 4.1 | Proposition 12 | `proposition4_1` | `Triangulations` | no | |
| Corollary 4.2 | Corollary 13 | `corollary4_2` | `Triangulations` | no | |
| Corollary 4.3 | none | `corollary4_3` | `Triangulations` | no | |
| Lemma 4.5 | Lemma 15 | `lemma4_5_i`, `lemma4_5_ii` | `Triangulations` | no | |
| Proposition 4.6 | Proposition 16 | `proposition4_6` | `Triangulations` | no | condition (H0) corrected (C2) |
| Theorem 4.7 | Theorem 17 | `theorem4_7` | `Triangulations` | no | |
| Theorem 5.1 | Theorem 18 | `theorem5_1`, `theorem5_1_exists` | `SimplyGenerated` | no | $b=\rho$ allowed (C3); for $n\ge2$ |
| Theorem 5.4 | Theorem 21 | `theorem5_4` | `SimplyGenerated` | no | periodic laws included |
| Proposition 5.6 | Proposition 23 | `proposition5_6` | `SimplyGenerated` | no | aperiodic, as in the paper |
| Lemma 5.7 | Lemma 24 | `lemma5_7_i`, `lemma5_7_ii`, `lemma5_7_iii` | `SimplyGenerated` | no | aperiodic, as in the paper |
| Remark 3.2 | Remark 8 | `remark3_2` | `Remarks` | no | |
| Remark 3.3 | Remark 9 | `remark3_3_square`, `remark3_3_triangulated` | `Remarks` | no | with and without the unit circle |
| Remark 3.5 | Remark 11 | `remark3_5_stable`, `remark3_5_triangulated`, `remark3_5_dimensions` | `Remarks` | no | |
| Remark 5.2 | Remark 19 | `remark5_2_critical`, `remark5_2_Psi`, `remark5_2_mean`, `remark5_2_exists` | `Remarks` | no | hypotheses added (C4) |
| Remark 5.3 | Remark 20 | `remark5_3` | `Remarks` | no | |
| Remark 5.5 | Remark 22 | `remark5_5`, `remark5_5_trees` | `Remarks` | no | |
| Remark 5.8 | Remark 25 | `remark5_8` | `Remarks` | no | |
| Remark 5.9 | Remark 26 | `remark5_9`, `remark5_9_height` | `Remarks` | no | |

Added statements, not compared:

| Lean | File | Content |
| --- | --- | --- |
| `isAttracted_of_finiteVariance`, `isAttracted_of_tail` | `Main` | for critical $\mu$ with $\mu(1)\ne1$, the paper's two conditions imply the domain of attraction used here |
| `theorem1_1_sizes` | `Main` | $Z_n^w>0$ for infinitely many $n$, so the limit in Theorem 1.1 is not vacuous |
| `theorem1_4_root` | `Main` | if $1\in A$ and $A\ne\{1\},\{1,2\}$, the equation for $b$ in Theorem 1.4 has exactly one positive solution, and $b<1$ |
| `dimH_uniformTriangulation` | `Main` | dimensions of the limits and of their endpoints, for $\alpha\in(1,2]$ |
| `longestChord_noncrossingTreeCompacts` | `Main` | the longest chord of the compact set is the longest edge of the tree |
| `ae_isCodingPath` | `Triangulations` | the stable excursion almost surely satisfies (H0) to (H4) |

## Corrections to the paper

Each error below was checked again, independently, against the published text.

The following ones change a formal statement.

**C1. Corollary 1.3.** The case $A=\{1,2\}$ must be excluded, as in Theorem 1.4 and in Example 4 of
the preprint. The trees are then
noncrossing paths, and the length of their longest chord converges to $1/2$ in probability.

**C2. Condition (H0).** The path $Z$ must have no negative jump at time $1$ either. Otherwise the
special vertex of a face can be undefined: take $Z(t)=t$ on $[0,1/2)$, $Z(t)=2-t$ on $[1/2,1)$ and
$Z(1)=0$. The stable excursion satisfies the corrected condition.

**C3. Theorem 5.1.** It is stated for $b\in(0,\rho)$, but the proof of Theorem 1.1 uses it for
$b=\rho$ when $\alpha<2$. It holds for every $b>0$ such that $\sum_k(k+1)w(k+1)b^k<\infty$.

**C4. Remark 5.2.** The equivalence between the existence of $b$ and $\lim_{x\uparrow\rho}\Psi(x)\ge1$ needs
$w(1)>0$ and $w(k)>0$ for some $k\ge3$. For weights supported by $\{1,2\}$, the limit is 1 and there is no
solution.

The following ones affect no formal statement:

- Definition of a maximal lamination: for the inclusion of subsets, the closed disk is the only
  maximal one. Maximality is a property of the family of chords.
- Proof of Proposition 2.1: the definitions of $L(u)$ and $R(u)$ are interchanged; the rest of the proof
  is right once they are exchanged.
- Proof of Corollary 4.3: the theorem of Broutin and Marckert concerns uniform plane trees with
  prescribed degrees, but the shape here has a law proportional to $1/(k_\varnothing+1)$, where
  $k_\varnothing$ is the degree of the root. The result holds (see below).
- Theorem 5.4: the proof assumes the offspring law aperiodic; the statement and its use in Theorem
  1.1 do not.
- Proof of Theorem 5.4: the total size of the small subtrees must be tight, which Proposition 5.6
  gives; $o(n)$ is not sufficient.
- Proof of Theorem 4.7: Assumption (iii) of Proposition 4.6 needs a coupling of the labels of all
  the large vertices.
- Proof of Theorem 1.4: the shape $T_n$ is not uniform, only the decorated tree is; $\Psi(1)$ is a
  quotient of divergent series when $A$ is infinite.
- Remark 3.3: its last sentence contradicts the belief that every maximal lamination is coded by a
  continuous function.
- Comment on Condition (iv) of Proposition 4.6: the special vertex is an endpoint of chords; the
  condition gives the convergence of first passage times.
- Text after Theorem 5.1: the limit law of the degree of the root needs $\mu$ critical. Text after
  Proposition 5.6: ordinary trees correspond to $\mu_\varnothing=\mu(\cdot\mid\{1,2,\dots\})$, not to
  $\mu_\varnothing=\mu$.
- Local errors in the proofs of Propositions 4.1 and 4.6, Lemma 4.5 and Theorem 3.4, all repairable,
  and misprints.

## Form of the statements

- **Limits** are taken along the sizes for which the law is defined (`along`): those with $n\ge2$ and
  $Z_n^w>0$, with a noncrossing tree with degrees in $A$, or with positive probability for the size of
  the Bienaymé–Galton–Watson tree, modified at the root or not. Propositions 4.1 and 4.6 and Corollary
  4.3 concern sequences of trees whose sizes tend to infinity.
- **Theorem 1.4** assumes that arbitrarily large sizes admit a noncrossing tree with degrees in
  $A$. The hypothesis `hsizes` says that the filter for the limit satisfies `NeBot`. Since every
  tree with at least two vertices has a leaf, the proof deduces $1\in A$ from this hypothesis.
- **Noncrossing trees** are drawn on the points $e^{-2i\pi j/n}$, $0\le j<n$. Random compact sets are
  laws on the nonempty compact subsets of the closed disk, with the Hausdorff topology.
- **Domain of attraction.** `IsAttracted μ α` says that $\mu$ is critical, that $\mu(1)\ne1$, and that the
  walk whose steps equal $k-1$ with probability $\mu(k)$, divided by some positive nondecreasing sequence $B_n$, converges in law to the stable variable $X_\alpha(1)$, where
  $\mathbb E[e^{-\lambda X_\alpha(1)}]=e^{\lambda^\alpha}$. For $\alpha=2$ this contains more laws than the
  paper's conditions. The paper says that $B_n$ may be taken nondecreasing.
- **Laminations** are coded by families of pairs of times. `IsTriangulation` is the maximality of a
  family of noncrossing chords with closed union.
- **Endpoints.** $A(L)$ is the set of endpoints of the nondegenerate chords contained in $L$.
- **Coding in Remark 3.3.** `IsCoded` covers the codings by a continuous function in the sense of
  Curien and Le Gall, and by a càdlàg path satisfying (H0) to (H4).
- **Remark 3.5.** The labelling of the jumps may be random and depend on the excursion, provided that the
  resulting compact set is measurable.

## Proofs and their relation to the paper

None of the results that the paper cites is assumed. The proofs use
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) for noncrossing trees and
their bijection with decorated plane trees, conditioned Bienaymé–Galton–Watson trees, local limit
theorems, stable excursions, and stable laminations with their dimensions. That library already
contains the main part of Propositions 2.1, 3.1, 4.1 and 5.6, of Lemmas 4.5 and 5.7, and of Theorems
4.7, 5.1 and 5.4 (periodic laws included), a version of Proposition 4.6 for paths whose jump times are
dense, and the convergence of uniform noncrossing trees to the Brownian triangulation. For these
results, the work done here is mostly the passage to the paper's statements. The main new proofs are
those of Theorem 1.1 for general weights, Formula (1.3), Theorem 1.4, the dimension of the fans in
Theorem 3.4, Corollary 4.3, the general Proposition 4.6, and Remarks 3.5, 5.5 and 5.9.

| Result | Proof here | Paper |
| --- | --- | --- |
| Theorem 1.1 | Theorems 5.1 and 5.4 and the invariance principles; for $\alpha<2$, along almost surely convergent sequences of shapes | same |
| Corollary 1.2 | the longest chord as a continuous function of the lamination | same |
| Formula (1.3) | from uniform triangulations of polygons, counted by binary trees around the central triangle | cited from Aldous and from Devroye, Flajolet, Hurtado, Noy and Steiger |
| Corollary 1.3 | Theorem 1.1; the paths $A=\{1,2\}$ excluded | same |
| Theorem 1.4 | total mass of the modified tree law and a local limit theorem on residue classes | same |
| Theorem 3.4 | dimensions of the faces, from the library; dimension of a fan by locally Lipschitz maps from a product with $[0,1]$ | Frostman's lemma and Minkowski dimension |
| Corollary 4.3 | conditioning on the degree of the root; uniformly permuted steps converge to the Brownian bridge; exponential bounds for the range of the path and for the number of ancestors | cited from Broutin and Marckert |
| Proposition 4.6 | approximation of the stable chords, then of the fans from the special vertices; no density of the jumps is assumed | same ideas |
| Theorem 5.4 | from the library, periodic laws included | Proposition 5.6, aperiodic |
| Remark 5.9 | tightness of the number of vertices outside the largest subtree, on residue classes, then the joint limit for ordinary trees | stated with a short argument |
| Remark 3.5 | convergence in law of the stable excursions as $\alpha\uparrow2$, from the library, and a deterministic lemma on limits of coded laminations | stated without proof |

A different Lean proof does not check the corresponding argument of the paper.

## Verification

- **Pins:** Lean 4.35.0; Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`;
  random-trees-lean v1.1.0, commit `099711584b85c3fbd80ed0601fe9f370fe074f5f`.
- **Checked revisions.** The local checks below were run on 17 December 2026 on the Lean sources,
  scripts and configuration of this repository's first commit, `53a0ac5`; only documentation was
  edited between these runs and that commit. The build, the axioms and `lake comparator` were run in a
  fresh clone, with random-trees-lean built from source. The CI and the Palomar preflight ran the same
  day on `53a0ac5`.
- **Theorem 1.4 revision.** On 22 December 2026 the strict build, Challenge build, axiom checks and
  sandboxed `lake comparator` passed with the explicit `NeBot` hypothesis. Of the 48 theorem types,
  only `theorem1_4` changed.
  A separate Lean check confirmed that `hsizes` is equivalent to unboundedness of the admissible
  sizes and that $A=\{2\}$ cannot satisfy it.
- **Build and axioms.** The commands of the README pass, with warnings as errors for the library and
  the Solution. Each of the 48 theorems depends on no axiom other than `propext`, `Classical.choice`
  and `Quot.sound`.
- **Comparison.** Comparator is the program of the Lean toolchain that checks a Solution against a
  Challenge. `lake comparator`, in its sandbox, accepts the Solution: the 88 declarations of
  [comparator.json](comparator.json), which are Theorems 1.1, 1.4 and 3.4 and the facts used in their
  definitions, have the statements of the Challenge, use only the permitted axioms, and are accepted by
  Lean's kernel. `scripts/local_compare.py` also passes, with a replay of the exported Solution by
  `leanchecker` and by NanoDa, an independent checker. These are local runs.
- **CI.** The [run on `53a0ac5`](https://github.com/igor-kortchemski/triangulating-stable-laminations/actions/runs/50145327988)
  passed: strict build of the library and the Solution, the Challenge, and the axioms of the 48
  theorems.
- **Palomar preflight.** The full mechanical preflight of
  [Palomar](https://github.com/PalomarRegistry), a registry of Lean formalizations,
  [passed on `53a0ac5`](https://github.com/igor-kortchemski/triangulating-stable-laminations/actions/runs/50145397119)
  (pipeline commit `371b10270cd842146ac1d535cfa756092da526ff`). It rebuilt the Solution in a
  sandbox; `lake comparator` accepted the 88 declarations with Lean's kernel, and the independent
  checkers con-ron and NanoDa accepted the exported Solution. Its only warning is that the Challenge is
  longer than the preferred size. The maintainer ran it with Palomar's public workflow: it is distinct
  from Palomar's own verification of a submitted commit.
- **Statements.** Independent agents of two model families audited the 48 statements against the paper.
  Most of those outside the remarks were also read back by agents that saw only the Lean text. The
  author approved all of them, corrections included, before the proofs began. A comparison of the
  declarations after the last proof confirmed that none had changed in the initial release.
  The author subsequently requested that Theorem 1.4 explicitly assume unbounded admissible sizes.
- **Proofs.** Independent agents audited, with no mathematical error found, the proofs of Theorems 1.1,
  1.4, 3.4 and 5.4, Proposition 4.6, Corollaries 1.3 and 4.3, Remark 5.9 and the dimensions of the
  limits. These audits covered the code of this repository, not that of random-trees-lean, and came
  before a final cleanup that merged and renamed lemmas. The other proofs were checked by the kernel
  only.

Building and kernel checking show that the Lean statements follow from the listed axioms. They do
not show that the statements say what the paper says, which only reading them can do.
