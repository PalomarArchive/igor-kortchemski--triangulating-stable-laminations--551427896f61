# Triangulating stable laminations

[![CI](https://github.com/igor-kortchemski/triangulating-stable-laminations/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/triangulating-stable-laminations/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The CI badge shows the build of the current `main` (strict build, the Challenge, and the axioms of
the 48 theorems). See the [Palomar preflight runs](https://github.com/igor-kortchemski/triangulating-stable-laminations/actions/workflows/palomar.yml)
for mechanical verification by commit and the [report](FORMALIZATION_REPORT.md#verification)
for details of the original checks.

Lean 4 and Mathlib formalization of *Triangulating stable laminations* by Igor Kortchemski and Cyril
Marzouk, *Electronic Journal of Probability* 21 (2016), no. 11, 1–31,
[doi:10.1214/16-EJP4559](https://doi.org/10.1214/16-EJP4559)
([arXiv:1509.02829](https://arxiv.org/abs/1509.02829)). **Every theorem, proposition, lemma and
corollary of the paper is stated in Lean and proved, together with the precise claims of most
remarks, with four corrections to the printed statements ([below](#main-results)). The proofs use only the axioms `propext`, `Classical.choice`
and `Quot.sound`, with no `sorry` outside the Challenge.** Links: [statements](Challenge.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

A noncrossing tree is a tree drawn in the unit disk, with vertices the $n$-th roots of unity and
edges that are chords which do not cross. The paper draws such a tree at random with probability
proportional to $\prod_u w(\deg u)$, for weights $w$, and studies its limit as a compact subset of
the disk. The shape of the tree is close to a critical Bienaymé–Galton–Watson tree, whose offspring
law is given by $w$. When this law is in the domain of attraction of a stable law of index
$\alpha\in(1,2]$, the random tree converges. If $\alpha=2$, the limit is the Brownian triangulation,
the set of chords coded by the Brownian excursion. If $\alpha<2$, the limit is a triangulation of
the lamination coded by the stable excursion $Z$. Its base chords follow the first-return rule.
For $s<t$, join the circle points at times $s$ and $t$ when
$t=\inf\{r>s:Z(r)\le Z(s-)\}$, where $Z(s-)$ is the left limit at $s$. Take the closure
of these chords together with the unit circle. Each positive jump at time $u$ receives an
independent uniform label $U_u\in[0,1]$, sampled independently of the excursion. In the
corresponding face, use the vertex at the first time $r\ge u$ with
$Z(r)\le Z(u)-U_u\bigl(Z(u)-Z(u-)\bigr)$ and join it to every other vertex of that face.

Numbers are those of the version published in the *Electronic Journal of Probability*. Names are in the namespace
`TriangulatingStableLaminations`, in the folder [Statements](TriangulatingStableLaminations/Statements).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | [`theorem1_1`](TriangulatingStableLaminations/Statements/Main.lean) | convergence in law of simply generated noncrossing trees; the limit has Hausdorff dimension $1+1/\alpha$ almost surely |
| Corollary 1.2 | [`corollary1_2`](TriangulatingStableLaminations/Statements/Main.lean), [`longestChord_brownianTriangulation`](TriangulatingStableLaminations/Statements/Main.lean) | convergence in law of the length of the longest chord; explicit density of the limit for $\alpha=2$ |
| Corollary 1.3 | [`corollary1_3`](TriangulatingStableLaminations/Statements/Main.lean), [`corollary1_3_longestChord`](TriangulatingStableLaminations/Statements/Main.lean) | uniform noncrossing trees with degrees in $A\ne\{1,2\}$ converge to the Brownian triangulation |
| Theorem 1.4 | [`theorem1_4`](TriangulatingStableLaminations/Statements/Main.lean) | asymptotic number of noncrossing trees with degrees in $A$ as $n$ tends to infinity through admissible sizes |
| Theorem 3.4 | [`theorem3_4`](TriangulatingStableLaminations/Statements/Triangulations.lean) | Hausdorff dimensions of triangulated stable laminations and of their endpoints |
| Propositions 4.1, 4.6 | [`proposition4_1`](TriangulatingStableLaminations/Statements/Triangulations.lean), [`proposition4_6`](TriangulatingStableLaminations/Statements/Triangulations.lean) | deterministic invariance principles, for continuous and càdlàg coding paths |
| Corollaries 4.2, 4.3 | [`corollary4_2`](TriangulatingStableLaminations/Statements/Triangulations.lean), [`corollary4_3`](TriangulatingStableLaminations/Statements/Triangulations.lean) | Brownian limit for conditioned Bienaymé–Galton–Watson shapes of finite variance, and for prescribed degrees |
| Theorem 4.7 | [`theorem4_7`](TriangulatingStableLaminations/Statements/Triangulations.lean) | conditioned Bienaymé–Galton–Watson trees, embedded uniformly |
| Theorems 5.1, 5.4 | [`theorem5_1`](TriangulatingStableLaminations/Statements/SimplyGenerated.lean), [`theorem5_4`](TriangulatingStableLaminations/Statements/SimplyGenerated.lean) | the shape as a modified Bienaymé–Galton–Watson tree; limit of its Łukasiewicz path |

**Admissible sizes in Theorem 1.4.** A size $n$ is admissible if there is a noncrossing tree on
$n$ vertices with all degrees in $A$. Theorem 1.4 assumes that admissible sizes are unbounded.
In Lean, `hsizes` requires the filter of admissible sizes tending to infinity to satisfy `NeBot`.
The existence of a positive solution to $\sum_{k+1\in A}(k+1)(k-1)b^k=0$ alone does not ensure this.
For example, if $A=\{2\}$, every $b>0$ solves the equation. Whenever $1\notin A$, no size $n\ge 2$
is admissible because every tree with at least two vertices has a leaf.

The other results are Propositions 2.1, 3.1 and 5.6, Lemmas 4.5 and 5.7, and the claims of Remarks
3.2, 3.3, 3.5, 5.2, 5.3, 5.5, 5.8 and 5.9. The
[report](FORMALIZATION_REPORT.md#result-correspondence) lists all 48 theorems.

**Corrections.** As printed, Corollary 1.3 is false for $A=\{1,2\}$: the trees are then noncrossing
paths, and the length of their longest chord converges to $1/2$ in probability. Condition (H0) on the
coding paths, in Propositions 3.1 and 4.6, the range of $b$ in Theorem 5.1 and the hypotheses of Remark
5.2 are also corrected, and several proofs need repairs. See [Corrections to
the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper).

**Compared statements.** [Challenge.lean](Challenge.lean) states Theorems 1.1, 1.4 and 3.4 with
Mathlib alone, including the definitions of the stable excursion and of the limits, so that they can
be read without the rest of the project. Lean's Comparator checks that the theorems proved here
match these statements. The other statements use definitions of random-trees-lean: they are
proved here but not compared.

Not formalized: Remark 4.4 (a comparison of methods), the informal limit of the paths as
$\alpha\downarrow1$ in Remark 3.5, the converse that Remark 3.3 gives as a belief, the facts that the
remarks only recall from other papers, and Section 6 (iterated laminations and open questions).

## Where to start

- [Challenge.lean](Challenge.lean): three main results with every definition they need, importing
  only Mathlib. Its `sorry`s are deliberate: this file only states. The project proves the same
  declarations, and [Solution.lean](Solution.lean) exports them for the comparison.
- [Defs.lean](TriangulatingStableLaminations/Defs.lean) and
  [StatementDefs.lean](TriangulatingStableLaminations/StatementDefs.lean): the definitions used in
  the statements.
- [Statements/](TriangulatingStableLaminations/Statements): the 48 statements, in four files.
- [Proofs/](TriangulatingStableLaminations/Proofs): the proofs. Each file begins with a short
  description.
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.1.0, the Lake
  dependency `bgw`): plane trees, Bienaymé–Galton–Watson laws, stable excursions and laminations. The
  report says [what comes from it](FORMALIZATION_REPORT.md#proofs-and-their-relation-to-the-paper).

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`) and random-trees-lean `v1.1.0` (commit
`099711584b85c3fbd80ed0601fe9f370fe074f5f`), locked in [lake-manifest.json](lake-manifest.json).
Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/triangulating-stable-laminations.git
cd triangulating-stable-laminations
lake exe cache get
lake build --wfail TriangulatingStableLaminations Solution
lake build Challenge
```

Do not run `lake update`. In VS Code, open the cloned folder itself. To compare the Challenge with
the Solution, run `python3 -I scripts/local_compare.py ../compare-out` from the clone; the output
folder must lie outside the clone and be new or empty. The script checks that the declarations of
[comparator.json](comparator.json) match and use only the permitted axioms, and replays the Solution
in two kernel checkers shipped with Lean, `leanchecker` and NanoDa. It runs without the sandbox of
`lake comparator` and is not an official Palomar report. The [CI
workflow](.github/workflows/lean_action_ci.yml) runs the builds above and checks the axioms of the
48 theorems; it does not run the comparison.

## How it was made

The formalization was produced with AI coding agents under the direction of Igor Kortchemski, a
coauthor of the paper. The statements were drafted, audited against the paper by independent agents
of two model families, and approved by him before the proofs began. At his request, Theorem 1.4
now explicitly assumes unbounded admissible sizes. The kernel checked every proof, and independent
agents audited the main ones. No human line-by-line review of the proofs is claimed.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not cover
the paper, which is not redistributed here. Author and maintainer of the formalization: Igor
Kortchemski. To cite the mathematics, cite the paper; to cite this formalization, see
[CITATION.cff](CITATION.cff) and give the commit used. Report problems or propose changes through
the [issue tracker](https://github.com/igor-kortchemski/triangulating-stable-laminations/issues) or a
pull request, keeping the pinned versions and the statements unchanged.
