# Generic global rigidity in three dimensions

This branch contains Tomohiro Sugiyama's Lean proofs for four results in
[Hexagon 2612.12163v1](https://hexagonmath.org/2612.12163v1), 30 December 2026.
It ports the relevant part of the [paper snapshot](https://github.com/tomo0608/generic-global-rigidity-3d/tree/84601d0662a757d2f26639485e97550657971f54)
from Lean 4.19.0 to 4.37.1. All proofs used in the comparison are in this
tree or its pinned Lean and Mathlib dependencies. The licence for this branch
is [Apache-2.0](LICENSE).

## What to check

A graph models a set of landmarks with measured distances on some pairs.
Local rigidity can rule out small motions while allowing a different realization
far away. The question here is whether the measurements determine *every*
generic placement up to an ambient isometry. The torso and cover criteria
answer it in terms of smaller graphs and counts. The query theorem bounds
how many generic ranks suffice to decide the property.

Read [Challenge.lean](Challenge.lean) independently of the proof. The four
statements at the end use the namespace `GlobalRigidity3D`. Each graph is
finite, simple and undirected with vertex labels in `Fin n`. Genericity means
joint algebraic independence of the 3n real coordinates over ℚ. In
`Global G 2 p`, 2 is the exponent giving squared distances. Every real
placement with those edge lengths must be obtained by one distance-preserving
bijection of all of ℝ³. The competing placement can be nongeneric.

The rank on an active set B is the maximum over real placements of the rank
of the rigidity matrix for edges inside B. Its rows give half the differential
of squared length. In the sizes tested below, redundant rigidity means rank
3|B| − 6 both initially and after deleting any one edge. Connectivity of order k
requires more than k vertices and connectivity after fewer than k deletions.
The exception K₅,₅ means the entire graph is complete bipartite with two
parts of size five.

| Paper | Compared theorem | Proof in `Rigidity.E3` |
|---|---|---|
| Theorem 1 | `torso` | `global_iff_torsos` |
| Theorem 18 | `five_connected` | `fiveConnected` on all labels via `ggr_univ` |
| Theorem 19 | `cover` | `global_iff_cover` |
| §10.1 | `quadratic_queries` | `quadratic_queries` |

* **Torso criterion.** For n ≥ 5, generic global rigidity is equivalent to
  4-connectivity, exclusion of K₅,₅ and redundant rigidity of every torso
  on a set B of at least five vertices. Join distinct vertices of B when a
  path between them has all internal vertices outside B. Only B is active
  in the rank test. Taking B to be all vertices includes the original graph.
* **Five-connected case.** Under 5-connectivity the exact test reduces to
  redundant rigidity and exclusion of K₅,₅.
* **Cover criterion.** For n ≥ 5 the graph must differ from K₅,₅ and pass
  the following test. Choose any set F of edges to count separately and
  any list of vertex blocks covering all remaining edges. Each block has
  at least five vertices. Two blocks meet in at most three vertices and
  each meets the union of its predecessors in at most four. The empty list
  is allowed. For each unordered pair ij, let tᵢⱼ count blocks containing it.
  Require

  `|F| + ∑_X (3|X| − 6) − ∑_{i<j} max(tᵢⱼ − 1, 0) ≥ 3n − 6`.

  The penalty includes nonedges. Equality forces F empty and the list to
  consist of the whole vertex set once. This puts the exception from the
  hypothesis of Theorem 19 into the test and uses the block size convention
  explained after that theorem. Both the torso and cover tests reduce to
  completeness for n ≤ 4, including zero vertices.
* **Rank queries.** The concrete tree `Queries.Fast.solve` returns true
  exactly for generically globally rigid graphs when answered by the true
  rank oracle. For every reply function, even an incorrect one, it uses at
  most 1 + n(n−1)/2 + n(n+6) individual queries. A batch costs its cardinality.
  The decision tree is a mathematical construction. The paper snapshot also
  proves `quadratic_algorithm` with a verified rank routine. This comparison
  covers the oracle theorem. The bit cost of a rank query, the extension of
  Theorem 17 to higher dimensions and §12 lie outside it. Conjecture 20 is open.

## Proof and provenance

[Solution.lean](Solution.lean) applies the assembled results in
[Rigidity/Characterizations.lean](Rigidity/Characterizations.lean). For the
proof of local rigidity results used along the way, follow `jt44` to
[Bad.jt44](Rigidity/Euclidean3/LocalRigidity/BadMotions/Bad.lean), then
`jt12` and `jt11`. The papers cited as [2], [5], [10] and [16] in the
[preprint](https://hexagonmath.org/pdf/2612.12163v1) supply mathematical
background for cofactor, stress and local rigidity arguments. The required
statements are proved internally. The cover question comes from [6],
Conjecture 4.9. See [formalization.yaml](formalization.yaml) for sources,
attribution, automation, review and precise scope.

The port updates module visibility, imports, library names and proofs for
the changed Lean and Mathlib APIs. It retains the local modules reached
from the four proofs, with a smaller entry point and selected auxiliary
lemmas. The paper's original input manifest covers the earlier snapshot.
Its hashes and audit apply to that version. The original scripts, finite
examples and other results remain available at the linked commit.

Sugiyama directed the research, evaluated arguments and compared the central
definitions with Lean. The paper reports extensive Codex assistance with
proofs, code and exposition, and separate Codex and Claude reviews. The
author examined the proof structure without independently reviewing every
step. Codex prepared this port and its registration files. The mathematical
alignment of the independent statement still merits human inspection.

## Reproduce

Use a fresh checkout, Git, elan and a non-root Linux account with bubblewrap
and unprivileged user namespaces available. The toolchain is pinned by
[lean-toolchain](lean-toolchain) and dependency commits by
[lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake comparator --config comparator.json
lake build Challenge Solution
```

The four deliberate `sorry` placeholders occur only in the statement module.
The proof module imports the development independently. Comparator checks the
four named types and their proofs with the permitted axioms `propext`,
`Quot.sound` and `Classical.choice`. The submitted configuration leaves
external checker selection to Palomar. For a local run with the bundled
independent checkers, use `bash scripts/verify-comparator.sh` in a fresh
checkout. Palomar performs its own checks and editorial review.

The local checker script and licence text come from the
[Palomar starter repository](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6).
