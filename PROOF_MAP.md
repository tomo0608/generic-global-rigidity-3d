# Generic global rigidity in three dimensions — Lean proof map

The numbering is the same in the English and Japanese papers. All links are
relative to this file. Start with [Rigidity/Euclidean3.lean](Rigidity/Euclidean3.lean).
In namespace `Rigidity.E3`, search for `global_iff_torsos` and `global_iff_cover`.
Each takes a finite simple graph as input. Both handle at most four vertices
separately by [completeness](Rigidity/Euclidean3/Elimination/SmallGlobal.lean).

The left side quantifies over every algebraically generic placement in three
dimensions. See [AlgebraicGeneric](Rigidity/Generic.lean) and
[Global](Rigidity/Geometry.lean). The 2 in `Global G 2 p` is the norm exponent.
For the right side, compare [the torso conditions](Rigidity/Euclidean3/Elimination/Criteria.lean)
and [the cover test](Rigidity/Euclidean3/Covers/Cover.lean). In the latter,
`Shell.size` requires at least five vertices per block.

## From the paper to the code

The declaration column gives the assembled result. The last column links to
a key proof step, which may take hypotheses discharged in the entry file.
This is a guide to the main results, not a one-to-one translation of every lemma.

| Paper | Result | Lean declaration in Rigidity.E3 | Key proof step |
|---|---|---|---|
| Theorem 1 | Torso criterion | `global_iff_torsos` | [torso_reduction](Rigidity/Euclidean3/Elimination/Criteria.lean) |
| Theorem 2 | Vertex elimination | `elimination` | [peel_of_branches](Rigidity/Euclidean3/Elimination/Branches.lean) |
| Theorem 3 | Geometric dichotomy | `dichotomy` | [dichotomy_of_forward](Rigidity/Euclidean3/Geometry/Polar.lean) |
| Theorem 4 | Affine motions on five vertices | `affineFive` | [FiveProof.affineFive](Rigidity/Euclidean3/FivePoints/FiveProof.lean) |
| Theorem 11 | Special cover | `special` | [special_of_flats](Rigidity/Euclidean3/Covers/Special.lean) |
| Theorem 13 | Reduction to the exceptional graph | `collapse` | [collapse_of_flats](Rigidity/Euclidean3/Covers/Collapse.lean) |
| Theorem 14 | Exclusion of the reflection case | `mirrorExclusion` | [mirror_exclusion](Rigidity/Euclidean3/Mirror/Mirror.lean) |
| Lemma 16 | Derivative of the normalized motion | `Mirror.Aligned.stationary_derivative` | [Aligned.stationary_derivative](Rigidity/Euclidean3/Mirror/MirrorDerivative.lean) |
| Theorem 17 | Sum of freedoms | `freedomSum` | [freedomSum](Rigidity/Euclidean3/Elimination/Freedom.lean) |
| Theorem 18 | Five-connected graphs | `fiveConnected` | [five_of_flats](Rigidity/Euclidean3/Covers/CoverLift.lean) |
| Theorem 19 | Cover criterion | `global_iff_cover` | [cover_of_flats](Rigidity/Euclidean3/Covers/CoverLift.lean) |
| Section 10.1 | Optimized decision tree and its quadratic bound | `quadratic_queries`, `quadratic_algorithm` | [tree, correctness and cost](Rigidity/Euclidean3/Complexity/Quadratic.lean), [retest criterion](Rigidity/Euclidean3/Complexity/EliminationQueries.lean), [unconditional theorems](Rigidity/Euclidean3.lean) |
| Section 10 | Original tree with full retesting | `rank_queries`, `global_algorithm` | [global_algorithm](Rigidity/Euclidean3.lean) |
| Section 11 | Signed cancellation | `signed_obstruction` | [Signed.signed_obstruction](Rigidity/Euclidean3/Cancellation/SignedPolynomial.lean) |

## How cited results enter the proofs

A declaration such as `Source.jt44` defines a proposition. The theorem
`jt44 : Source.jt44` supplies its proof. Follow these steps in the entry file
to see how hypotheses of intermediate lemmas are discharged.

| Result used in the paper | Lean declaration | Proof file |
|---|---|---|
| Jackson–Tanigawa, Lemma 4.2 | `jt42` | [JT42](Rigidity/Euclidean3/LocalRigidity/JT42.lean) |
| Jackson–Tanigawa, Theorem 4.4 | `jt44` | [Bad.jt44](Rigidity/Euclidean3/LocalRigidity/BadMotions/Bad.lean) |
| Jackson–Tanigawa, Theorem 1.2 | `jt12` | [jt12_of_jt44](Rigidity/Euclidean3/Complexity/LinearAlgebra/Cyclic.lean) |
| Jackson–Tanigawa, Theorem 1.1 | `jt11` | [jt11_of_sequence](Rigidity/Euclidean3/LocalRigidity/Maximality.lean) |
| Clinch–Jackson–Tanigawa, Theorems 4.5 and 6.3 | `cjt45`, `cjt63` | [CofactorFinal](Rigidity/Euclidean3/LocalRigidity/Cofactor/CofactorFinal.lean) |
| Stress necessity in dimension three | `GHT.necessity` | [StressNecessity](Rigidity/Euclidean3/Stress/StressNecessity.lean) |
| Generic stress argument | `cgt210` | [cgt_of_necessity](Rigidity/Euclidean3/Stress/CGT.lean) |

## Reproduce the checks

In the distributed project or extracted `anc/`, install Git, Python 3.9+
and Lean 4.19.0 (via elan). Run `python3 verify.py`. Compare the printed
SHA-256 digest with the one in the paper. Use `--hash-only` to check the
file set and hashes without building, or `--offline` with dependencies
already available. The manifest covers the Lean sources, toolchain,
Lake configuration, lockfile and verification script. It excludes generated
output, this guide, the reference log and the separate Python examples.

The corresponding manual commands are as follows.

```sh
lake exe cache get
lake build Rigidity.Euclidean3
lake env lean CheckEuclidean3.lean
lake env lean AuditEuclidean3.lean > audit-local.log
```

[CheckEuclidean3.lean](CheckEuclidean3.lean) checks statements and applications.
[AuditEuclidean3.lean](AuditEuclidean3.lean) checks the axiom dependencies of
safe declarations in the imported Euclidean3 modules, including private helpers.
Compare the output with `euclidean3-audit.txt` in the repository or
`euclidean3-audit.log` in the ancillary files. Look for both final theorems
and the three allowed axioms `propext`, `Classical.choice`, and `Quot.sound`.
An axiom check alone cannot detect an extra hypothesis in a theorem statement.
Read the two full types in the entry file alongside the paper.

`Queries.Fast.solve` tests completeness directly for at most four vertices.
Otherwise it checks the input rank and each actual edge deletion once.
The loop queries all n vertex labels (unused labels are ignored) and
eliminates the least eligible vertex. `Queries.retest` reduces subsequent
redundancy tests to the six pairs of a four-element neighborhood and to
no pairs for larger neighborhoods. `quadratic_queries` proves correctness
with the rank oracle and bounds calls on every oracle path by
1 + n(n−1)/2 + n(n+6). `quadratic_algorithm` substitutes the verified
local rank algorithm.

The formalization uses Lean and mathlib. The bit cost of an individual rank
query relies on van Dobben de Bruyn and Tyomkyn, Theorem 3.2. Neither main
equivalence uses this bound. Section 12 is outside the formalization. Its four-dimensional Harary graph example has a separate [finite check](checks/check_c18.py).
Conjecture 20 remains open.
