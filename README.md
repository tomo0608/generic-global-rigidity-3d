# Generic global rigidity in three dimensions

Tomohiro Sugiyama

This project contains the Lean 4 proofs and finite example checks accompanying
the paper. The [proof map](PROOF_MAP.md) links theorem numbers to declarations.
The [entry file](Rigidity/Euclidean3.lean) proves the torso criterion
(Theorem 1) and the cover criterion (Theorem 19).

The [optimized decision tree](Rigidity/Euclidean3/Complexity/Quadratic.lean)
uses at most 1 + n(n−1)/2 + n(n+6) rigidity rank queries. The entry file
proves its correctness with both the rank oracle (`quadratic_queries`)
and the verified rank routine (`quadratic_algorithm`).

## Verify

Install Git, Python 3.9 or later and elan. From this directory run

```sh
python3 verify.py
```

Compare the SHA-256 of [PROOF-SHA256SUMS](PROOF-SHA256SUMS) with the value
printed in the paper. The [reference audit](euclidean3-audit.log) records the
expected declarations and axiom dependencies. The [statement checks](CheckEuclidean3.lean)
restate both characterizations for graphs on at least five vertices.
The [audit](AuditEuclidean3.lean) also checks private helpers in the Euclidean3 modules.
Use `LEAN_NUM_THREADS=2 python3 verify.py` to limit parallelism on a memory-constrained machine.

The separate example checks are listed in [Rigidity.lean](Rigidity.lean).
Run `python3 checks/check_c18.py` to verify the four-dimensional deletion ranks of the Harary graph on 18 vertices.
The formal proofs do not include the bit cost of an individual rank query
or the higher-dimensional arguments in Section 12. Conjecture 20 is open.

## AI assistance

The author posed the research questions and directed the investigation. The author questioned proposed arguments, identified gaps in the exposition, and requested further work on counterexamples and higher-dimensional extensions. The author assessed which results to include and repeatedly called for revisions to the proofs, notation, figures, and organization of the paper.

OpenAI's GPT-6.3 Astra, used through Codex, developed the proofs, constructed examples and counterexamples, helped formulate Conjecture 20, and wrote the Lean formalizations and Python verification scripts. It assisted with the literature search and drafted and revised both language versions in response to the author's comments. Separate Codex agents and Anthropic's Claude reviewed the mathematics and exposition.

The author checked that the definitions in the main theorems agree with their Lean counterparts and examined the overall structure of the proofs. The author has not independently verified every proof step.
