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

The author posed the research questions and directed the investigation.
OpenAI GPT-6.3 Astra through Codex developed proofs and wrote the Lean
formalization and example checks. The author takes responsibility for the code.
