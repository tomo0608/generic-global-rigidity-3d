import Rigidity.Euclidean3

/-! Generic global rigidity in three dimensions, Tomohiro Sugiyama

See PROOF_MAP.md for theorem numbers, declarations and proof files.
Run python3 verify.py to check the manifest, build and compare the audit.
In the extracted anc directory, use the toolchain pinned in lean-toolchain.

    lake exe cache get
    lake build
    lake env lean CheckEuclidean3.lean
    lake env lean AuditEuclidean3.lean | diff -u euclidean3-audit.log -

Theorems 1 and 19 correspond to Rigidity.E3.global_iff_torsos and
Rigidity.E3.global_iff_cover. The bit bound for a single rank query
uses the cited result of van Dobben de Bruyn and Tyomkyn. The proofs in
Section 12 are on paper. Conjecture 20 is open.

Run the finite checks with Python 3.9 or later from the same directory.

    python3 checks/check_c18.py
    python3 checks/check_core.py
    python3 checks/check_torso.py
    python3 checks/check_hinges.py
    python3 checks/check_elimination.py
    python3 checks/check_obstruction.py
-/
