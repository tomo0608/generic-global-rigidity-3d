module

public import Rigidity.Characterizations

public section
open Finset
open Rigidity Rigidity.E3
namespace GlobalRigidity3D

/-- Theorem 1. Every surviving set of size at least five must give a redundantly rigid torso. -/
theorem torso {n : ℕ} (G : Graph n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      if n ≤ 4 then Clique G univ else
        Conn G univ 4 ∧ ¬ K55 G univ ∧
        ∀ B : Finset (Fin n), 5 ≤ B.card → RR (E3.torso G univ B) B :=
  global_iff_torsos G

/-- Theorem 18. On 5-connected graphs redundant rigidity suffices except for K₅,₅. -/
theorem five_connected {n : ℕ} (G : Graph n) (h : Conn G univ 5) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      RR G univ ∧ ¬ K55 G univ :=
  (ggr_univ G).symm.trans (fiveConnected G univ h)

/-- Theorem 19. The exception is explicit here, so the test covers all graphs. -/
theorem cover {n : ℕ} (G : Graph n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      if n ≤ 4 then Clique G univ else ¬ K55 G univ ∧ CoverTest G univ :=
  global_iff_cover G

/-- Section 10. Correctness for the rank oracle and the query bound for every reply function. -/
theorem quadratic_queries {n : ℕ} (G : Graph n) :
    ((Queries.Fast.solve G).run Queries.oracle = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    ∀ r, (Queries.Fast.solve G).calls r ≤ 1 + n*(n-1)/2 + n*(n+6) :=
  Rigidity.E3.quadratic_queries G

end GlobalRigidity3D
