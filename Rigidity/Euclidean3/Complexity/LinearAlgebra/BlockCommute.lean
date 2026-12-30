import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockScalar
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {G : Graph n} {V W : Finset (Fin n)}
  {F D : Pairs n} {r : PairRank n}

/-- The three coordinate classes commute pairwise across classes.
Within any one class the endomorphisms are arbitrary. -/
def Compatible (A : Data n t) : Prop :=
  ∀ i j k l, k ≠ l → Commute (A i k) (A j l)

variable {A : Data n t}

lemma Compatible.diff (h : Compatible A) (i j : Fin n) {k l : Fin 3} (ne : k ≠ l) :
    Commute (A i k - A j k) (A i l - A j l) := by
  change (A i k - A j k) * (A i l - A j l) = (A i l - A j l) * (A i k - A j k)
  simp only [sub_mul,mul_sub,(h i i k l ne).eq,(h j i k l ne).eq,
    (h i j k l ne).eq,(h j j k l ne).eq]
  abel

lemma Compatible.line_scalar (h : Compatible A) (p : Config n 3) (s : ℝ) :
    Compatible (line (scalar t p) A s) := by
  intro i j k l ne
  have e : A i k * A j l = A j l * A i k := (h i j k l ne).eq
  change ((1-s) • (p i k • (1 : Module.End ℝ (Vec t))) + s • A i k) *
         ((1-s) • (p j l • (1 : Module.End ℝ (Vec t))) + s • A j l) =
         ((1-s) • (p j l • (1 : Module.End ℝ (Vec t))) + s • A j l) *
         ((1-s) • (p i k • (1 : Module.End ℝ (Vec t))) + s • A i k)
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,e,smul_smul]
  module

end Rigidity.E3.Block
