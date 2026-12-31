module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorAxioms

@[expose] public section

/-! Six trivial cofactor motions. Their restrictions to any three
generic labels are independent and they vanish on every pair. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V X : Finset (Fin n)} {p : Config n 2} {F : Pairs n}

def rigid (p : Config n 2) (c : Point 6) (i : Fin n) : Point 3 :=
  ![c 0 + c 3 * p i 1 + c 5 * p i 1 ^ 2,
    c 1 - c 3 * p i 0 + c 4 * p i 1 - 2 * c 5 * p i 0 * p i 1,
    c 2 - c 4 * p i 0 + c 5 * p i 0 ^ 2]

def params (X : Finset (Fin n)) (p : Config n 2) : Point 6 →ₗ[ℝ] (X → Point 3) where
  toFun c i := rigid p c i
  map_add' := by
    intro c d
    funext i k
    fin_cases k <;> simp [rigid] <;> ring
  map_smul' := by
    intro a c
    funext i k
    fin_cases k <;> simp [rigid] <;> ring

lemma rigid_rate (p : Config n 2) (c : Point 6) (i j : Fin n) :
    rate p (rigid p c) i j = 0 := by
  rw [rate,dotProduct,Fin.sum_univ_three]
  change (p i 0 - p j 0)^2 * (rigid p c i 0 - rigid p c j 0) +
      (p i 0 - p j 0) * (p i 1 - p j 1) * (rigid p c i 1 - rigid p c j 1) +
      (p i 1 - p j 1)^2 * (rigid p c i 2 - rigid p c j 2) = 0
  have last (a : Fin n) : rigid p c a 2 = c 2 - c 4 * p a 0 + c 5 * p a 0 ^ 2 := rfl
  simp only [last]
  simp [rigid]
  ring

lemma params_inj (hp : AlgebraicGeneric p) (big : 3 ≤ X.card) : Function.Injective (params X p) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro c h
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < X.card by omega)
  obtain ⟨d,hd,out⟩ := Finset.not_subset.mp (show ¬ X ⊆ {a,b} from fun sub => by
    have k := (card_le_card sub).trans card_le_two
    omega)
  have da : d ≠ a := by rintro rfl; simp at out
  have db : d ≠ b := by rintro rfl; simp at out
  have ne (i j : Fin n) (k : Fin 2) (e : i ≠ j) : p i k ≠ p j k :=
    fun z => e (congrArg Prod.fst (Four.flat_inj hp (a₁ := (i,k)) (a₂ := (j,k)) z))
  have first (i) (hi : i ∈ X) : c 0 + c 3 * p i 1 + c 5 * p i 1 ^ 2 = 0 :=
    congrFun (congrFun h ⟨i,hi⟩) 0
  have line (i) (hi : i ∈ X) (e : d ≠ i) : c 3 + c 5 * (p d 1 + p i 1) = 0 := by
    apply (mul_eq_zero.mp (show (p d 1 - p i 1) * _ = 0 from ?_)).resolve_left (sub_ne_zero.mpr (ne d i 1 e))
    linear_combination first d hd - first i hi
  have c5 : c 5 = 0 := by
    apply (mul_eq_zero.mp (show (p a 1 - p b 1) * _ = 0 from ?_)).resolve_left (sub_ne_zero.mpr (ne a b 1 ab))
    linear_combination line a ha da - line b hb db
  have c3 : c 3 = 0 := by simpa [c5] using line a ha da
  have c0 : c 0 = 0 := by simpa [c3,c5] using first a ha
  have last (i) (hi : i ∈ X) : c 2 - c 4 * p i 0 = 0 := by
    have k : c 2 - c 4 * p i 0 + c 5 * p i 0 ^ 2 = 0 := congrFun (congrFun h ⟨i,hi⟩) 2
    simpa [c5] using k
  have c4 : c 4 = 0 := by
    apply (mul_eq_zero.mp (show (p a 0 - p b 0) * _ = 0 from ?_)).resolve_left (sub_ne_zero.mpr (ne a b 0 ab))
    linear_combination last b hb - last a ha
  have c2 : c 2 = 0 := by simpa [c4] using last a ha
  have c1 : c 1 = 0 := by
    have e : c 1 - c 3 * p a 0 + c 4 * p a 1 - 2 * c 5 * p a 0 * p a 1 = 0 :=
      congrFun (congrFun h ⟨a,ha⟩) 1
    simpa [c3,c4,c5] using e
  funext i
  fin_cases i <;> first | exact c0 | exact c1 | exact c2 | exact c3 | exact c4 | exact c5

end Rigidity.E3.Cofactor
