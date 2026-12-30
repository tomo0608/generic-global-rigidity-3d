import Rigidity.StarTransfer
open Matrix Finset
noncomputable section
namespace Rigidity.Star
variable {R : Type} [Field R]

def velocityRow (g : Direction R) (a : Fin 4 → Fin 3 → R) : Row R :=
  ∑ i : Fin 4, ∑ k : Fin 3, a i k • block g i.succ k

lemma form_sum {ι : Type} (s : Finset ι) (g : Direction R) (a : ι → Row R) (b : Row R) :
    form g (∑ i ∈ s, a i) b = ∑ i ∈ s, form g (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have zero := scale g b b 0
    simpa using zero
  | insert _ _ h ih => rw [sum_insert h,sum_insert h,add,ih]

lemma form_sumR {ι : Type} (s : Finset ι) (g : Direction R) (b : Row R) (a : ι → Row R) :
    form g b (∑ i ∈ s, a i) = ∑ i ∈ s, form g b (a i) := by
  rw [swap,form_sum,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  exact (swap g (a i) b).symm

lemma velocity_expansion (g : Direction R) (a b : Fin 4 → Fin 3 → R) :
    form g (velocityRow g a) (velocityRow g b) =
      ∑ i : Fin 4, ∑ k : Fin 3, ∑ j : Fin 4, ∑ l : Fin 3,
        a i k * (b j l * minor g i.succ j.succ k l) := by
  simp only [velocityRow,form_sum,scale]
  simp only [form_sumR,scaleR,minor,Finset.mul_sum]

def weighted (v : Index → R) (i j : Fin 4) (k l : Fin 3) :=
  ∑ t : Fin 6, ((if left t = i.succ ∧ right t = j.succ then v (t,k,l) else 0) -
    (if left t = j.succ ∧ right t = i.succ then v (t,l,k) else 0))

lemma weighted_vector (g : Direction R) (i j : Fin 4) (k l : Fin 3) :
    weighted (vector g) i j k l = minor g i.succ j.succ k l := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [weighted,Fin.sum_univ_succ,vector,left,right,repeated] <;>
    exact (reverse g _ _ k l).symm

def velocityForm (a b : Fin 4 → Fin 3 → R) : (Index → R) →ₗ[R] R where
  toFun v := ∑ i : Fin 4, ∑ k : Fin 3, ∑ j : Fin 4, ∑ l : Fin 3,
    a i k * (b j l * weighted v i j k l)
  map_add' := by
    intro v w
    have e (i j k l) : weighted (v+w) i j k l = weighted v i j k l + weighted w i j k l := by
      unfold weighted
      rw [← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro t _
      simp only [Pi.add_apply]
      split_ifs <;> ring
    simp only [e,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    have e (i j k l) : weighted (r • v) i j k l = r * weighted v i j k l := by
      unfold weighted
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      simp only [Pi.smul_apply,smul_eq_mul]
      split_ifs <;> ring
    simp only [e, RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    repeat' apply Finset.sum_congr rfl <;> intro _ _
    ring

theorem velocity_transfer {g : Kept → Direction R} (h : (sample g).det ≠ 0)
    (a b : Fin 4 → Fin 3 → R) {z : Direction R}
    (hz : form z (velocityRow z a) (velocityRow z b) ≠ 0) :
    ∃ j, form (g j) (velocityRow (g j) a) (velocityRow (g j) b) ≠ 0 := by
  have eq (u : Direction R) : form u (velocityRow u a) (velocityRow u b) =
      velocityForm a b (vector u) := by
    rw [velocity_expansion]
    simp only [velocityForm,LinearMap.coe_mk,AddHom.coe_mk,weighted_vector]
  simp only [eq] at hz ⊢
  exact transfer h (velocityForm a b) hz
end Rigidity.Star
