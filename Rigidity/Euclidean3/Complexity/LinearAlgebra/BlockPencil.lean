import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockMaximum
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {G : Graph n} {V W : Finset (Fin n)}
  {F D : Pairs n} {r : PairRank n}

/-! A square linear pencil. The two summands index all candidate graph
edges and the three coordinates at every vertex. This padding uses
a fixed index set depending only on the order of the graph. -/

abbrev Ix (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin 3)
abbrev Pencil (n : ℕ) := Ix n → Ix n → Fin 3 → Fin n → ℤ

lemma size (n : ℕ) : Fintype.card (Ix n) = n*n + 3*n := by simp [Ix,mul_comm]

def sign (e : Fin n × Fin n) (i : Fin n) : ℤ :=
  (if i = e.1 then 1 else 0) - (if i = e.2 then 1 else 0)

def pencil (F : Pairs n) : Pencil n
  | .inl e, .inr (j,l), k, i => if e ∈ F ∧ k = l then sign e j * sign e i else 0
  | _, _, _, _ => 0

lemma sign_cases (e : Fin n × Fin n) (i : Fin n) :
    sign e i = -1 ∨ sign e i = 0 ∨ sign e i = 1 := by
  unfold sign
  split_ifs <;> decide

theorem coefficients (F : Pairs n) (a b : Ix n) (k : Fin 3) (i : Fin n) :
    pencil F a b k i = -1 ∨ pencil F a b k i = 0 ∨ pencil F a b k i = 1 := by
  rcases a with e|a <;> rcases b with b|⟨j,l⟩ <;> simp only [pencil] <;> try decide
  split_ifs
  · rcases sign_cases e j with h|h|h <;> rcases sign_cases e i with g|g|g <;> norm_num [h,g]
  decide

abbrev Space (n t : ℕ) := Ix n → Vec t

def evaluate (B : Pencil n) (A : Data n t) : Space n t →ₗ[ℝ] Space n t where
  toFun u a := ∑ b, ∑ k, ∑ i, (B a b k i : ℝ) • A i k (u b)
  map_add' x y := by
    funext a
    simp only [Pi.add_apply,map_add,smul_add,sum_add_distrib]
  map_smul' c x := by
    funext a
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      smul_comm _ _ _

def project (n t : ℕ) : Space n t →ₗ[ℝ] Vel n t where
  toFun u j k := u (.inr (j,k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def includeRows (F : Pairs n) (t : ℕ) : (F → Vec t) →ₗ[ℝ] Space n t where
  toFun y := Sum.elim (fun e => if h : e ∈ F then y ⟨e,h⟩ else 0) (fun _ => 0)
  map_add' x y := by
    funext a
    cases a <;> simp
    split_ifs <;> simp
  map_smul' c x := by
    funext a
    cases a <;> simp

lemma sign_sum (e : Fin n × Fin n) (f : Fin n → Vec t) :
    (∑ i, (sign e i : ℝ) • f i) = f e.1 - f e.2 := by
  simp [sign,sub_smul,ite_smul,sum_sub_distrib]

lemma block_entry (A : Data n t) (u : Space n t) (e : Fin n × Fin n)
    (he : e ∈ F) (j : Fin n) (l : Fin 3) :
    (∑ k, ∑ i, (pencil F (.inl e) (.inr (j,l)) k i : ℝ) • A i k (u (.inr (j,l)))) =
      (sign e j : ℝ) • ((A e.1 l - A e.2 l) (u (.inr (j,l)))) := by
  simp only [pencil,he,true_and,Int.cast_ite,Int.cast_zero,ite_smul,zero_smul,
    Int.cast_mul,MulAction.mul_smul,← smul_sum]
  simp [sign_sum,LinearMap.sub_apply,← smul_sum]


lemma eval_pencil (A : Data n t) (F : Pairs n) :
    evaluate (pencil F) A = (includeRows F t).comp ((rows A F).comp (project n t)) := by
  apply LinearMap.ext
  intro u
  funext x
  rcases x with e|b
  · by_cases he : e ∈ F
    · simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_sum_type,
        Fintype.sum_prod_type,LinearMap.comp_apply,includeRows,Sum.elim_inl,dif_pos he]
      have z : ∀ b, pencil F (.inl e) (.inl b) = 0 := fun _ => rfl
      simp only [z,Pi.zero_apply,Int.cast_zero,zero_smul,sum_const_zero,zero_add,block_entry A u e he]
      rw [sum_comm]
      simp only [sign_sum]
      change _ = ∑ k, (A e.1 k - A e.2 k) (u (.inr (e.1,k)) - u (.inr (e.2,k)))
      simp only [map_sub]
    simp [evaluate,includeRows,Fintype.sum_sum_type,Fintype.sum_prod_type,pencil,he]
  simp [evaluate,includeRows,Fintype.sum_sum_type,Fintype.sum_prod_type,pencil]

lemma include_injective (F : Pairs n) (t : ℕ) : Function.Injective (includeRows F t) := by
  intro u v h
  funext e
  simpa [includeRows,e.property] using congrFun h (.inl e.val)

lemma project_surjective (n t : ℕ) : Function.Surjective (project n t) :=
  fun u => ⟨Sum.elim (fun _ => 0) (fun x => u x.1 x.2),rfl⟩

theorem eval_dim (A : Data n t) (F : Pairs n) :
    finrank ℝ (LinearMap.range (evaluate (pencil F) A)) = dim A F := by
  rw [eval_pencil,LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (project_surjective _ _))]
  exact (Submodule.equivMapOfInjective (includeRows F t) (include_injective F t) (LinearMap.range (rows A F))).finrank_eq.symm

end Rigidity.E3.Block
