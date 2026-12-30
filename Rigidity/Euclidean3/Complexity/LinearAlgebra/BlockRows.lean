import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockLine
import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockBound
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {G : Graph n} {V W : Finset (Fin n)}
  {F D : Pairs n} {r : PairRank n}

abbrev Vec (t : ℕ) := Fin t → ℝ
abbrev Data (n t : ℕ) := Fin n → Fin 3 → Module.End ℝ (Vec t)
abbrev Vel (n t : ℕ) := Fin n → Fin 3 → Vec t

def rate (A : Data n t) (u : Vel n t) (i j : Fin n) : Vec t :=
  ∑ k, (A i k - A j k) (u i k - u j k)

def rows (A : Data n t) (F : Pairs n) : Vel n t →ₗ[ℝ] (F → Vec t) where
  toFun u e := rate A u e.val.1 e.val.2
  map_add' u v := by
    funext e
    simp only [rate,Pi.add_apply,add_sub_add_comm,map_add,sum_add_distrib]
  map_smul' c u := by
    funext e
    simp only [rate,Pi.smul_apply,← smul_sub,map_smul,RingHom.id_apply,smul_sum]

def dim (A : Data n t) (F : Pairs n) := finrank ℝ (LinearMap.range (rows A F))
def null (A : Data n t) (F : Pairs n) := LinearMap.ker (rows A F)
variable {A B : Data n t} {u : Vel n t}

lemma mem_null : u ∈ null A F ↔ ∀ e ∈ F, rate A u e.1 e.2 = 0 := by
  rw [null,LinearMap.mem_ker]
  exact ⟨fun h e he => congrFun h ⟨e,he⟩,fun h => funext fun e => h _ e.property⟩

lemma dim_null (A : Data n t) (F : Pairs n) :
    dim A F + finrank ℝ (null A F) = finrank ℝ (Vel n t) :=
  (rows A F).finrank_range_add_finrank_ker

lemma dim_bound (A : Data n t) (F : Pairs n) : dim A F ≤ t * F.card := by
  simpa [dim,Vec,finrank_pi_fintype,mul_comm] using
    Submodule.finrank_le (LinearMap.range (rows A F))

lemma null_anti (sub : F ⊆ D) : null A D ≤ null A F :=
  fun _ h => mem_null.mpr fun e he => mem_null.mp h e (sub he)

lemma dim_mono (A : Data n t) (sub : F ⊆ D) : dim A F ≤ dim A D := by
  have h := Submodule.finrank_mono (null_anti (A := A) sub)
  have f := dim_null A F
  have d := dim_null A D
  omega

lemma dim_submod (A : Data n t) (F D : Pairs n) :
    dim A (F ∪ D) + dim A (F ∩ D) ≤ dim A F + dim A D := by
  have eq : null A (F ∪ D) = null A F ⊓ null A D := by
    apply le_antisymm (le_inf (null_anti subset_union_left) (null_anti subset_union_right))
    intro u hu
    exact mem_null.mpr fun e he => (mem_union.mp he).elim (mem_null.mp hu.1 e) (mem_null.mp hu.2 e)
  have le : null A F ⊔ null A D ≤ null A (F ∩ D) :=
    sup_le (null_anti inter_subset_left) (null_anti inter_subset_right)
  have d := Submodule.finrank_sup_add_finrank_inf_eq (null A F) (null A D)
  rw [← eq] at d
  have a := Submodule.finrank_mono le
  have b := dim_null A F
  have c := dim_null A D
  have x := dim_null A (F ∪ D)
  have y := dim_null A (F ∩ D)
  omega

lemma rows_line (A B : Data n t) (F : Pairs n) (s : ℝ) :
    rows (line A B s) F = line (rows A F) (rows B F) s := by
  apply LinearMap.ext
  intro u
  funext e
  change rate (line A B s) u _ _ = (1-s) • rate A u _ _ + s • rate B u _ _
  simp only [rate,line,Pi.add_apply,Pi.smul_apply,add_sub_add_comm,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,sum_add_distrib,smul_sum,smul_sub]

lemma dim_line (A B : Data n t) (F : Pairs n) (b : ℝ) :
    ∀ᶠ s : ℝ in cofinite, dim (line A B b) F ≤ dim (line A B s) F := by
  unfold dim
  filter_upwards [line_rank (rows A F) (rows B F) b] with s hs
  rw [rows_line,rows_line]
  exact hs

end Rigidity.E3.Block
