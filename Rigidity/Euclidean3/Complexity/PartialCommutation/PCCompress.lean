import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSystem
import Rigidity.Euclidean3.Complexity.LinearAlgebra.GridRank
import Rigidity.Euclidean3.Geometry.DimensionGap

/-! Compressing rational matrix substitutions on the three tensor factors.
The deleted rows and columns bound the rank loss. A short coprime gap
then permits one more rounding step. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {d d' : Fin 3 → ℕ}

/-- Restrict every substitution to the prescribed initial coordinates. -/
def compress (h : d' ≤ d) (M : Point α d) : Point α d' :=
  fun k i => (M k i).submatrix (Fin.castLE (h k)) (Fin.castLE (h k))

def includeIndex (h : d' ≤ d) (x : Block.TensorIndex d') : Block.TensorIndex d :=
  fun k => Fin.castLE (h k) (x k)

lemma includeIndex_injective (h : d' ≤ d) : Function.Injective (includeIndex h) :=
  fun _ _ e => funext fun k => Fin.castLE_injective (h k) (congrFun e k)

def includeBlock (β : Type) (h : d' ≤ d) :
    β × Block.TensorIndex d' → β × Block.TensorIndex d :=
  fun x => (x.1,includeIndex h x.2)

lemma includeBlock_injective (β : Type) (h : d' ≤ d) :
    Function.Injective (includeBlock β h) := by
  intro x y e
  exact Prod.ext (congrArg (@Prod.fst β (Block.TensorIndex d)) e) (includeIndex_injective h (congrArg Prod.snd e))

omit [Fintype ι] [Fintype κ] in
lemma eval_compress (S : System ι κ α) (h : d' ≤ d) (M : Point α d) :
    S.eval (compress h M) = (S.eval M).submatrix (includeBlock ι h) (includeBlock κ h) := by
  ext x y
  simp only [System.eval,submatrix_apply,Matrix.of_apply,includeBlock,(includeIndex_injective h).eq_iff]
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  simp only [Block.embed,Matrix.of_apply,includeIndex,(Fin.castLE_injective _).eq_iff,
    compress,submatrix_apply]

section Rank
variable {ι' κ' B : Type} [Fintype ι'] [Fintype κ'] [AddCommGroup B]
  [Module ℚ B] [FiniteDimensional ℚ B]

private lemma span_loss (a : ι → B) {f : ι' → ι} (hf : Function.Injective f) :
    finrank ℚ (Submodule.span ℚ (Set.range a)) ≤
      finrank ℚ (Submodule.span ℚ (Set.range (a ∘ f))) + (Fintype.card ι - Fintype.card ι') := by
  let g : {x // x ∉ Set.range f} → B := fun x => a x.val
  have eq : Set.range a = Set.range (a ∘ f) ∪ Set.range g := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j,rfl⟩ := hi
        exact .inl ⟨j,rfl⟩
      exact .inr ⟨⟨i,hi⟩,rfl⟩
    exact Set.union_subset (Set.range_comp_subset_range _ _) (by
      rintro _ ⟨j,rfl⟩
      exact ⟨j.val,rfl⟩)
  have card : Fintype.card {x // x ∉ Set.range f} = Fintype.card ι - Fintype.card ι' := by
    rw [Fintype.card_subtype_compl]
    exact congrArg (Fintype.card ι - ·) (Fintype.card_congr (Equiv.ofInjective f hf)).symm
  have le : finrank ℚ (Submodule.span ℚ (Set.range g)) ≤ Fintype.card ι - Fintype.card ι' :=
    (finrank_range_le_card g).trans_eq card
  rw [eq,Submodule.span_union]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℚ (Set.range (a ∘ f))) (Submodule.span ℚ (Set.range g))
  omega

theorem submatrix_loss (A : Matrix ι κ ℚ) {f : ι' → ι} {g : κ' → κ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    A.rank ≤ (A.submatrix f g).rank +
      ((Fintype.card ι - Fintype.card ι') + (Fintype.card κ - Fintype.card κ')) := by
  have r : A.rank ≤ (A.submatrix f id).rank + (Fintype.card ι - Fintype.card ι') := by
    rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
    exact span_loss A.row hf
  have c : (A.submatrix f id).rank ≤ (A.submatrix f g).rank +
      (Fintype.card κ - Fintype.card κ') := by
    rw [rank_eq_finrank_span_cols,rank_eq_finrank_span_cols]
    exact span_loss (A.submatrix f id).col hg
  omega

end Rank

theorem compress_rank (S : System ι κ α) (h : d' ≤ d) (M : Point α d) :
    (S.eval M).rank ≤ (S.eval (compress h M)).rank +
      (Fintype.card ι + Fintype.card κ) * (Block.volume d - Block.volume d') := by
  rw [eval_compress,add_mul,Nat.mul_sub,Nat.mul_sub]
  simpa only [Block.volume,Fintype.card_prod] using
    submatrix_loss (S.eval M) (includeBlock_injective ι h) (includeBlock_injective κ h)

/-- Volumes before and after changing a single factor share the same
positive product of the remaining factors. -/
lemma volume_factor (k : Fin 3) (pos : ∀ j, 0 < d j)
    (same : ∀ j, j ≠ k → d' j = d j) :
    ∃ t : ℕ, 0 < t ∧ Block.volume d = d k * t ∧ Block.volume d' = d' k * t := by
  let t := ∏ j ∈ univ.erase k, d j
  have e : (∏ j ∈ univ.erase k, d' j) = t :=
    prod_congr rfl (fun j hj => same _ (mem_erase.mp hj).1)
  refine ⟨t,prod_pos (fun j _ => pos j),?_,?_⟩
  · rw [Block.volume_eq]
    exact (mul_prod_erase _ _ (mem_univ k)).symm
  rw [Block.volume_eq,← e,mul_prod_erase _ _ (mem_univ k)]

theorem compress_keep (S : System ι κ α) (h : d' ≤ d) (M : Point α d) (k : Fin 3)
    (pos : ∀ j, 0 < d j) (same : ∀ j, j ≠ k → d' j = d j)
    (small : (Fintype.card ι + Fintype.card κ + 1) * (d k - d' k) < d k)
    {r : ℕ} (hr : 0 < r) (rk : r * Block.volume d ≤ (S.eval M).rank) :
    (r - 1) * Block.volume d' < (S.eval (compress h M)).rank := by
  obtain ⟨t,ht,a,b⟩ := volume_factor k pos same
  have vol : Block.volume d' ≤ Block.volume d :=
    Fintype.card_le_of_injective _ (includeIndex_injective h)
  have step : (Fintype.card ι + Fintype.card κ + 1) * (Block.volume d - Block.volume d') <
      Block.volume d := by
    rw [a,b,← Nat.sub_mul,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right small ht
  rw [add_mul,one_mul] at step
  have bound := (Nat.mul_le_mul_left r vol).trans (rk.trans (compress_rank S h M))
  have lower := Nat.le_mul_of_pos_left (Block.volume d') hr
  rw [Nat.sub_mul,one_mul]
  omega

/-- Candidate dimensions below d k which are coprime to both other dimensions. -/
def candidates (d : Fin 3 → ℕ) (k : Fin 3) : Finset ℕ :=
  (range (d k)).filter fun a => 0 < a ∧ ∀ j, j ≠ k → Nat.Coprime a (d j)

/-- Select the largest admissible smaller dimension, with the original
dimension as the default when no smaller candidate exists. -/
def nextDim (d : Fin 3 → ℕ) (k : Fin 3) : ℕ :=
  if h : (candidates d k).Nonempty then (candidates d k).max' h else d k

lemma nextDim_spec {s : ℕ} (k : Fin 3) (pos : ∀ j, 0 < d j)
    (large : gapBound s < d k) (top : ∀ j, d j ≤ d k) :
    0 < nextDim d k ∧ nextDim d k < d k ∧ (s+1) * (d k - nextDim d k) < d k ∧
      ∀ l, l ≠ k → Nat.Coprime (nextDim d k) (d l) := by
  obtain ⟨i,j,_,two⟩ := card_eq_two.mp (show (univ.erase k).card = 2 by simp)
  obtain ⟨a,pa,ak,small,ai,aj⟩ := dimension_gap large (pos i) (pos j) (top i) (top j)
  have m : a ∈ candidates d k := by
    refine mem_filter.mpr ⟨mem_range.mpr ak,pa,fun l ne => ?_⟩
    have mem := mem_erase.mpr ⟨ne,mem_univ l⟩
    rw [two,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ai
    exact aj
  have nonempty : (candidates d k).Nonempty := ⟨a,m⟩
  rw [nextDim,dif_pos nonempty]
  obtain ⟨lt,pp,cp⟩ := mem_filter.mp (max'_mem _ nonempty)
  exact ⟨pp,mem_range.mp lt,lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (le_max' _ a m) _)) small,cp⟩

def decreaseAt (d : Fin 3 → ℕ) (k : Fin 3) : Fin 3 → ℕ :=
  Function.update d k (nextDim d k)

/-- Shrink a specified maximal coordinate, keeping all other sizes and
the pairwise coprimality invariant. -/
theorem decreaseAt_spec {s : ℕ} (k : Fin 3) (pos : ∀ j, 0 < d j)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j))
    (large : gapBound s < d k) (top : ∀ j, d j ≤ d k) :
    let d' := decreaseAt d k
    d' ≤ d ∧ (∀ j, 0 < d' j) ∧
      (Pairwise fun i j => Nat.Coprime (d' i) (d' j)) ∧ (∀ j, j ≠ k → d' j = d j) ∧
      (s+1) * (d k - d' k) < d k ∧ d' k < d k ∧ Block.volume d' < Block.volume d := by
  obtain ⟨pa,ak,small,hcp⟩ := nextDim_spec k pos large top
  let a := nextDim d k
  intro d'
  have dk : d' k = a := Function.update_self _ _ _
  have same (l) (ne : l ≠ k) : d' l = d l := Function.update_of_ne ne _ _
  have cp (l) (ne : l ≠ k) : Nat.Coprime (d' k) (d' l) := by
    rw [dk,same _ ne]
    exact hcp _ ne
  obtain ⟨t,ht,h₁,h₂⟩ := volume_factor k pos same
  refine ⟨?_,?_,?_,same,by rw [dk]; exact small,by rw [dk]; exact ak,?_⟩
  · intro l
    by_cases e : l = k
    · rw [e,dk]; exact ak.le
    exact (same l e).le
  · intro l
    by_cases e : l = k
    · rw [e,dk]; exact pa
    rw [same l e]; exact pos l
  · intro u w ne
    by_cases uk : u = k
    · subst u; exact cp _ ne.symm
    by_cases wk : w = k
    · subst w; exact (cp _ ne).symm
    rw [same _ uk,same _ wk]
    exact cop ne
  rw [h₁,h₂,dk]
  exact Nat.mul_lt_mul_of_pos_right ak ht

/-- Shrink a specified maximal coordinate, keeping all other sizes and
the pairwise coprimality invariant. -/
theorem smaller_at {s : ℕ} (k : Fin 3) (pos : ∀ j, 0 < d j)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j))
    (large : gapBound s < d k) (top : ∀ j, d j ≤ d k) :
    ∃ d' : Fin 3 → ℕ, d' ≤ d ∧ (∀ j, 0 < d' j) ∧
      (Pairwise fun i j => Nat.Coprime (d' i) (d' j)) ∧ (∀ j, j ≠ k → d' j = d j) ∧
      (s+1) * (d k - d' k) < d k ∧ d' k < d k ∧ Block.volume d' < Block.volume d :=
  ⟨decreaseAt d k,decreaseAt_spec k pos cop large top⟩

theorem smaller_shape {s : ℕ} (pos : ∀ j, 0 < d j)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j))
    (big : ∃ j, gapBound s < d j) :
    ∃ (d' : Fin 3 → ℕ) (k : Fin 3), d' ≤ d ∧ (∀ j, 0 < d' j) ∧
      (Pairwise fun i j => Nat.Coprime (d' i) (d' j)) ∧ (∀ j, j ≠ k → d' j = d j) ∧
      (s+1) * (d k - d' k) < d k ∧ d' k < d k ∧ Block.volume d' < Block.volume d := by
  obtain ⟨j,hj⟩ := big
  obtain ⟨k,_,hk⟩ := exists_max_image univ d ⟨j,mem_univ j⟩
  obtain ⟨e,h⟩ := smaller_at k pos cop (hj.trans_le (hk j (mem_univ j))) (fun l => hk l (mem_univ l))
  exact ⟨e,k,h⟩

end Rigidity.E3.PC
