module

public import Rigidity.Euclidean3.Geometry.DifferencePlane

@[expose] public section

/-! The support of a nonzero hollow symmetric matrix of rank at most
two is complete bipartite apart from zero rows. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Star

lemma hollow {ι : Type} (D : ι → ι → ℝ) (d : ∀ i, D i i = 0) (sy : ∀ i j, D i j = D j i)
    (nz : ∃ i j, D i j ≠ 0) (span : ∃ b, ∃ y : ι → ℝ, ∀ j, ∃ a t : ℝ, D j = a • y + t • D b) :
    ∃ a b, D a b ≠ 0 ∧ (∀ i, D a i = 0 ∨ D b i = 0) ∧
      ∀ i j, D i j ≠ 0 ↔ (D a i ≠ 0 ∧ D b j ≠ 0) ∨ (D b i ≠ 0 ∧ D a j ≠ 0) := by
  obtain ⟨b,y,s⟩ := span
  choose u v e using s
  have form (i j) : D i j = u i * y j + v i * D b j := congrFun (e i) j
  have ne : ∃ a, D b a ≠ 0 := by
    by_contra! no
    have g (i j) : D i j = u i * y j := by rw [form i j,no j]; ring
    obtain ⟨i,j,h⟩ := nz
    have c := sy i j
    rw [g] at h
    rw [g i j,g j i] at c
    have k := d i
    rw [g] at k
    exact (mul_ne_zero_iff.mp (c ▸ h : u j * y i ≠ 0)).2
      ((mul_eq_zero.mp k).resolve_left (mul_ne_zero_iff.mp h).1)
  obtain ⟨a,ba⟩ := ne
  have ab : D a b ≠ 0 := (sy b a) ▸ ba
  have f (i) : D i b = u i * y b := by rw [form i b,d]; ring
  have h (i j) : D i j * D a b = D a i * D b j + D b i * D a j := by
    have z := form a a
    rw [d,sy b a,f a] at z
    rw [sy a i,sy b i,f i,f a,form i j,form i a,form a j,sy b a,f a]
    have ua : u a ≠ 0 := (mul_ne_zero_iff.mp ((f a) ▸ ab : u a * y b ≠ 0)).1
    apply mul_left_cancel₀ ua
    linear_combination u i * D b j * z
  have split (i) : D a i = 0 ∨ D b i = 0 := by
    have c := h i i
    rw [d] at c
    apply mul_eq_zero.mp
    linarith
  refine ⟨a,b,ab,split,fun i j => ?_⟩
  rw [← mul_ne_zero_iff_right ab,h]
  rcases split i with k|k <;> simp [k,mul_ne_zero_iff]

variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q : Config n 3} {v : Fin n}

lemma redundant_support (s : Step G V v) (hp : AlgebraicGeneric p)
    {x : nbr G V v → ℝ} (m : x ∈ space G V v p) (i : nbr G V v) (ne : x i ≠ 0) :
    ∃ j, j ≠ i ∧ x j ≠ 0 := by
  by_contra! single
  obtain ⟨⟨u,hu⟩,rfl⟩ := m
  have a (j : nbr G V v) (d : j ≠ i) : vel p u j v = 0 := single j d
  have h : FixedAt (dropEdge G v i) V p u := by
    have fix (j) (m : j ∈ V) (e : (dropEdge G v i).Adj v j) : vel p u j v = 0 := by
      obtain ⟨r,k⟩ := SimpleGraph.deleteEdges_adj.mp e
      exact a ⟨j,mem_filter.mpr ⟨m,r⟩⟩ (fun z => k (Set.mem_singleton_iff.mpr
        (congrArg (fun x : nbr G V v => s(v,x.val)) z)))
    intro j hj k hk edge
    by_cases ej : j = v
    · subst j
      rw [vel_comm]; exact fix _ hk edge
    by_cases ek : k = v
    · subst k; exact fix _ hj edge.symm
    exact mem_row_ker.mp hu _ (mem_erase.mpr ⟨ej,hj⟩) _ (mem_erase.mpr ⟨ek,hk⟩)
      (SimpleGraph.deleteEdges_adj.mp edge).1
  obtain ⟨iv,adj⟩ := mem_filter.mp i.property
  have rig := s.2.2.1.2 v s.1 _ iv adj
  exact ne (rig.fixed s.2.1.1 (Subset.refl V) (by have := s.2.1.1; omega)
    hp (fun _ _ _ => rfl) h iv s.1)

lemma few_zeros (s : OneStep G V v) (w : Witness G V v p q)
    (a b : nbr G V v) (ab : delta p q (nbr G V v) a b ≠ 0)
    (sub : W ⊆ nbr G V v)
    (zero : ∀ i : nbr G V v, i.val ∈ W → delta p q (nbr G V v) a i = 0 ∧
      delta p q (nbr G V v) b i = 0) : W.card ≤ 2 := by
  let P := radial (nbr G V v) v p
  let X := delta p q (nbr G V v) a
  let Y := delta p q (nbr G V v) b
  by_contra! big
  have vanish (x : nbr G V v → ℝ) (m : x ∈ LinearMap.range P)
      (z : ∀ i : nbr G V v, i.val ∈ W → x i = 0) : x = 0 := by
    obtain ⟨r,rfl⟩ := m
    obtain ⟨T,ts,tn⟩ := exists_subset_card_eq (show 3 ≤ W.card from big)
    let e := (equivFinOfCardEq tn).symm
    let f := fun i => (e i).val
    have h (i) : f i ∈ W := ts (e i).property
    have unit := frame_unit w.1 v f (fun _ _ t => e.injective (Subtype.ext t))
      (fun i => (mem_erase.mp (nbr_subset (sub (h i)))).1)
    have r0 : r = 0 := by
      apply Matrix.mulVec_injective_of_isUnit unit
      rw [Matrix.mulVec_zero]
      funext i
      exact z ⟨f i,sub (h i)⟩ (h i)
    rw [r0,map_zero]
  have no : X ∉ LinearMap.range P := by
    intro h
    exact ab (congrFun (vanish X h (fun i m => (zero i m).1)) b)
  have d := dim s.1 w.1 (q := p) (fun _ _ _ => rfl)
  obtain ⟨t,g⟩ := codim_one _ _ (contains w.1 (q := p) (fun _ _ _ => rfl) s.1.1)
    (by rw [d]; exact small s w.1) (delta_mem w s.1.1 a) no Y (delta_mem w s.1.1 b)
  have k := vanish (Y - t • X) g (fun i m => by
    simp only [Pi.sub_apply,Pi.smul_apply,X,Y,(zero i m).1,(zero i m).2,smul_zero,sub_self])
  have e := congrFun k a
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,X,Y,diag,smul_zero,sub_zero] at e
  exact ab ((symm p q _ _ _).trans e)

end Rigidity.E3.Star
