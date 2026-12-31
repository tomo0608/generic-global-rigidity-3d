module

public import Rigidity.Euclidean3.Elimination.PlaneBranch

@[expose] public section

/-! The constant-rate case. Differentiating a motion while varying just
the deleted vertex recovers the three spatial coordinates of the motion.
Together with the original equation this gives an affine homogeneous lift. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Star
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p u : Config n 3} {v : Fin n}

lemma constant_affine (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (c : (1 : nbr G V v → ℝ) ∈ space G V v p)
    {x : Fin n → ℝ} (m : (fun i : nbr G V v => x i) ∈ space G V v p) :
    AffineValues (nbr G V v) p x := by
  have no : (1 : nbr G V v → ℝ) ∉ LinearMap.range (radial (nbr G V v) v p) := by
    rintro ⟨z,e⟩
    have k (i : nbr G V v) : (p i - p v) ⬝ᵥ z = 1 := congrFun e i
    have eq : z = 0 := by
      apply full_span hp (s.1.2.1.degree s.1.1) _ (1 + p v ⬝ᵥ z)
      intro i mi
      have h := k ⟨i,mi⟩
      rw [sub_dotProduct] at h
      exact sub_eq_iff_eq_add.mp h
    obtain ⟨i,mi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (s.1.2.1.degree s.1.1))
    have a := k ⟨i,mi⟩
    rw [eq,dotProduct_zero] at a
    exact zero_ne_one a
  obtain ⟨t,z,e⟩ := codim_one _ _ (contains hp (q := p) (fun _ _ _ => rfl) s.1.1)
    (by rw [dim s.1 hp (fun _ _ _ => rfl)]; exact small s hp) c no _ m
  refine ⟨t - p v ⬝ᵥ z,z,fun i hi => ?_⟩
  have a : (p i - p v) ⬝ᵥ z = x i - t * 1 := congrFun e ⟨i,hi⟩
  rw [sub_dotProduct] at a
  linarith

lemma moment (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (c : (1 : nbr G V v → ℝ) ∈ space G V v p) (m : FixedAt G (V.erase v) p u) :
    AffineValues (nbr G V v) p (fun i => (p i - p v) ⬝ᵥ u i) := by
  let y : Config n 3 := fun i => if i = v then 0 else u i
  have fixed : FixedAt G (V.erase v) p y := by
    intro i hi j hj a
    simpa [vel,y,(mem_erase.mp hi).1,(mem_erase.mp hj).1] using m i hi j hj a
  refine constant_affine s hp c ⟨⟨y,mem_row_ker.mpr fixed⟩,?_⟩
  funext i
  change vel p y i v = _
  simp [vel,y,(mem_filter.mp i.property).2.ne.symm]

lemma varied_motion (hp : AlgebraicGeneric p) (m : FixedAt G (V.erase v) p u)
    (z : Point 3) (a : ℝ) (k : Fin 3) :
    ∃ K : IntermediateField ℚ ℝ, ∃ D : Differential K, ∃ r : Config n 3,
      ∃ dz : Point 3, ∃ da : ℝ, Jet D a da ∧ Jet3 D z dz ∧
      Jet3 D (p v) (Pi.single k 1) ∧ (∀ i ∈ V.erase v, Jet3 D (p i) 0) ∧
      (∀ i, Jet3 D (u i) (r i)) ∧ FixedAt G (V.erase v) p r := by
  let d : Fin n × Fin 3 → ℚ := fun e => if e.1 = v ∧ e.2 = k then 1 else 0
  let b : (Fin n × Fin 3) ⊕ Option (Fin 3) → ℝ := Sum.elim (flat u) (fun i => i.elim a z)
  obtain ⟨K,D,pa,g⟩ := extend_derivation hp d b
  choose y hy using g
  let r : Config n 3 := fun i j => (D.deriv (y (.inl (i,j)))).val
  have du (i) : Jet3 D (u i) (r i) := fun j => ⟨_,hy (.inl (i,j)),rfl⟩
  have away (i) (mi : i ∈ V.erase v) : Jet3 D (p i) 0 := by
    intro j
    obtain ⟨l,e,k⟩ := pa (i,j)
    exact ⟨l,e,by rw [k]; simp [d,(mem_erase.mp mi).1]⟩
  refine ⟨K,D,r,fun i => (D.deriv (y (.inr (some i)))).val,_,⟨_,hy (.inr none),rfl⟩,
    fun i => ⟨_,hy (.inr (some i)),rfl⟩,?_,away,du,?_⟩
  · intro j
    obtain ⟨l,e,h⟩ := pa (v,j)
    exact ⟨l,e,by rw [h]; simp [d,Pi.single_apply,apply_ite]⟩
  intro i hi j hj adj
  have h := ((away i hi).sub (away j hj)).dot ((du i).sub (du j))
  have e := m i hi j hj adj
  unfold vel at e
  rw [e,sub_self,zero_dotProduct,add_zero] at h
  exact h.unique ⟨0,rfl,by rw [map_zero]; rfl⟩

theorem spatial_affine (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (c : (1 : nbr G V v → ℝ) ∈ space G V v p)
    (m : FixedAt G (V.erase v) p u) (k : Fin 3) :
    AffineValues (nbr G V v) p (fun i => u i k) := by
  obtain ⟨a,z,e⟩ := moment s hp c m
  obtain ⟨K,D,r,dz,da,h,d,av,away,du,mr⟩ := varied_motion hp m z a k
  obtain ⟨b,y,g⟩ := moment s hp c mr
  refine ⟨b-da,y-dz,fun i mi => ?_⟩
  dsimp only at e g
  have pi := away _ (nbr_subset mi)
  have jet := ((pi.sub av).dot (du i)).sub (pi.dot d)
  have f : (p i - p v) ⬝ᵥ u i - p i ⬝ᵥ z = a := by rw [e i mi,add_sub_cancel_right]
  rw [f] at jet
  have v := jet.unique h
  simp only [zero_sub,neg_dotProduct,single_dotProduct,one_mul,zero_dotProduct,add_zero] at v
  rw [dotProduct_sub]
  linarith only [v,g i mi]

end Rigidity.E3.Star
