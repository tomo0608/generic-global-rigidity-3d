module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorStar

@[expose] public section

/-! A weak star imposes at most one condition on the old motions.
When its centre lies on an active line, that condition is the rate of
the two endpoints. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F : Pairs n} {v i j : Fin n} {y : Point 2}
  {M : Submodule ℝ (Config n 3)} {d : ℕ}

def Weak (p : Config n 2) (N : Finset (Fin n)) (v : Fin n)
    (M : Submodule ℝ (Config n 3)) (d : ℕ) : Prop :=
  v ∉ N ∧ (∀ x : Point 3, (fun i => if i = v then x else 0) ∈ M) ∧
  ∀ y, finrank ℝ (M.map (incident N v (Function.update p v y))) ≤ d

lemma weak_of_bound (hp : AlgebraicGeneric p) (fs : F ⊆ pairs (V.erase v)) (no : v ∉ S)
    (nv : v ∉ N) (h : finrank ℝ ((flex p F ⊓ mark p S).map (incident N v p)) ≤ d) :
    Weak p N v (flex p F ⊓ mark p S) d := by
  refine ⟨nv,fun x => ⟨(mem_flex fs).mpr ?_,?_⟩,fun y => (specialize hp fs no _ y).trans h⟩
  · intro e he
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (fs he)).1
    simp [rate,(mem_erase.mp a).1,(mem_erase.mp b).1]
  intro i hi
  exact ⟨0,fun j hj => by simp [show j ≠ v from fun k => no (k ▸ hj)]⟩

def rays (p : Config n 2) (N : Finset (Fin n)) (y : Point 2) : Point 3 →ₗ[ℝ] (N → ℝ) where
  toFun x i := cofactorRow (y - p i) ⬝ᵥ x
  map_add' := by intro a b; funext i; exact dotProduct_add _ _ _
  map_smul' := by intro a b; funext i; exact dotProduct_smul _ _ _

def Good (p : Config n 2) (N : Finset (Fin n)) (y : Point 2) : Prop :=
  ∀ x : Point 3, (∀ i ∈ N, cofactorRow (y - p i) ⬝ᵥ x = 0) → x = 0

def Can (p : Config n 2) (N : Finset (Fin n)) (y : Point 2) (u : Config n 3) : Prop :=
  ∃ x : Point 3, ∀ i ∈ N, cofactorRow (y - p i) ⬝ᵥ (x - u i) = 0

lemma rays_dim (g : Good p N y) : finrank ℝ (LinearMap.range (rays p N y)) = 3 := by
  have inj : Function.Injective (rays p N y) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun x h => g _ fun i hi => congrFun h ⟨i,hi⟩
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Point]

lemma inc_apply (no : v ∉ N) (i : N) :
    incident N v (Function.update p v y) u i = cofactorRow (y - p i) ⬝ᵥ (u v - u i) := by
  have h : i.val ≠ v := fun h => no (h ▸ i.property)
  simp [incident,rate,h]

lemma Weak.contains (w : Weak p N v M d) (y : Point 2) :
    LinearMap.range (rays p N y) ≤ M.map (incident N v (Function.update p v y)) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨_,w.2.1 x,?_⟩
  funext i
  have h : i.val ≠ v := fun h => w.1 (h ▸ i.property)
  rw [inc_apply w.1,if_pos rfl,if_neg h,sub_zero]
  rfl

lemma can_iff (no : v ∉ N) : Can p N y u ↔
    incident N v (Function.update p v y) u ∈ LinearMap.range (rays p N y) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨u v - x,?_⟩
    funext i
    have k := h i i.property
    rw [dotProduct_sub,sub_eq_zero] at k
    rw [inc_apply no]
    change cofactorRow (y - p i) ⬝ᵥ _ = _
    rw [dotProduct_sub,k,dotProduct_sub]
  rintro ⟨x,h⟩
  refine ⟨u v - x,fun i hi => ?_⟩
  have k := congrFun h ⟨i,hi⟩
  rw [inc_apply no] at k
  change cofactorRow (y - p i) ⬝ᵥ x = cofactorRow (y - p i) ⬝ᵥ (u v - u i) at k
  simp only [dotProduct_sub] at k ⊢
  linarith

def OnLine (p : Config n 2) (i j : Fin n) (y : Point 2) : Prop :=
  ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ y - p i = a • (p i - p j) ∧ y - p j = b • (p i - p j)

lemma row_scale (a : ℝ) (z : Point 2) : cofactorRow (a • z) = a ^ 2 • cofactorRow z := by
  funext k
  fin_cases k <;> simp [cofactorRow] <;> ring

lemma Can.zero (h : Can p N y u) (hi : i ∈ N) (hj : j ∈ N) (l : OnLine p i j y) :
    rate p u i j = 0 := by
  obtain ⟨a,b,na,nb,ai,bj⟩ := l
  obtain ⟨x,e⟩ := h
  have c := e i hi
  have d := e j hj
  rw [ai,row_scale,smul_dotProduct,smul_eq_mul] at c
  rw [bj,row_scale,smul_dotProduct,smul_eq_mul] at d
  replace c := (mul_eq_zero.mp c).resolve_left (pow_ne_zero 2 na)
  replace d := (mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 nb)
  rw [rate,dotProduct_sub]
  rw [dotProduct_sub] at c d
  linarith

lemma Weak.rigid (w : Weak p N v M 3) (g : Good p N y) (h : u ∈ M) : Can p N y u := by
  have eq := Submodule.eq_of_le_of_finrank_eq (w.contains y)
    (le_antisymm (Submodule.finrank_mono (w.contains y))
      ((w.2.2 y).trans (rays_dim g).symm.le))
  rw [can_iff w.1,eq]
  exact ⟨u,h,rfl⟩

lemma rate_sub (p : Config n 2) (u r : Config n 3) (i j : Fin n) (a : ℝ) :
    rate p (u - a • r) i j = rate p u i j - a * rate p r i j := by
  simp only [rate,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

lemma Weak.line (w : Weak p N v M 4) (g : Good p N y) (h : u ∈ M) (m : r ∈ M)
    (hi : i ∈ N) (hj : j ∈ N) (l : OnLine p i j y)
    (z : rate p u i j = 0) (nz : rate p r i j ≠ 0) : Can p N y u := by
  let L := incident N v (Function.update p v y)
  have miss : L r ∉ LinearMap.range (rays p N y) :=
    fun k => nz (((can_iff w.1).mpr k).zero hi hj l)
  obtain ⟨t,e⟩ := codim_one _ _ (w.contains y)
    (by rw [rays_dim g]; exact w.2.2 y) ⟨r,m,rfl⟩ miss (L u) ⟨u,h,rfl⟩
  have a : Can p N y (u - t • r) := (can_iff w.1).mpr (by rw [map_sub,map_smul]; exact e)
  have b := a.zero hi hj l
  rw [rate_sub,z,zero_sub,neg_eq_zero] at b
  simpa [(mul_eq_zero.mp b).resolve_right nz] using a

end Rigidity.E3.Cofactor
