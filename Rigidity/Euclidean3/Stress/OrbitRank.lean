module

public import Rigidity.Euclidean3.Stress.PinnedKernel
public import Rigidity.Euclidean3.Stress.OrbitBasic

@[expose] public section

/-! Dimensions of the pinned stress kernel. A deficient placement
admits a whole scalar kernel of normal velocities. If the placement
is nonzero, at least one rotation is independent of those velocities. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {o : Fin n}
  {M : StressMatrix n} {p x : Config n 3}

def scalarSpace (M : StressMatrix n) (V : Finset (Fin n)) (o : Fin n) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {a | M *ᵥ a = 0 ∧ a o = 0 ∧ ∀ i ∉ V, a i = 0}
  zero_mem' := ⟨M.mulVec_zero,rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨x,y,z⟩ ⟨u,v,w⟩
    exact ⟨by rw [mulVec_add,x,u,add_zero],by simp [y,v],fun i hi => by simp [z i hi,w i hi]⟩
  smul_mem' := by
    rintro t a ⟨x,y,z⟩
    exact ⟨by rw [mulVec_smul,x,smul_zero],by simp [y],fun i hi => by simp [z i hi]⟩

lemma scalar_mem (h : x ∈ pinnedSpace M V o) (k : Fin 3) :
    (fun i => x i k) ∈ scalarSpace M V o :=
  ⟨h.1 k,congrFun h.2.1 k,fun i hi => congrFun (h.2.2 i hi) k⟩

lemma columns_mem (h : ∀ k, (fun i => x i k) ∈ scalarSpace M V o) :
    x ∈ pinnedSpace M V o :=
  ⟨fun k => (h k).1,funext fun k => (h k).2.1,fun i hi => funext fun k => (h k).2.2 i hi⟩

def columns (M : StressMatrix n) (V : Finset (Fin n)) (o : Fin n) :
    pinnedSpace M V o ≃ₗ[ℝ] (Fin 3 → scalarSpace M V o) where
  toFun x k := ⟨fun i => x.val i k,scalar_mem x.property k⟩
  invFun a := ⟨fun i k => (a k).val i,columns_mem (fun k => (a k).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pinned_dim (M : StressMatrix n) (V : Finset (Fin n)) (o : Fin n) :
    Module.finrank ℝ (pinnedSpace M V o) = 3 * Module.finrank ℝ (scalarSpace M V o) := by
  rw [(columns M V o).finrank_eq]
  simp [Module.finrank_pi_fintype]

lemma scalar_pin (s : Stress G V p M) {u : Fin n → ℝ} (h : M *ᵥ u = 0) (o : Fin n) :
    (fun i => if i ∈ V then u i - u o else 0) ∈ scalarSpace M V o := by
  let y : Config n 3 := fun i _ => u i
  have k := scalar_mem (pin_mem s o (show y ∈ kernelSpace M from fun _ => h)) 0
  convert k using 1
  funext i
  by_cases hi : i ∈ V <;> simp [pinAt,hi,y]

theorem pinned_dim_lower (s : Stress G V p M) (_ho : o ∈ V) (lt : M.rank < V.card - 4) :
    12 ≤ Module.finrank ℝ (pinnedSpace M V o) := by
  let K := LinearMap.ker M.mulVecLin
  let F : K →ₗ[ℝ] (scalarSpace M V o × ℝ × (↥(Vᶜ) → ℝ)) := {
    toFun u := (⟨_,scalar_pin s (u := u.val) u.property o⟩,u.val o,fun i => u.val i)
    map_add' := by
      intro x y
      refine Prod.ext (Subtype.ext ?_) rfl
      funext i
      by_cases hi : i ∈ V <;> simp [hi]; ring
    map_smul' := by
      intro t x
      refine Prod.ext (Subtype.ext ?_) rfl
      funext i
      by_cases hi : i ∈ V <;> simp [hi,mul_sub] }
  have inj : Function.Injective F := by
    intro x y e
    have val : x.val o = y.val o := congrArg (fun z => z.2.1) e
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ V
    · have eq := congrArg (fun z => z.1.val i) e
      simpa [F,hi,val] using eq
    exact congrArg (fun z => z.2.2 ⟨i,mem_compl.mpr hi⟩) e
  have le := LinearMap.finrank_le_finrank_of_injective inj
  simp only [K,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,Fintype.card_coe,
    card_compl,Fintype.card_fin] at le
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi,Fintype.card_fin] at dim
  have sz := card_le_univ V
  rw [Fintype.card_fin] at sz
  rw [pinned_dim]
  omega

lemma scalar_dot (m : x ∈ pinnedSpace M V o) (z : Point 3) :
    (fun i => x i ⬝ᵥ z) ∈ scalarSpace M V o := by
  have e : (fun i => x i ⬝ᵥ z) =
      ∑ k : Fin 3, z k • (fun i => x i k) := by
    funext i
    simp [Finset.sum_apply,dotProduct,mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (scalar_mem m k)

lemma along_mem {a : Fin n → ℝ} (m : a ∈ scalarSpace M V o) (z : Point 3) :
    (fun i => a i • z) ∈ pinnedSpace M V o := by
  apply columns_mem
  intro k
  simpa only [Pi.smul_apply,smul_eq_mul,mul_comm] using
    (show (fun i => z k * a i) ∈ scalarSpace M V o from Submodule.smul_mem _ (z k) m)

lemma perp_pair (x z : Point 3) :
    ∃ y : Point 3, y ≠ 0 ∧ x ⬝ᵥ y = 0 ∧ z ⬝ᵥ y = 0 := by
  let P : Point 3 →ₗ[ℝ] ℝ × ℝ := {
    toFun y := (x ⬝ᵥ y,z ⬝ᵥ y)
    map_add' := by intros; simp [dotProduct_add]
    map_smul' := by intros; simp [dotProduct_smul] }
  have ne : LinearMap.ker P ≠ ⊥ := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp [Point,Module.finrank_pi,Module.finrank_prod] at le
  obtain ⟨y,hy,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨y,nz,congrArg Prod.fst (show P y = 0 from hy),congrArg Prod.snd (show P y = 0 from hy)⟩

lemma rotational (G : Graph n) (m : x ∈ pinnedSpace M V o) (u w : Point 3) :
    ∃ r : LinearMap.ker (derivative G V M o x), ∀ i,
      r.val.val i = (x i ⬝ᵥ u) • w - (x i ⬝ᵥ w) • u := by
  let r : pinnedSpace M V o := ⟨_,Submodule.sub_mem _
    (along_mem (scalar_dot m u) w) (along_mem (scalar_dot m w) u)⟩
  have k : derivative G V M o x r = 0 := by
    funext e
    change rowMap _ 2 x r.val e = 0
    rw [eval_row,vel]
    simp only [r,Pi.sub_apply,dotProduct_sub,dotProduct_smul,sub_dotProduct,smul_eq_mul]
    ring
  exact ⟨⟨r,k⟩,fun _ => rfl⟩

lemma deficient_rank (_s : Stress G V 0 M) (ho : o ∈ V) (h : x ∈ pinnedSpace M V o)
    (big : 12 ≤ Module.finrank ℝ (pinnedSpace M V o))
    (hi : Module.finrank ℝ (LinearMap.ker (derivative G V M o x)) ≤ 4) :
    FullSpan V x := by
  intro z c orth
  by_contra nz
  have cz : c = 0 := by simpa [h.2.1] using (orth o ho).symm
  have orth_all (i) : x i ⬝ᵥ z = 0 := by
    by_cases hi : i ∈ V
    · exact (orth i hi).trans cz
    rw [h.2.2 _ hi,zero_dotProduct]
  let D := derivative G V M o x
  have non : x ≠ 0 := by
    intro e
    have zero : derivative G V M o x = 0 := by
      ext r j
      change rowMap _ 2 x r.val j = 0
      rw [eval_row,vel,e]
      simp
    rw [LinearMap.ker_eq_top.mpr zero,finrank_top] at hi
    omega
  have ker (a : scalarSpace M V o) :
      (⟨_,along_mem a.property z⟩ : pinnedSpace M V o) ∈ LinearMap.ker D := by
    rw [LinearMap.mem_ker]
    funext e
    change rowMap _ 2 x (fun i => a.val i • z) e = 0
    rw [eval_row,vel,dotProduct_sub,dotProduct_smul,dotProduct_smul,sub_dotProduct,
      orth_all,orth_all,sub_self,smul_zero,smul_zero,sub_zero]
  let F : scalarSpace M V o →ₗ[ℝ] LinearMap.ker D := {
    toFun a := ⟨_,ker a⟩
    map_add' := by
      intro a b
      exact Subtype.ext (Subtype.ext (funext fun i => add_smul (a.val i) (b.val i) z))
    map_smul' := by
      intro t a
      exact Subtype.ext (Subtype.ext (funext fun i => mul_smul t (a.val i) z)) }
  have inj : Function.Injective F := by
    intro a b eq
    apply Subtype.ext
    funext i
    have e : a.val i • z = b.val i • z := congrArg (fun r => r.val.val i) eq
    exact smul_left_injective ℝ nz e
  have sur : Function.Surjective F := by
    have lo := LinearMap.finrank_le_finrank_of_injective inj
    rw [pinned_dim] at big
    change Module.finrank ℝ (LinearMap.ker D) ≤ 4 at hi
    have dims : Module.finrank ℝ (scalarSpace M V o) = Module.finrank ℝ (LinearMap.ker D) := by omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (V := scalarSpace M V o) (V₂ := LinearMap.ker D) dims (f := F)).mp inj
  obtain ⟨i,xi⟩ := Function.ne_iff.mp non
  change x i ≠ 0 at xi
  obtain ⟨w,nw,u,v⟩ := perp_pair (x i) z
  obtain ⟨r,e⟩ := rotational G h (x i) w
  obtain ⟨a,ha⟩ := sur r
  have id : a.val i • z = (x i ⬝ᵥ x i) • w - (x i ⬝ᵥ w) • x i :=
    (congrArg (fun t => t.val.val i) ha).trans (e i)
  have k := congrArg (fun b => b ⬝ᵥ w) id
  simp only [sub_dotProduct,smul_dotProduct,v,u,smul_zero,sub_zero,smul_eq_mul,mul_zero] at k
  exact mul_ne_zero (mt dotProduct_self_eq_zero.mp xi) (mt dotProduct_self_eq_zero.mp nw) k.symm

end Rigidity.E3.GHT
