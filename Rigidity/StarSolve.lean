import Rigidity.StarLarge
set_option maxRecDepth 6000
open Matrix Module Finset
noncomputable section
namespace Rigidity.Star

abbrev Motions := Submodule ℝ (Direction ℝ)
def FreeCenter (U : Motions) := ∀ w : Point 3, (fun _ : Fin 5 => w) ∈ U
def Onto (U : Motions) (g : Direction ℝ) := ∀ r : Row ℝ, ∃ a ∈ U, dotRow g a = r

def rates (g : Direction ℝ) : Direction ℝ →ₗ[ℝ] Row ℝ where
  toFun := dotRow g
  map_add' := by
    intro a b
    funext i
    simp [dotRow,add_mul,sum_add_distrib]
  map_smul' := by
    intro c a
    funext i
    simp [dotRow,mul_assoc,Finset.mul_sum]

variable {U : Motions} {g : Direction ℝ}

lemma onto_matrix (A : Matrix (Fin 5) (Fin 5) ℝ) (hd : A.det ≠ 0)
    (hr : ∀ i, ∃ a ∈ U, dotRow g a = A i) : Onto U g := by
  choose a ha he using hr
  intro r
  obtain ⟨v,hv⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)) r
  refine ⟨∑ i, v i • a i,U.sum_mem (fun i _ => U.smul_mem _ (ha i)),?_⟩
  change rates g _ = r
  change v ᵥ* A = r at hv
  rw [map_sum,← hv,Matrix.vecMul_eq_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (v i • ·) (he i)

lemma full_onto (hu : FreeCenter U) {a b : Direction ℝ} (ha : a ∈ U) (hb : b ∈ U)
    (hd : full g a b ≠ 0) : Onto U g := by
  unfold full form at hd
  apply onto_matrix (mat g (dotRow g a) (dotRow g b)) hd
  intro i
  induction i using Fin.cases with
  | zero => exact ⟨a,ha,rfl⟩
  | succ i =>
    induction i using Fin.cases with
    | zero => exact ⟨b,hb,rfl⟩
    | succ k =>
      refine ⟨_,hu (Pi.single k 1),?_⟩
      funext j
      rw [mat_tail]
      simp [dotRow,Pi.single_apply]

lemma outside {t : ℕ} (ht : t < 5) (v : Fin t → Row ℝ) (h : Onto U g) :
    ∃ a ∈ U, dotRow g a ∉ Submodule.span ℝ (Set.range v) := by
  by_contra! no
  have top : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro r
    obtain ⟨a,ha,rfl⟩ := h r
    exact no a ha
  have le : finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ Fintype.card (Fin t) :=
    finrank_range_le_card v
  rw [top,finrank_top,finrank_pi,Fintype.card_fin,Fintype.card_fin] at le
  omega

lemma onto_full (h : Onto U g) (hc : LinearIndependent ℝ (col g)) :
    ∃ a ∈ U, ∃ b ∈ U, full g a b ≠ 0 := by
  obtain ⟨b,hb,nb⟩ := outside (by decide : 3 < 5) (col g) h
  obtain ⟨a,ha,na⟩ := outside (by decide : 4 < 5) (Fin.cons (dotRow g b) (col g)) h
  refine ⟨a,ha,b,hb,?_⟩
  unfold full form
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  have eq : (mat g (dotRow g a) (dotRow g b)).row =
      Fin.cons (dotRow g a) (Fin.cons (dotRow g b) (col g)) := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  exact (hc.fin_cons nb).fin_cons na

def blend (g : Direction ℝ) (y : Point 3) : Direction ℝ := fun i k =>
  (1 - y 0) * g i k + y 0 * (if i = k.castSucc.castSucc then 1 else 0)

lemma blend_analytic (g : Direction ℝ) (y : Point 3) (i k) :
    AnalyticAt ℝ (fun z => blend g z i k) y := by
  have proj := (ContinuousLinearMap.proj 0 : Point 3 →L[ℝ] ℝ).analyticAt y
  exact ((analyticAt_const.sub proj).mul analyticAt_const).add (proj.mul analyticAt_const)

lemma perturb (h : Onto U g) :
    ∃ q, Onto U q ∧ LinearIndependent ℝ (col q) := by
  choose a ha he using h
  let E := (1 : Matrix (Fin 5) (Fin 5) ℝ)
  let A := fun y => Matrix.of fun i => dotRow (blend g y) (a (E i))
  have A0 : A 0 = E := by
    have e : blend g 0 = g := by funext i k; simp [blend]
    ext i j
    simp only [A,Matrix.of_apply,e,he]
  have op : IsOpen {y | (A y).det ≠ 0} := by
    refine (dense_det A ?_ ⟨0,by rw [A0]; simp [E]⟩).1
    intro y i j
    simp only [A,Matrix.of_apply,dotRow]
    apply Finset.analyticAt_sum
    intro k _
    exact analyticAt_const.mul (blend_analytic g y j k)
  let B := fun y => Matrix.of fun k (j : Fin 3) => blend g y j.castSucc.castSucc k
  have B1 : B (fun _ => 1) = 1 := by
    ext i j
    simp [B,blend,Matrix.one_apply,eq_comm]
  have dense : Dense {y | (B y).det ≠ 0} := by
    refine (dense_det B (fun y i j => blend_analytic g y j.castSucc.castSucc i)
      ⟨fun _ => 1,by rw [B1,det_one]; exact one_ne_zero⟩).2
  obtain ⟨y,hy,by'⟩ := (dense_iff_inter_open.mp dense) _ op
    ⟨0,show (A 0).det ≠ 0 by rw [A0]; simp [E]⟩
  refine ⟨blend g y,onto_matrix (A y) hy (fun i => ⟨_,ha (E i),rfl⟩),?_⟩
  have li := Matrix.linearIndependent_rows_of_det_ne_zero (A := B y) by'
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c hc
  apply li c
  funext j
  simpa [Finset.sum_apply,Matrix.row,B,col] using congrFun hc j.castSucc.castSucc

theorem dense_onto {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 15)
    (hu : FreeCenter U) (h : Onto U g) {x : Config 5 3} (hx : AlgebraicGeneric x) :
    Dense {y | ∀ s : Pattern, Onto U (power m s x y)} := by
  obtain ⟨q,hq,li⟩ := perturb h
  obtain ⟨a,ha,b,hb,hd⟩ := onto_full hq li
  refine Dense.mono ?_ (simultaneous_five lo hi hx a b q hd)
  intro y hy s
  exact full_onto hu ha hb (hy s)

section Rest
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def Solves (L : V →ₗ[ℝ] W) (D : V →ₗ[ℝ] Direction ℝ) (g : Direction ℝ) :=
  ∀ w : W, ∀ r : Row ℝ, ∃ v, L v = w ∧ dotRow g (D v) = r

theorem solves_iff (L : V →ₗ[ℝ] W) (D : V →ₗ[ℝ] Direction ℝ) (g : Direction ℝ) :
    Solves L D g ↔ Function.Surjective L ∧ Onto ((LinearMap.ker L).map D) g := by
  constructor
  · intro h
    constructor
    · intro w
      obtain ⟨v,hv,_⟩ := h w 0
      exact ⟨v,hv⟩
    · intro r
      obtain ⟨v,hv,e⟩ := h 0 r
      exact ⟨D v,⟨v,hv,rfl⟩,e⟩
  · rintro ⟨hl,ho⟩ w r
    obtain ⟨v,rfl⟩ := hl w
    obtain ⟨_,⟨u,hu,rfl⟩,e⟩ := ho (r - rates g (D v))
    change L u = 0 at hu
    change rates g (D u) = _ at e
    refine ⟨u+v,by rw [map_add,hu,zero_add],?_⟩
    change rates g _ = _
    rw [map_add,map_add,e,sub_add_cancel]

theorem replace_star {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 15)
    {L : V →ₗ[ℝ] W} {D : V →ₗ[ℝ] Direction ℝ}
    (hc : ∀ w : Point 3, ∃ v, L v = 0 ∧ D v = fun _ => w)
    (h : Solves L D g) {x : Config 5 3} (hx : AlgebraicGeneric x) :
    Dense {y | ∀ s : Pattern, Solves L D (power m s x y)} := by
  obtain ⟨hl,ho⟩ := (solves_iff L D g).mp h
  have hu : FreeCenter ((LinearMap.ker L).map D) := by
    intro w
    obtain ⟨v,hv,e⟩ := hc w
    exact ⟨v,hv,e⟩
  refine Dense.mono ?_ (dense_onto lo hi hu ho hx)
  intro y hy s
  exact (solves_iff _ _ _).mpr ⟨hl,hy s⟩
end Rest
end Rigidity.Star
