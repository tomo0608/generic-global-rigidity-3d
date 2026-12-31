module

public import Rigidity.Euclidean3.FivePoints.FiveProofSixMove

@[expose] public section

/-! Two independent linear tests. Subtraction of the corresponding
products of linear forms makes the polar vanish at the deleted label
on the whole four-dimensional space. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
open Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable (d : Six G V S p u v a M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p u a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p


structure Frame (d : Six G V S p u v a M) (w : Fin n) where
  jt : Source.jt44
  hw : w ∈ B₁
  full : (W₁).map (d.F w (p v)) = ⊤
  y : Config n 4
  z : Config n 4
  my : y ∈ W₁
  mz : z ∈ W₁
  ya : p v ⬝ᵥ d.alpha y = 1
  yb : p v ⬝ᵥ d.beta w y = 0
  za : p v ⬝ᵥ d.alpha z = 0
  zb : p v ⬝ᵥ d.beta w z = 1

lemma frame (jt : Source.jt44) (hw : w ∈ B₁) (full : (W₁).map (d.F w (p v)) = ⊤) :
    Nonempty (Frame d w) := by
  obtain ⟨y,my,e⟩ := (show ((1,0) : ℝ × ℝ) ∈ (W₁).map (d.F w (p v)) by rw [full]; trivial)
  obtain ⟨z,mz,h⟩ := (show ((0,1) : ℝ × ℝ) ∈ (W₁).map (d.F w (p v)) by rw [full]; trivial)
  exact ⟨jt,hw,full,y,z,my,mz,congrArg Prod.fst e,congrArg Prod.snd e,
    congrArg Prod.fst h,congrArg Prod.snd h⟩

structure Quad (d : Six G V S p u v a M) (Z : Config n 4 →ₗ[ℝ] Mat4) : Prop where
  zero : ∀ q ∈ d.K, quadratic (Z q) (p v) = 0
  move : ∀ {R q r}, d.Change R q r → R.mat (Z q) (Z r)

lemma quadY (jt : Source.jt44) : Quad d d.L := ⟨fun _ m => d.quadratic_zero jt m,fun h => h.dy⟩
lemma quadX : Quad d d.X :=
  ⟨fun _ m => congrArg Prod.snd (show (first p v d.b d.X _,second p v d.X _) = 0 from m.2),
    fun h => h.dx⟩

namespace Frame
variable {d : Six G V S p u v a M} {Z : Config n 4 →ₗ[ℝ] Mat4}
  (f : Frame d w) (g : Quad d Z)

include f
lemma split (m : q ∈ W₁) :
    q - (p v ⬝ᵥ d.alpha q) • f.y - (p v ⬝ᵥ d.beta w q) • f.z ∈ d.K := by
  rw [← d.full_ker f.jt f.hw f.full]
  refine ⟨Submodule.sub_mem _ (Submodule.sub_mem _ m (Submodule.smul_mem _ _ f.my))
    (Submodule.smul_mem _ _ f.mz),Prod.ext ?_ ?_⟩
  · change p v ⬝ᵥ d.alpha (_ - _ - _) = 0
    rw [map_sub,map_sub,map_smul,map_smul,dotProduct_sub,dotProduct_sub,dotProduct_smul,
      dotProduct_smul,f.ya,f.za,smul_eq_mul,mul_one,smul_zero,sub_self,sub_zero]
  change p v ⬝ᵥ d.beta w (_ - _ - _) = 0
  rw [map_sub,map_sub,map_smul,map_smul,dotProduct_sub,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,f.yb,f.zb,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,sub_zero,sub_self]

include g

lemma row (m : q ∈ W₁) :
    quadratic (Z q) (p v) = (p v ⬝ᵥ d.alpha q) * quadratic (Z f.y) (p v) +
      (p v ⬝ᵥ d.beta w q) * quadratic (Z f.z) (p v) := by
  have h := g.zero _ (f.split m)
  rw [map_sub,map_sub,map_smul,map_smul,quad_sub,quad_sub] at h
  linarith

lemma gradient (m : q ∈ d.K) :
    polar (Z q) (p v) = quadratic (Z f.y) (p v) • d.alpha q +
      quadratic (Z f.z) (p v) • d.beta w q := by
  funext i
  obtain ⟨R,_,dv,_,_,h⟩ := d.move (fun _ : Unit => q) (fun _ => m.1)
    (Pi.single i 1) (fun _ : Unit => 0)
  obtain ⟨r,e⟩ := h ()
  change d.Change R q r at e
  have a := Rule.eqZero (Rule.dot dv e.da) (d.alpha_zero m)
  have b := Rule.eqZero (Rule.dot dv (e.db w f.hw)) (d.beta_zero f.jt m f.hw)
  have z := diff_quad (g.move e) dv (g.zero _ m)
  rw [single_dotProduct,one_mul] at a b z
  rw [f.row g e.mem] at z
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  linear_combination z - quadratic (Z f.y) (p v) * a - quadratic (Z f.z) (p v) * b

omit g in
def coef (Z : Config n 4 →ₗ[ℝ] Mat4) (r : Config n 4) :=
  polar (Z r) (p v) - quadratic (Z f.y) (p v) • d.alpha r -
    quadratic (Z f.z) (p v) • d.beta w r

lemma coef_val (m : q ∈ W₁) :
    p v ⬝ᵥ f.coef Z q = quadratic (Z q) (p v) := by
  rw [coef,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,polar_eval]
  have h := f.row g m
  unfold quadratic at h ⊢
  linarith

lemma coef_lin (m : q ∈ W₁) :
    f.coef Z q = (p v ⬝ᵥ d.alpha q) • f.coef Z f.y + (p v ⬝ᵥ d.beta w q) • f.coef Z f.z := by
  have h := f.gradient g (f.split m)
  simp only [polar,map_sub,map_smul,transpose_sub,transpose_smul,sub_mulVec,add_mulVec,
    smul_mulVec,smul_sub,smul_comm (quadratic (Z f.y) (p v)) (p v ⬝ᵥ d.alpha q),
    smul_comm (quadratic (Z f.y) (p v)) (p v ⬝ᵥ d.beta w q),
    smul_comm (quadratic (Z f.z) (p v)) (p v ⬝ᵥ d.alpha q),
    smul_comm (quadratic (Z f.z) (p v)) (p v ⬝ᵥ d.beta w q)] at h
  simp only [coef,polar,add_mulVec,smul_sub,smul_add]
  linear_combination (norm := abel) h

end Frame

def remForm (d : Six G V S p u v a M) (w : Fin n) (Z : Config n 4 →ₗ[ℝ] Mat4)
    (A B : Point 4) (q : Config n 4) :=
  Z q - vecMulVec (d.alpha q) A - vecMulVec (d.beta w q) B

lemma rem_quad {Z : Config n 4 →ₗ[ℝ] Mat4} (A B x : Point 4) :
    quadratic (d.remForm w Z A B q) x =
      quadratic (Z q) x - (A ⬝ᵥ x) * (x ⬝ᵥ d.alpha q) - (B ⬝ᵥ x) * (x ⬝ᵥ d.beta w q) := by
  rw [remForm,quadratic,sub_mulVec,sub_mulVec,Five.outer_apply,Five.outer_apply,
    dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  rfl

lemma polar_rem {Z : Config n 4 →ₗ[ℝ] Mat4} (A B x : Point 4) :
    polar (d.remForm w Z A B q) x = polar (Z q) x -
      ((x ⬝ᵥ A) • d.alpha q + (x ⬝ᵥ d.alpha q) • A) -
      ((x ⬝ᵥ B) • d.beta w q + (x ⬝ᵥ d.beta w q) • B) := by
  have t (x y : Point 4) : (vecMulVec x y)ᵀ = vecMulVec y x := by
    ext; simp [vecMulVec_apply,mul_comm]
  simp only [polar,remForm,transpose_sub,t,add_mulVec,sub_mulVec,Five.outer_apply,
    dotProduct_comm A x,dotProduct_comm B x,dotProduct_comm (d.alpha q) x,
    dotProduct_comm (d.beta w q) x]
  abel

namespace Frame
variable {d : Six G V S p u v a M} {Z : Config n 4 →ₗ[ℝ] Mat4}
  (f : Frame d w) (g : Quad d Z)

include g
lemma cancel (m : q ∈ W₁) :
    polar (d.remForm w Z (f.coef Z f.y) (f.coef Z f.z) q) (p v) = 0 := by
  rw [polar_rem,f.coef_val g f.my,f.coef_val g f.mz]
  have t := f.coef_lin g m
  unfold coef at t ⊢
  linear_combination (norm := abel) t

end Frame
end Six
end Rigidity.E3.FiveProof
