module

public import Rigidity.Euclidean3.FivePoints.FiveProofBeta

@[expose] public section

/-! Use the original two extension equations as coordinates on W/K.
The gradients of these equations are independent as maps on K. -/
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


def tests := (first p v d.b d.X).prod (second p v d.X)

structure Raw (d : Six G V S p u v a M) where
  jt : Source.jt44
  y : Config n 4
  z : Config n 4
  my : y ∈ W₁
  mz : z ∈ W₁
  ya : p v ⬝ᵥ d.alpha y = 1
  yb : quadratic (d.X y) (p v) = 0
  za : p v ⬝ᵥ d.alpha z = 0
  zb : quadratic (d.X z) (p v) = 1

lemma tests_full (jt : Source.jt44) : (W₁).map d.tests = ⊤ := by
  have h := map_null W₁ d.tests
  change finrank ℝ ((W₁).map d.tests) + finrank ℝ d.K = _ at h
  rw [d.dimK jt,d.dimW jt] at h
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [finrank_top,finrank_prod,finrank_self]
  omega

lemma raw (jt : Source.jt44) : Nonempty (Raw d) := by
  obtain ⟨y,my,e⟩ := (show ((1,0) : ℝ × ℝ) ∈ (W₁).map d.tests by rw [d.tests_full jt]; trivial)
  obtain ⟨z,mz,h⟩ := (show ((0,1) : ℝ × ℝ) ∈ (W₁).map d.tests by rw [d.tests_full jt]; trivial)
  exact ⟨jt,y,z,my,mz,congrArg Prod.fst e,congrArg Prod.snd e,
    congrArg Prod.fst h,congrArg Prod.snd h⟩

lemma X_zero (m : q ∈ d.K) : quadratic (d.X q) (p v) = 0 := d.quadX.zero _ m

lemma rate {R : Rule} {x : Point 4} (m : q ∈ d.K)
    (dv : R.vec (p v) x) (c : d.Change R q r) :
    p v ⬝ᵥ d.alpha r = -(x ⬝ᵥ d.alpha q) ∧
    quadratic (d.X r) (p v) = -(x ⬝ᵥ polar (d.X q) (p v)) :=
  ⟨eq_neg_of_add_eq_zero_left (Rule.eqZero (Rule.dot dv c.da) (d.alpha_zero m)),
    eq_neg_of_add_eq_zero_left (diff_quad c.dx dv (d.X_zero m))⟩

namespace Raw
variable {d : Six G V S p u v a M} (f : Raw d)
include f

lemma equation (l : Config n 4 →ₗ[ℝ] ℝ) (z : ∀ q ∈ d.K, l q = 0) (m : q ∈ W₁) :
    l q = (p v ⬝ᵥ d.alpha q) * l f.y + quadratic (d.X q) (p v) * l f.z := by
  let i := p v ⬝ᵥ d.alpha q
  let j := quadratic (d.X q) (p v)
  have k : q - i • f.y - j • f.z ∈ d.K := by
    refine ⟨Submodule.sub_mem _ (Submodule.sub_mem _ m (Submodule.smul_mem _ _ f.my))
      (Submodule.smul_mem _ _ f.mz),Prod.ext ?_ ?_⟩
    · change p v ⬝ᵥ d.alpha (_ - _ - _) = 0
      rw [map_sub,map_sub,map_smul,map_smul,dotProduct_sub,dotProduct_sub,dotProduct_smul,
        dotProduct_smul,f.ya,f.za,smul_eq_mul,mul_one,smul_zero,sub_zero]
      exact sub_self _
    change quadratic (d.X (_ - _ - _)) (p v) = 0
    rw [map_sub,map_sub,map_smul,map_smul,quad_sub,quad_sub,f.yb,f.zb,mul_zero,mul_one,sub_zero]
    exact sub_self _
  have h := z _ k
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_sub] at h
  exact sub_eq_zero.mp h

lemma Y_grad (m : q ∈ d.K) :
    polar (d.L q) (p v) = quadratic (d.L f.y) (p v) • d.alpha q +
      quadratic (d.L f.z) (p v) • polar (d.X q) (p v) := by
  funext i
  obtain ⟨R,_,dv,_,_,h⟩ := d.move (fun _ : Unit => q) (fun _ => m.1)
    (Pi.single i 1) (fun _ : Unit => 0)
  obtain ⟨r,e⟩ := h ()
  change d.Change R q r at e
  have t := f.equation (second p v d.L) (fun _ k => d.quadratic_zero f.jt k) e.mem
  have z := diff_quad e.dy dv (d.quadratic_zero f.jt m)
  obtain ⟨a,b⟩ := d.rate m dv e
  rw [single_dotProduct,one_mul] at a b z
  rw [a,b] at t
  simp only [second,LinearMap.coe_mk,AddHom.coe_mk] at t
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith

lemma not_scale (t : ℝ) (eq : ∀ q ∈ d.K, polar (d.X q) (p v) = t • d.alpha q) : False := by
  let s := quadratic (d.L f.y) (p v) + quadratic (d.L f.z) (p v) * t
  have E (q) (m : q ∈ d.K) : polar (d.L q) (p v) = s • d.alpha q := by
    rw [f.Y_grad m,eq _ m,smul_smul,← add_smul]
  obtain ⟨q,m,nt⟩ := d.s.aff.2
  have k := d.K_of_motion m
  have plane (x : Point 4) (hx : x ⬝ᵥ d.alpha q = 0) : quadratic (d.L q) x = 0 := by
    obtain ⟨R,y,dv,_,ds,h⟩ := d.move (fun _ : Unit => q) (fun _ => k.1) x (fun _ : Unit => s)
    obtain ⟨r,c⟩ := h ()
    change d.Change R q r at c
    obtain ⟨a,b⟩ := d.rate k dv c
    rw [hx,neg_zero] at a
    rw [eq q k,dotProduct_smul,hx,smul_zero,neg_zero] at b
    have mr : r ∈ d.K := ⟨c.mem,Prod.ext a b⟩
    have l : R.mat (d.L q + (d.L q)ᵀ) (d.L r + (d.L r)ᵀ) :=
      fun i j => R.add (c.dy i j) (c.dy j i)
    have u := Rule.vecEq (Rule.mv l dv) (show R.vec (s • d.alpha q)
      (s • d.alpha r + y () • d.alpha q) from fun i => R.mul (ds ()) (c.da i)) (E _ k)
    change polar (d.L q) x + polar (d.L r) (p v) = _ at u
    rw [E _ mr,add_comm (s • d.alpha r),add_left_inj] at u
    have v := polar_eval (d.L q) x x
    rw [u,dotProduct_smul,hx,smul_zero] at v
    unfold quadratic; linarith
  by_cases z : d.alpha q = 0
  · exact d.no_product f.jt m nt 0 0 (fun x => by rw [plane x (by rw [z,dotProduct_zero]),
      dotProduct_zero,mul_zero])
  let y := (d.alpha q ⬝ᵥ d.alpha q)⁻¹ • d.alpha q
  have e : y ⬝ᵥ d.alpha q = 1 := by
    rw [show y = _ from rfl,smul_dotProduct,smul_eq_mul,inv_mul_cancel₀]
    exact fun h => z (Four.dot_self_zero h)
  obtain ⟨b,v⟩ := Five.factor (d.L q) (d.alpha q) y e plane
  exact d.no_product f.jt m nt (d.alpha q) b (fun x => by rw [v,dotProduct_comm b x])

end Raw
end Six
end Rigidity.E3.FiveProof
