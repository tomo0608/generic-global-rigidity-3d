module

public import Rigidity.Euclidean3.Stress.OrbitRank
public import Rigidity.Euclidean3.Geometry.Projection

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n} {S A : Slots G V}


abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def spin : Point 3 →ₗ[ℝ] Mat where
  toFun x := !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0]
  map_add' := by
    intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' := by
    intro t x
    ext i j
    fin_cases i <;> fin_cases j <;> simp

lemma spin_skew (x : Point 3) : (spin x)ᵀ = -spin x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin]

lemma spin_zero {x : Point 3} (z : spin x = 0) : x = 0 := by
  funext i
  fin_cases i
  · exact Matrix.ext_iff.mpr z 2 1
  · exact Matrix.ext_iff.mpr z 0 2
  · exact Matrix.ext_iff.mpr z 1 0

def act (q : Config n 3) : Point 3 →ₗ[ℝ] Config n 3 where
  toFun u i := spin u *ᵥ q i
  map_add' := by intros; funext; simp [add_mulVec]
  map_smul' := by intros; funext; simp [mulVec,dotProduct,mul_sum,mul_assoc]

lemma act_inj (sp : FullSpan V q) {u : Point 3} (z : act q u = 0) : u = 0 := by
  apply spin_zero
  ext i j
  have eq : spin u i = 0 := by
    apply sp _ 0
    intro l _
    rw [dotProduct_comm]
    exact congrFun (congrFun z l) i
  exact congrFun eq j

lemma act_null (G : Graph n) (V : Finset (Fin n)) (q : Config n 3) (u : Point 3) :
    rowMap (restrict G V) 2 q (act q u) = 0 := by
  funext e
  rw [eval_row,vel]
  let x := q e.val.1 - q e.val.2
  change x ⬝ᵥ (spin u *ᵥ q e.val.1 - spin u *ᵥ q e.val.2) = 0
  rw [← mulVec_sub]
  have h : x ⬝ᵥ spin u *ᵥ x = -(x ⬝ᵥ spin u *ᵥ x) := by
    conv_lhs => rw [dotProduct_mulVec,← mulVec_transpose,spin_skew,neg_mulVec,neg_dotProduct,dotProduct_comm]
  change x ⬝ᵥ spin u *ᵥ x = 0
  linarith


lemma matrix_mem (h : q ∈ pinnedSpace M V o) (Q : Mat) :
    (fun i => Q *ᵥ q i) ∈ pinnedSpace M V o := by
  apply columns_mem
  intro k
  have e : (fun i => (Q *ᵥ q i) k) = (fun i => q i ⬝ᵥ Q k) :=
    funext fun _ => dotProduct_comm _ _
  rw [e]
  exact scalar_dot h _

def orbitVel (G : Graph n) (h : q ∈ pinnedSpace M V o) :
    Point 3 →ₗ[ℝ] LinearMap.ker (derivative G V M o q) :=
  ((act q).codRestrict (pinnedSpace M V o) (fun u => matrix_mem h (spin u))).codRestrict
    _ (fun u => LinearMap.mem_ker.mpr (act_null G V q u))

lemma rot_lower (G : Graph n) (h : q ∈ pinnedSpace M V o) (sp : FullSpan V q) :
    3 ≤ Module.finrank ℝ (LinearMap.ker (derivative G V M o q)) := by
  have inj : Function.Injective (orbitVel G h) := by
    intro a b eq
    apply sub_eq_zero.mp
    apply act_inj sp
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun v => v.val.val) eq)
  have l := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Point,Module.finrank_pi,Fintype.card_fin] using l

end Rigidity.E3.GHT
