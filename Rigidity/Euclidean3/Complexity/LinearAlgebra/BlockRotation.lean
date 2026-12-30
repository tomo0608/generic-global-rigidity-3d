import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockCommute
import Rigidity.Euclidean3.Geometry.Rotations
import Rigidity.Euclidean3.Stress.Kernel

/-! Translations, rotations and arbitrary velocities on inactive labels
give an affine family of maps into the kernel of the block rows. At
the scalar end the map is injective, hence also off a finite set. -/
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {X : Finset (Fin n)} {A : Data n t} {p : Config n 3}

abbrev Parameters (X : Finset (Fin n)) (t : ℕ) :=
  Fin t → Point 3 × Point 3 × (↥(Xᶜ) → Point 3)

def skew (u : Parameters X t) (k l : Fin 3) : Vec t := fun b => GHT.spin (u b).2.1 k l

lemma skew_flip (u : Parameters X t) (k l : Fin 3) : skew u k l = -skew u l k := by
  funext b
  exact Matrix.ext_iff.mpr (GHT.spin_skew (u b).2.1) l k

def rotate (X : Finset (Fin n)) (A : Data n t) : Parameters X t →ₗ[ℝ] Vel n t where
  toFun u i k := if h : i ∈ X then
      (fun b => (u b).1 k) + ∑ l, A i l (skew u k l)
    else fun b => (u b).2.2 ⟨i,mem_compl.mpr h⟩ k
  map_add' u r := by
    funext i k
    by_cases h : i ∈ X
    · have e (l) : skew (u + r) k l = skew u k l + skew r k l := by
        funext b
        simp [skew]
      simp only [h,dif_pos,e,map_add,sum_add_distrib,Pi.add_apply,Prod.fst_add]
      rw [add_add_add_comm]; rfl
    simp [h]
    rfl
  map_smul' c u := by
    funext i k
    by_cases h : i ∈ X
    · have e (l) : skew (c • u) k l = c • skew u k l := by
        funext b
        simp [skew]
      simp only [h,dif_pos,e,map_smul,Pi.smul_apply,RingHom.id_apply,smul_add,smul_sum]
      rfl
    simp [h]
    rfl

lemma rotate_apply (A : Data n t) (u : Parameters X t) {i : Fin n} (hi : i ∈ X) (k : Fin 3) :
    rotate X A u i k = (fun b => (u b).1 k) + ∑ l, A i l (skew u k l) := by
  simp [rotate,hi]

lemma rotate_line (X : Finset (Fin n)) (A B : Data n t) (s : ℝ) :
    rotate X (line A B s) = line (rotate X A) (rotate X B) s := by
  apply LinearMap.ext
  intro u
  change rotate X (line A B s) u = (1-s) • rotate X A u + s • rotate X B u
  funext i k
  by_cases hi : i ∈ X
  · simp only [Pi.add_apply,Pi.smul_apply,rotate_apply _ _ hi,line,LinearMap.add_apply,
      LinearMap.smul_apply,sum_add_distrib,smul_sum,smul_add]
    module
  funext b
  simp [rotate,hi]
  ring

lemma rotate_null (h : Compatible A) (u : Parameters X t) : rotate X A u ∈ null A (pairs X) := by
  apply mem_null.mpr
  rintro ⟨i,j⟩ m
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp m).1
  let D := fun k => A i k - A j k
  have swap (k l) : D k (D l (skew u k l)) = -D l (D k (skew u l k)) := by
    have comm : Commute (D k) (D l) := by
      by_cases kl : k = l
      · rw [kl]
      exact h.diff _ _ kl
    rw [skew_flip,map_neg,map_neg]
    exact congrArg Neg.neg (congrArg (fun T : Module.End ℝ (Vec t) => T (skew u l k)) comm.eq)
  have diff (k) : rotate X A u i k - rotate X A u j k = ∑ l, D l (skew u k l) := by
    rw [rotate_apply _ _ a,rotate_apply _ _ b,add_sub_add_left_eq_sub,← sum_sub_distrib]
    rfl
  change rate _ _ i j = 0
  simp only [rate,diff,map_sum]
  let z := ∑ k, ∑ l, D k (D l (skew u k l))
  have opp : z = -z := by
    unfold z
    conv_lhs => rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => swap _ _
  change z = 0
  funext x
  have e : z x = -z x := congrFun opp x
  exact show z x = 0 by linarith

lemma rotate_inj (hp : AlgebraicGeneric p) (size : 4 ≤ X.card) (t : ℕ) :
    Function.Injective (rotate X (scalar t p)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u z
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
  funext b
  have eq (j) (hj : j ∈ X) (k) :
      (u b).1 k + p j ⬝ᵥ (GHT.spin (u b).2.1 k) = 0 := by
    have e := congrFun (congrFun (congrFun z j) k) b
    rw [rotate_apply _ _ hj] at e
    simpa only [scalar,Pi.add_apply,Finset.sum_apply,LinearMap.smul_apply,LinearMap.id_apply,
      Pi.smul_apply,smul_eq_mul,skew,Pi.zero_apply,dotProduct] using e
  have sp : GHT.spin (u b).2.1 = 0 := by
    ext k l
    have e := full_span hp size (GHT.spin (u b).2.1 k) (-(u b).1 k)
      (fun j hj => eq_neg_of_add_eq_zero_right (eq j hj k))
    exact congrFun e l
  refine Prod.ext ?_ (Prod.ext (GHT.spin_zero sp) ?_)
  · funext k
    have e := eq i hi k
    rw [sp,show (0 : GHT.Mat) k = 0 from rfl] at e
    simpa using e
  funext j k
  have e := congrFun (congrFun (congrFun z j.val) k) b
  simpa [rotate,mem_compl.mp j.property] using e

lemma rotation_size (sz : X.card = 5) (t : ℕ) :
    finrank ℝ (Parameters X t) + 9 * t = finrank ℝ (Vel n t) := by
  have k := card_compl_add_card X
  rw [Fintype.card_fin,sz] at k
  simp only [Parameters,Vel,Vec,Point,finrank_prod,finrank_pi_fintype,finrank_self,
    Fintype.card_fin,Fintype.card_coe,sum_const,card_univ,smul_eq_mul]
  conv_rhs => rw [← k]
  ring

lemma five_drop (h : Compatible A) (hp : AlgebraicGeneric p) (X : Finset (Fin n)) (sz : X.card = 5) :
    ∀ᶠ s : ℝ in Filter.cofinite, dim (line (scalar t p) A s) (pairs X) + t ≤ t * (pairs X).card := by
  filter_upwards [line_rank (rotate X (scalar t p)) (rotate X A) 0] with s hs
  rw [line_zero,LinearMap.finrank_range_of_inj (rotate_inj hp (by omega : 4 ≤ X.card) t),
    ← rotate_line] at hs
  have inc : LinearMap.range (rotate X (line (scalar t p) A s)) ≤
      null (line (scalar t p) A s) (pairs X) := by
    rintro _ ⟨u,rfl⟩
    exact rotate_null (h.line_scalar p s) u
  have lo := hs.trans (Submodule.finrank_mono inc)
  have d := dim_null (line (scalar t p) A s) (pairs X)
  have k := rotation_size sz t
  have c := pairs_twice X
  rw [sz] at c
  rw [show (pairs X).card = 10 by omega]
  omega

end Rigidity.E3.Block
