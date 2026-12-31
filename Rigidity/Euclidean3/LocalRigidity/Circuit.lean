module

public import Rigidity.Euclidean3.LocalRigidity.RankAxioms
public import Rigidity.Euclidean3.Geometry.Bipartite

@[expose] public section

/-! Every five-point clique is a circuit of the actual squared-distance
differential. Dependence uses an affine dependence on five points; a free
vertex incident with at most three edges gives the converse. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V X : Finset (Fin n)} {F : Pairs n} {p u : Config n 3}

lemma five_dependence (p : Config n 3) (size : X.card = 5) :
    ∃ c : X → ℝ, (∑ i, c i) = 0 ∧ (∀ k : Fin 3, ∑ i : X, c i * p i k = 0) ∧
      ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 := by
  have dep : ¬ LinearIndependent ℝ (fun i : X => homCoord (p i)) := by
    intro lin
    have h := lin.fintype_card_le_finrank
    simp [Module.finrank_pi,size] at h
  obtain ⟨c,eq,i,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
  have h := congrFun eq none
  simp [Finset.sum_apply,homCoord] at h
  refine ⟨c,h,fun k => ?_,i,?_⟩
  · simpa [Finset.sum_apply,homCoord] using congrFun eq (some k)
  classical
  by_contra bad
  push_neg at bad
  rw [sum_eq_single i (fun j _ ne => bad j ne.symm nz) (by simp)] at h
  contradiction

lemma dependence_identity (p u : Config n 3) (c : X → ℝ)
    (hc : ∑ i, c i = 0) (hp : ∀ k : Fin 3, ∑ i : X, c i * p i k = 0) :
    ∑ i : X, ∑ j : X, c i * c j * vel p u i j = 0 := by
  let f (i j : X) := c i * c j * ((p i - p j) ⬝ᵥ u i)
  have z (i : X) : ∑ j, f i j = 0 := by
    simp only [f,dotProduct,Pi.sub_apply,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    simp_rw [show ∀ j : X, c i * c j * ((p i k - p j k) * u i k) =
      (c i * p i k * u i k) * c j - (c i * u i k) * (c j * p j k) by intros; ring]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hc,hp]
    ring
  have e (i j : X) : c i * c j * vel p u i j = f i j + f j i := by
    unfold vel f
    rw [dotProduct_sub,← neg_sub (p i) (p j),neg_dotProduct]
    ring
  simp_rw [e,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  simp only [z,sum_const_zero,add_zero]

lemma rank_full_surj (hp : AlgebraicGeneric p) (fs : F ⊆ pairs V)
    (full : euclideanRank V F = F.card) :
    Function.Surjective (rowMap (restrict (graphOf F) V) 2 p) := by
  rw [euclideanRank,rank_at_generic hp,rowRank] at full
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [full,Module.finrank_pi,← Fintype.card_coe F]
  exact Fintype.card_congr
    { toFun := asEdge fs
      invFun := fun e => ⟨e.val,edge_of_pairs fs e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma k5_dependent (xs : X ⊆ V) (size : X.card = 5) :
    euclideanRank V (pairs X) < (pairs X).card := by
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨c,hc,pc,a,b,ne,ca,cb⟩ := five_dependence p size
  apply lt_of_le_of_ne (rank_bound (pairs_mono xs))
  intro full
  let t (i j : Fin n) : ℝ :=
    (if i = a.val ∧ j = b.val then 1 else 0) + (if j = a.val ∧ i = b.val then 1 else 0)
  obtain ⟨u,hu⟩ := rank_full_surj hp (pairs_mono xs) full (fun e => t e.val.1 e.val.2)
  have ordered (i j : X) (lt : i.val < j.val) : vel p u i j = t i j := by
    let e : ↥(pairs X) := ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨i.property,j.property⟩,lt⟩⟩
    exact (eval_row (asEdge (pairs_mono xs) e) p u).symm.trans (congrFun hu _)
  have val (i j : X) : vel p u i j = t i j := by
    rcases lt_trichotomy i.val j.val with l | eq | l
    · exact ordered i j l
    · obtain rfl := Subtype.ext eq
      have no : ¬ (i.val = a.val ∧ i.val = b.val) :=
        fun e => ne (Subtype.ext (e.1.symm.trans e.2))
      simp [vel,t,show ¬ (i = a ∧ i = b) from fun h => ne (h.1.symm.trans h.2)]
    rw [vel_comm,ordered j i l]
    exact add_comm _ _
  have h := dependence_identity p u c hc pc
  simp only [val,t,← Subtype.ext_iff,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
    ite_and] at h
  simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true] at h
  have : c a * c b = 0 := by linarith
  exact mul_ne_zero ca cb this


def Touch (F : Pairs n) (i j : Fin n) : Prop := (i,j) ∈ F ∨ (j,i) ∈ F

lemma hole (sub : F ⊂ pairs X) (nonempty : F.Nonempty) :
    ∃ v ∈ X, ∃ w ∈ X, ∃ z ∈ X, v ≠ z ∧ Touch F v w ∧ ¬ Touch F v z := by
  obtain ⟨⟨a,b⟩,ab,out⟩ := exists_of_ssubset sub
  obtain ⟨mem,lt⟩ := mem_filter.mp ab
  obtain ⟨ha,hb⟩ := mem_product.mp mem
  have no : ¬ Touch F a b := by
    rintro (m | m)
    · exact out m
    exact not_lt_of_ge lt.le (mem_filter.mp (sub.1 m)).2
  by_cases h : ∃ i ∈ X, Touch F a i
  · obtain ⟨i,hi,e⟩ := h
    exact ⟨a,ha,i,hi,b,hb,lt.ne,e,no⟩
  obtain ⟨⟨i,j⟩,ij⟩ := nonempty
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp (sub.1 ij)).1
  have ne : i ≠ a := by
    rintro rfl
    exact h ⟨j,hj,.inl ij⟩
  exact ⟨i,hi,j,hj,a,ha,ne,.inl ij,fun e => h ⟨i,hi,Or.symm e⟩⟩

lemma star_velocity (hp : AlgebraicGeneric p) {v w z : Fin n} (size : X.card = 5)
    (hv : v ∈ X) (hz : z ∈ X) (ne : v ≠ z) :
    ∃ u : Config n 3, (∀ i j, i ≠ v → j ≠ v → vel p u i j = 0) ∧
      ∀ i ∈ X, i ≠ v → i ≠ z → vel p u v i = if i = w then 1 else 0 := by
  let Y := (X.erase v).erase z
  have card : Y.card = 3 := by
    rw [show Y = (X.erase v).erase z from rfl,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hz⟩),
      card_erase_of_mem hv,size]
  let e := (equivFinOfCardEq card).symm
  let f : Fin 3 → Fin n := fun i => (e i).val
  have away (i) : f i ≠ v := (mem_erase.mp (mem_erase.mp (e i).property).2).1
  have unit := frame_unit hp v f (fun _ _ h => e.injective (Subtype.ext h)) away
  obtain ⟨x,eq⟩ := mulVec_surjective_iff_isUnit.mpr unit (fun i => if f i = w then -1 else 0)
  refine ⟨fun i => if i = v then x else 0,?_,?_⟩
  · intro i j hi hj
    simp [vel,hi,hj]
  intro i hi iv iz
  obtain ⟨k,hk⟩ := e.surjective ⟨i,mem_erase.mpr ⟨iz,mem_erase.mpr ⟨iv,hi⟩⟩⟩
  have a : f k = i := congrArg Subtype.val hk
  have h : (p (f k) - p v) ⬝ᵥ x = if f k = w then -1 else 0 := congrFun eq k
  rw [a] at h
  unfold vel
  simp only [iv,↓reduceIte,sub_zero]
  rw [← neg_sub (p i) (p v),neg_dotProduct,h]
  split <;> norm_num

lemma k5_independent (xs : X ⊆ V) (size : X.card = 5)
    (sub : F ⊂ pairs X) : euclideanRank V F = F.card := by
  obtain ⟨p,hp⟩ := generic_exists n
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have fs := Subset.trans sub.1 (pairs_mono xs)
    refine le_antisymm (rank_bound fs) ?_
    by_cases emp : F = ∅
    · simp [emp]
    obtain ⟨v,hv,w,_,z,hz,ne,t,nt⟩ := hole sub (nonempty_iff_ne_empty.mpr emp)
    obtain ⟨u,zero,star⟩ := star_velocity (w := w) hp size hv hz ne
    obtain ⟨e,he,ends⟩ : ∃ e ∈ F, e = (v,w) ∨ e = (w,v) := by
      rcases t with a | b
      · exact ⟨_,a,.inl rfl⟩
      exact ⟨_,b,.inr rfl⟩
    have ew : w ∈ X ∧ w ≠ v ∧ w ≠ z := by
      obtain ⟨mem,lt⟩ := mem_filter.mp (sub.1 he)
      have wz : w ≠ z := fun eq => nt (eq ▸ t)
      rcases ends with rfl | rfl
      · exact ⟨(mem_product.mp mem).2,lt.ne.symm,wz⟩
      exact ⟨(mem_product.mp mem).1,lt.ne,wz⟩
    have nz : u ∉ flex V p F := by
      intro h
      have m := (mem_flex fs).mp h _ he
      have s := star w ew.1 ew.2.1 ew.2.2
      rw [if_pos rfl] at s
      rcases ends with rfl | rfl
      · exact one_ne_zero (s.symm.trans m)
      exact one_ne_zero (s.symm.trans ((vel_comm _ _ _ _).trans m))
    have rest : u ∈ flex V p (F.erase e) := by
      apply (mem_flex (Subset.trans (erase_subset _ _) fs)).mpr
      rintro ⟨a,b⟩ mem
      obtain ⟨different,ab⟩ := mem_erase.mp mem
      obtain ⟨m,lt⟩ := mem_filter.mp (sub.1 ab)
      obtain ⟨ha,hb⟩ := mem_product.mp m
      have el := (mem_filter.mp (sub.1 he)).2
      change a < b at lt
      change vel p u a b = 0
      by_cases av : a = v
      · subst a
        have bz : b ≠ z := by rintro rfl; exact nt (.inl ab)
        have bw : b ≠ w := by
          rintro rfl
          rcases ends with rfl | rfl
          · exact different rfl
          exact not_lt_of_ge lt.le el
        rw [star b hb lt.ne.symm bz,if_neg bw]
      by_cases bv : b = v
      · subst b
        have az : a ≠ z := by rintro rfl; exact nt (.inr ab)
        have aw : a ≠ w := by
          rintro rfl
          rcases ends with rfl | rfl
          · exact not_lt_of_ge lt.le el
          exact different rfl
        rw [vel_comm,star a ha av az,if_neg aw]
      exact zero a b av bv
    have inc := rank_strict hp (erase_subset _ _) fs rest nz
    rw [ih _ (erase_ssubset he) ⟨Subset.trans (erase_subset _ _) sub.1,fun rev => sub.2 (Subset.trans rev (erase_subset _ _))⟩,card_erase_of_mem he] at inc
    omega

theorem euclidean_matroid (V : Finset (Fin n)) : K5Matroid V (euclideanRank V) := by
  refine ⟨fun _ => rank_bound,fun _ _ => rank_inc,fun _ fs _ ds => rank_submod fs ds,?_⟩
  intro X xs size
  refine ⟨?_,fun _ => k5_independent xs size⟩
  have h := k5_dependent xs size
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  have lo := rank_inc (erase_subset e (pairs X)) (pairs_mono xs)
  rw [k5_independent xs size (erase_ssubset he),card_erase_of_mem he] at lo
  omega

theorem local_cover_bound : LocalCoverBound := local_bound_of_circuits euclidean_matroid
theorem survey48 (hend : Source.hendrickson) : Source.survey48 :=
  survey48_of_hendrickson hend local_cover_bound

theorem jt12_forward (fs : F ⊆ pairs V) (ind : euclideanRank V F = F.card) :
    SequenceTest V F := sequence_necessary (euclidean_matroid V) fs ind

end Rigidity.E3
