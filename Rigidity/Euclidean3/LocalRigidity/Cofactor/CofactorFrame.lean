module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorAxioms

@[expose] public section

/-! At a generic planar placement any three distinct spokes at a vertex
give a basis of the cofactor row space there. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V X : Finset (Fin n)} {p : Config n 2} {F : Pairs n}

def frame (o : Fin n) (f : Fin 3 → Fin n) (p : Config n 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k => cofactorRow (p o - p (f i)) k

lemma frame_unit (hp : AlgebraicGeneric p) (o : Fin n) (f : Fin 3 → Fin n)
    (inj : Function.Injective f) (away : ∀ k, f k ≠ o) : IsUnit (frame o f p) := by
  let A : Matrix (Fin 3) (Fin 3) (Four.Poly n 2) := Matrix.of fun i k => symbol o (f i) k
  have eval (x : Config n 2) : Four.evaluate x A.det = (frame o f x).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i k
    simp [A,symbol_eval,frame]
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← eval,Four.eval_ne hp]
  let z : Fin 3 → Point 2 := ![![1,0],![1,1],![0,1]]
  let x : Config n 2 := Function.extend f z 0
  have xo : x o = 0 := Function.extend_apply' _ _ _ (by rintro ⟨i,h⟩; exact away i h)
  have xf (i) : x (f i) = z i := inj.extend_apply _ _ _
  intro hz
  have h := eval x
  rw [hz,map_zero,Matrix.det_fin_three] at h
  simp only [frame,of_apply,xo,xf] at h
  have last (a : Point 2) : cofactorRow a 2 = a 1 ^ 2 := rfl
  have third : z 2 = ![0,1] := rfl
  rw [third] at h
  simp only [last] at h
  norm_num [cofactorRow,z] at h

lemma star_velocity (hp : AlgebraicGeneric p) {v w z : Fin n} (size : X.card = 5)
    (hv : v ∈ X) (hz : z ∈ X) (ne : v ≠ z) :
    ∃ u : Config n 3, (∀ i j, i ≠ v → j ≠ v → rate p u i j = 0) ∧
      ∀ i ∈ X, i ≠ v → i ≠ z → rate p u v i = if i = w then 1 else 0 := by
  let Y := (X.erase v).erase z
  have card : Y.card = 3 := by
    rw [show Y = _ from rfl,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hz⟩),
      card_erase_of_mem hv,size]
  let e := (equivFinOfCardEq card).symm
  let f : Fin 3 → Fin n := fun i => (e i).val
  have away (i) : f i ≠ v := (mem_erase.mp (mem_erase.mp (e i).property).2).1
  have unit := frame_unit hp v f (fun _ _ h => e.injective (Subtype.ext h)) away
  obtain ⟨x,eq⟩ := mulVec_surjective_iff_isUnit.mpr unit (fun i => if f i = w then 1 else 0)
  refine ⟨fun i => if i = v then x else 0,?_,?_⟩
  · intro i j hi hj
    simp [rate,hi,hj]
  intro i hi iv iz
  obtain ⟨k,hk⟩ := e.surjective ⟨i,mem_erase.mpr ⟨iz,mem_erase.mpr ⟨iv,hi⟩⟩⟩
  have a : f k = i := congrArg Subtype.val hk
  have h : cofactorRow (p v - p (f k)) ⬝ᵥ x = if f k = w then 1 else 0 := congrFun eq k
  rw [a] at h
  simpa [rate,iv] using h

lemma k5_independent (xs : X ⊆ V) (size : X.card = 5)
    (sub : F ⊂ pairs X) : cofactorRank F = F.card := by
  obtain ⟨p,hp⟩ := generic n
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have fs := Subset.trans sub.1 (pairs_mono xs)
    refine le_antisymm (rank_bound F) ?_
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
    have nz : u ∉ flex p F := by
      intro h
      have m := (mem_flex fs).mp h _ he
      have s := star w ew.1 ew.2.1 ew.2.2
      rw [if_pos rfl] at s
      rcases ends with rfl | rfl
      · exact one_ne_zero (s.symm.trans m)
      change rate p u w v = 0 at m
      rw [rate_flip,s] at m
      norm_num at m
    have rest : u ∈ flex p (F.erase e) := by
      apply (mem_flex (Subset.trans (erase_subset _ _) fs)).mpr
      rintro ⟨a,b⟩ mem
      obtain ⟨different,ab⟩ := mem_erase.mp mem
      obtain ⟨m,lt⟩ := mem_filter.mp (sub.1 ab)
      obtain ⟨ha,hb⟩ := mem_product.mp m
      have el := (mem_filter.mp (sub.1 he)).2
      change a < b at lt
      change rate p u a b = 0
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
        rw [rate_flip,star a ha av az,if_neg aw,neg_zero]
      exact zero a b av bv
    have inc := rank_strict hp (erase_subset _ _) fs rest nz
    rw [ih _ (erase_ssubset he) ⟨Subset.trans (erase_subset _ _) sub.1,fun rev => sub.2 (Subset.trans rev (erase_subset _ _))⟩,card_erase_of_mem he] at inc
    omega

end Rigidity.E3.Cofactor
