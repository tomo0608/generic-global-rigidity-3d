import Rigidity.Euclidean3.Cancellation.SignedBasis
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Signed
variable {n : ℕ} {G : Graph n} {V W U : Finset (Fin n)} {p : Config n 3}
  {M : StressMatrix n} {ι : Type} [Fintype ι]


open GHT
variable {B : Pairs n}

lemma supported_zero (hp : AlgebraicGeneric p) (b : Basis G V B) (s : Stress G V p M)
    (zero : ∀ e : Extra G V B, M e.val.1 e.val.2 = 0) : M = 0 := by
  have bs : B ⊆ pairs V := Subset.trans b.sub (filter_subset _ _)
  have sub (i j) (l : i < j) (nz : M i j ≠ 0) : (i,j) ∈ B := by
    obtain ⟨a,d,e⟩ := s.support i j nz
    by_contra out
    have inc : (i,j) ∈ edges G V := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a,d⟩,l⟩,e.resolve_left l.ne⟩
    exact nz (zero ⟨(i,j),mem_sdiff.mpr ⟨inc,out⟩⟩)
  have t : Stress (graphOf B) V p M := by
    refine ⟨s.symm,fun i j nz => ?_,s.constant,s.coordinate⟩
    obtain ⟨a,d,_⟩ := s.support _ _ nz
    refine ⟨a,d,or_iff_not_imp_left.mpr fun ne => (SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,?_⟩⟩
    rcases lt_or_gt_of_ne ne with l|l
    · exact .inl (sub _ _ l nz)
    exact .inr (sub _ _ l (by rwa [s.symm.apply]))
  have upper (i j) (l : i < j) : M i j = 0 := by
    by_contra nz
    have m := sub _ _ l nz
    have k := rank_drop (graphOf B) V (i,j) (by rwa [Flat.graph_edges bs])
    rw [t.rank_remove hp nz l.ne,Flat.graph_edges bs,sdiff_singleton_eq_erase] at k
    have h := rank_bound (Subset.trans (erase_subset (i,j) B) bs)
    rw [k,card_erase_of_mem m] at h
    have d := b.ind
    unfold euclideanRank at d
    have r := card_pos.mpr (show B.Nonempty from ⟨_,m⟩)
    omega
  have off (i j) (ne : i ≠ j) : M i j = 0 := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact upper i j l
    rw [s.symm.apply,upper j i l]
  ext i j
  by_cases h : i = j
  · subst j
    have z : ∑ j, M i j = 0 := by simpa [mulVec,dotProduct] using congrFun s.constant i
    rwa [sum_eq_single i (fun j _ e => off _ _ e.symm) (by simp)] at z
  exact off i j h

lemma Normal.spans (hp : AlgebraicGeneric p) (b : Basis G V B)
    {D : Extra G V B → StressMatrix n} (h : Normal G V B p D) : Spans G V p D := by
  refine ⟨fun i => (h i).1,fun N s => ?_⟩
  let c : Extra G V B → ℝ := fun e => -N e.val.1 e.val.2
  let T := LinearMap.ker ((stressSystem G V).map (Four.evaluate p)).mulVecLin
  let r := entries N - ∑ e, c e • entries (D e)
  have mr : r ∈ T := T.sub_mem ((stress_system_iff _).mpr s)
    (T.sum_mem (fun i _ => T.smul_mem _ ((stress_system_iff _).mpr (h i).1)))
  have z : asMatrix r = 0 := by
    apply supported_zero hp b ((stress_system_iff _).mp mr)
    intro e
    have fit (a : Extra G V B) : D a e.val.1 e.val.2 = -(if e = a then 1 else 0) :=
      by simpa using congrArg Neg.neg ((h a).2 e)
    simp [asMatrix,r,entries,Finset.sum_apply,fit,c]
  refine ⟨c,fun i j => ?_⟩
  have k : r (i,j) = 0 := congrArg (fun A : StressMatrix n => A i j) z
  simpa [r,entries,Finset.sum_apply,sub_eq_zero] using k

end Rigidity.E3.Signed
