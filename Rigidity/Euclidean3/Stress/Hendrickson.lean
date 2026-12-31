module

public import Rigidity.Euclidean3.Elimination.Connectivity
public import Rigidity.Euclidean3.LocalRigidity.Circuit

@[expose] public section

/-! Derive Hendrickson's redundant rigidity conclusion from two independent
stress results. If one stress uses an edge it supplies a row dependence.
Otherwise a maximum-rank stress survives after deletion. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p u : Config n 3}
  {M : StressMatrix n} {a b : Fin n}

lemma Stress.virtual_work (s : Stress G V p M) (u : Config n 3) :
    ∑ i, ∑ j, M i j * vel p u i j = 0 := by
  let f (i j) := M i j * ((p i - p j) ⬝ᵥ u i)
  have z (i) : ∑ j, f i j = 0 := by
    have c : ∑ j, M i j = 0 := by simpa [mulVec,dotProduct] using congrFun s.constant i
    have pc (k) : ∑ j, M i j * p j k = 0 := congrFun (s.coordinate k) i
    simp only [f,dotProduct,Pi.sub_apply,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    simp_rw [show ∀ j, M i j * ((p i k - p j k) * u i k) =
      (p i k * u i k) * M i j - u i k * (M i j * p j k) by intros; ring]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,c,pc]
    ring
  have e (i j) : M i j * vel p u i j = f i j + f j i := by
    unfold vel f
    rw [dotProduct_sub,← neg_sub (p i) (p j),neg_dotProduct,s.symm.apply j i]
    ring
  simp_rw [e,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  simp only [z,sum_const_zero,add_zero]

lemma Stress.remove (s : Stress G V p M) (zero : M a b = 0) :
    Stress (dropEdge G a b) V p M := by
  refine ⟨s.symm,?_,s.constant,s.coordinate⟩
  intro i j ne
  obtain ⟨hi,hj,e⟩ := s.support _ _ ne
  refine ⟨hi,hj,e.imp_right fun adj => SimpleGraph.deleteEdges_adj.mpr ⟨adj,?_⟩⟩
  intro he
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ne zero
  exact ne ((s.symm.apply _ _).trans zero)

lemma Stress.force_edge (s : Stress G V p M) (nonzero : M a b ≠ 0) (ne : a ≠ b)
    (h : ∀ i ∈ V, ∀ j ∈ V, (dropEdge G a b).Adj i j → vel p u i j = 0) :
    vel p u a b = 0 := by
  have term (i j) : M i j * vel p u i j =
      (if i = a then if j = b then M a b * vel p u a b else 0 else 0) +
      (if i = b then if j = a then M a b * vel p u a b else 0 else 0) := by
    by_cases he : s(i,j) = s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [ne]
      simp only [↓reduceIte,if_neg ne,if_neg ne.symm,zero_add,add_zero]
      rw [s.symm.apply,vel_comm]
    have z : M i j * vel p u i j = 0 := by
      by_cases m : M i j = 0
      · simp [m]
      obtain ⟨hi,hj,rfl | adj⟩ := s.support _ _ m
      · simp [vel]
      rw [h i hi j hj (SimpleGraph.deleteEdges_adj.mpr ⟨adj,fun eq => he eq⟩),mul_zero]
    rw [z]
    split_ifs <;> first | exact (zero_add _).symm | exact (he (Sym2.eq_iff.mpr (by tauto))).elim
  have hw := s.virtual_work u
  conv at hw => lhs; arg 2; ext i; arg 2; ext j; rw [term]
  simp only [sum_add_distrib,sum_ite_irrel,sum_ite_eq',mem_univ,if_true,sum_const_zero] at hw
  exact (mul_eq_zero.mp (show M a b * vel p u a b = 0 by linarith)).resolve_left nonzero

theorem Stress.rank_remove (s : Stress G V p M) (hp : AlgebraicGeneric p)
    (nonzero : M a b ≠ 0) (ne : a ≠ b) : rank (dropEdge G a b) V = rank G V := by
  rw [rank_at_generic hp,rank_at_generic hp]
  refine le_antisymm (rank_mono fun i j e =>
    ⟨e.1,e.2.1,(SimpleGraph.deleteEdges_adj.mp e.2.2).1⟩) (rank_mono_spans ?_)
  intro u hu e
  have h (i) (hi : i ∈ V) (j) (hj : j ∈ V) (edge : (dropEdge G a b).Adj i j) :
      vel p u i j = 0 := by
    have ordered (x) (hx : x ∈ V) (y) (hy : y ∈ V)
        (lt : x < y) (adj : (dropEdge G a b).Adj x y) : vel p u x y = 0 := by
      let t : Edge (restrict (dropEdge G a b) V) := ⟨(x,y),lt,hx,hy,adj⟩
      exact (eval_row t p u).symm.trans (hu t)
    rcases lt_or_gt_of_ne edge.ne with lt | lt
    · exact ordered _ hi _ hj lt edge
    exact (vel_comm _ _ _ _).trans (ordered _ hj _ hi lt edge.symm)
  apply (eval_row e p u).trans
  obtain ⟨i,j,adj⟩ := e.property.2
  by_cases he : s(e.val.1,e.val.2) = s(a,b)
  · have z := s.force_edge nonzero ne h
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact z
    exact (vel_comm _ _ _ _).trans z
  exact h _ i _ j (SimpleGraph.deleteEdges_adj.mpr ⟨adj,fun eq => he eq⟩)

theorem GGR.rigid_of_cgt (hg : GGR G V) (cgt : Source.cgt210) (size : 5 ≤ V.card) :
    Rigid G V := by
  obtain ⟨U,ho,ne,h⟩ := cgt G V size hg
  obtain ⟨p,hp,mem⟩ := (Four.dense_algebraic n 3).exists_mem_open ho ne
  exact ⟨by omega,(rank_at_generic hp G V).trans (h p mem).1⟩

theorem hendrickson (cgt : Source.cgt210) (ght : Source.ghtRank) : Source.hendrickson := by
  intro n G V size hg
  have rg := hg.rigid_of_cgt cgt size
  refine ⟨hg.connected size,rg,?_⟩
  intro a _ b _ adj
  obtain ⟨p,hp,M,hs,_,r⟩ := generic_psd cgt size hg
  by_cases hz : M a b = 0
  · have gd := (ght (dropEdge G a b) V size p hp).mpr ⟨M,hs.remove hz,r⟩
    exact gd.rigid_of_cgt cgt size
  exact ⟨rg.1,(hs.rank_remove hp hz adj.ne).trans rg.2⟩

end Rigidity.E3
