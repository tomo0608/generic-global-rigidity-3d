import Rigidity.Euclidean3.Complexity.LinearAlgebra.Cyclic
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {G : Graph n} {V W : Finset (Fin n)}
  {F D : Pairs n} {r : PairRank n}


/-- A rank function in which a single edge carries at most t dimensions.
On a five-clique there is a loss of t dimensions and any proper set of
rows has full rank. Divisibility of general ranks by t is not assumed. -/
structure Scaled (V : Finset (Fin n)) (r : PairRank n) (t : ℕ) : Prop where
  bound : ∀ F ⊆ pairs V, r F ≤ t * F.card
  mono : ∀ F D, F ⊆ D → D ⊆ pairs V → r F ≤ r D
  submod : ∀ F ⊆ pairs V, ∀ D ⊆ pairs V, r (F ∪ D) + r (F ∩ D) ≤ r F + r D
  circuit : ∀ X ⊆ V, X.card = 5 → r (pairs X) + t ≤ t * (pairs X).card ∧
    ∀ F, F ⊂ pairs X → t * F.card ≤ r F

lemma Scaled.step (m : Scaled V r t) (ds : D ⊆ pairs V) (sub : F ⊆ D) :
    r D ≤ r F + t * (D \ F).card := by
  have h := m.submod _ (Subset.trans sub ds) _ (Subset.trans (sdiff_subset (t := F)) ds)
  rw [union_sdiff_of_subset sub] at h
  have u := m.bound (D \ F) (Subset.trans sdiff_subset ds)
  omega

lemma Scaled.sequence (m : Scaled V r t) {L : Blocks n} (h : ProperSequence V L) :
    covered L ⊆ pairs V ∧ r (covered L) + t * L.length ≤ t * (covered L).card := by
  induction L using List.reverseRecOn with
  | nil =>
    simp only [covered,List.toFinset_nil,biUnion_empty,List.length_nil,mul_zero,add_zero]
    exact ⟨empty_subset _,m.bound _ (empty_subset _)⟩
  | append_singleton A X ih =>
    obtain ⟨sub,le⟩ := ih (proper_prefix h)
    obtain ⟨xs,xc,new⟩ := h A X [] rfl
    have less : covered A ∩ pairs X ⊂ pairs X :=
      ⟨inter_subset_right,fun he => new (Subset.trans he inter_subset_left)⟩
    obtain ⟨dep,indep⟩ := m.circuit X xs xc
    have lo := indep _ less
    have sm := m.submod _ sub _ (pairs_mono xs)
    have eq := congrArg (fun k => t*k) (card_union_add_card_inter (covered A) (pairs X))
    dsimp only at eq
    rw [mul_add,mul_add] at eq
    rw [covered_snoc,List.length_append,List.length_singleton,mul_add,mul_one]
    exact ⟨union_subset sub (pairs_mono xs),by omega⟩

/-- Maximality for arbitrary block sizes via the exact shell of the closure. -/
theorem Scaled.upper (m : Scaled V r t) (flat : FlatFormula V (euclideanRank V))
    (fs : F ⊆ pairs V) : r F ≤ t * euclideanRank V F := by
  let C := RankClosure V (euclideanRank V) F
  have em := euclidean_matroid V
  have cs : C ⊆ pairs V := filter_subset _ _
  obtain ⟨A,sh,_,eq⟩ := flat C cs (em.closure_flat fs)
  have rankC : euclideanRank V C = euclideanRank V F := em.closure_rank fs
  rw [rankC] at eq
  have sh3 : Shell V 3 A := ⟨sh.size,sh.overlap.imp (fun h => le_trans h (by decide)),sh.order⟩
  obtain ⟨L,prop,cov,len⟩ := shell_sequence sh3
  obtain ⟨ps,seq⟩ := m.sequence prop
  rw [cov] at ps seq
  have us := union_subset cs ps
  have lo := m.mono _ _ (Subset.trans (em.closure_sub fs) (subset_union_left (s₂ := covered A))) us
  change r F ≤ r (C ∪ covered A) at lo
  have hi := m.step us subset_union_right
  have d : (C ∪ covered A) \ covered A = C \ covered A := by ext; simp; tauto
  rw [d] at hi
  have exactSize : euclideanRank V F + L.length = (C \ covered A).card + (covered A).card := by omega
  have total := congrArg (fun k => t*k) exactSize
  dsimp only at total
  rw [mul_add,mul_add] at total
  omega

end Rigidity.E3.Block
