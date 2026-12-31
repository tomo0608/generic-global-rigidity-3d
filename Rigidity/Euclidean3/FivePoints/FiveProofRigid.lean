module

public import Rigidity.Euclidean3.FivePoints.FiveProofOutside

@[expose] public section

/-! In a minimal counterexample the value on one moving pair determines
the motion on all active labels modulo skew transformations. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V B : Finset (Fin n)} {p q r : Config n 4}
  {v i j w : Fin n} {A : Mat4}

lemma trivial_of_fixed (hp : AlgebraicGeneric p) (big : 4 ≤ V.card) (vertex : VertexMotion p q)
    (fix : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → sigma p q i j = 0) : TrivialOn V p q := by
  have all (i) (hi : i ∈ V) (j) (hj : j ∈ V) : sigma p q i j = 0 := by
    by_cases e : i = j
    · subst j; simp [sigma,vertex i]
    exact fix i hi j hj e
  obtain ⟨B,bs,sz⟩ := exists_subset_card_eq big
  obtain ⟨L,f⟩ := interpolation hp sz
  refine fixed_trivial hp big ⟨-(L q)ᵀ,?_⟩ all
  intro i hi
  rw [neg_mulVec]
  exact opposite hp sz.ge (f q) (fun j hj => all i hi j (bs hj))

lemma Minimal.unimotion (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q) (mr : Motion (restrict G V) p r) :
    ∃ t : ℝ, TrivialOn V p (r - t • q) := by
  have s := c.size
  have big : 5 ≤ V.card := s.ge.trans (card_le_card c.sub)
  obtain ⟨i,hi,j,hj,ne,act⟩ : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ sigma p q i j ≠ 0 := by
    by_contra! h
    exact nt (trivial_of_fixed hp (by omega : 4 ≤ S.card) m.1 h)
  have vi := c.sub hi
  have vj := c.sub hj
  have ncl : ¬ Closed G V i j := by
    obtain ⟨x,hx⟩ := generic_exists n
    exact fun k => act ((fixed_iff_closed hp ne).mpr (closed_lift hx k) _ m)
  let H := addPair G i j
  have full : rank H V = euclideanRank V (pairs V) := by
    have bound := rank_inc (show edges H V ⊆ pairs V from filter_subset _ _) (Subset.refl _)
    have l : edges G V ⊆ edges H V := by rw [edges_insert vi vj ne]; exact subset_insert _ _
    have k := rank_inc l (show edges H V ⊆ pairs V from filter_subset _ _)
    rw [euclideanRank_edges,euclideanRank_edges] at k
    rw [euclideanRank_edges] at bound
    have out : rank H V ≠ rank G V := fun e => ncl ⟨ne,vi,vj,e⟩
    have z := clique_rank big (Subset.refl V) (by omega)
    have a := c.ind
    have b := c.count
    omega
  let t := sigma p r i j / sigma p q i j
  have b := motion_sub m mr t
  have e : sigma p (r - t • q) i j = 0 := by
    have k : t * sigma p q i j = sigma p r i j := div_mul_cancel₀ _ act
    simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul] at k ⊢
    linarith
  have mh : Motion (restrict H V) p (r - t • q) := by
    have h := motion_addPair b e
    refine ⟨h.1,fun a b z => h.2 a b ?_⟩
    exact z.2.2.imp (fun g => ⟨z.1,z.2.1,g⟩) id
  refine ⟨t,trivial_of_fixed hp (by omega : 4 ≤ V.card) b.1 ?_⟩
  intro a va b vb diff
  have cl : Closed H V a b := by
    have sub : edges H V ⊆ edges (addPair H a b) V := by
      rw [edges_insert va vb diff]; exact subset_insert _ _
    have inc := rank_inc sub (show edges (addPair H a b) V ⊆ pairs V from filter_subset _ _)
    have le := rank_inc (show edges (addPair H a b) V ⊆ pairs V from filter_subset _ _) (Subset.refl _)
    rw [euclideanRank_edges,euclideanRank_edges] at inc
    rw [euclideanRank_edges,← full] at le
    exact ⟨diff,va,vb,le_antisymm le inc⟩
  obtain ⟨x,hx⟩ := generic_exists n
  exact (fixed_iff_closed hp diff).mpr (closed_lift hx cl) _ mh

lemma Minimal.spread (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (bs : B ⊆ V) (tr : TrivialOn B p q) (mr : Motion (restrict G V) p r) : TrivialOn B p r := by
  obtain ⟨t,K,sk,f⟩ := c.unimotion hp m nt mr
  obtain ⟨M,u,g⟩ := tr
  refine ⟨K + t • M,by rw [transpose_add,transpose_smul,sk,u,smul_neg,neg_add],?_⟩
  intro i hi
  have e := f _ (bs hi)
  rw [Pi.sub_apply,Pi.smul_apply,g _ hi] at e
  rw [add_mulVec,smul_mulVec,← e,sub_add_cancel]

lemma Minimal.neighbour_nontrivial (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (hv : v ∈ V) (out : v ∉ S) (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (bs : nbr G V v ⊆ B) (bv : B ⊆ V.erase v) (big : 4 ≤ B.card) : ¬ TrivialOn B p q := by
  intro tr
  let H := G ⊔ SimpleGraph.fromRel (fun i j => i ∈ B ∧ j ∈ B)
  have incl (r) (mr : Motion (restrict G V) p r) : Motion (restrict H (V.erase v)) p r := by
    obtain ⟨M,sk,f⟩ := c.spread hp m nt (Subset.trans bv (erase_subset _ _)) tr mr
    refine ⟨mr.1,?_⟩
    intro i j e
    rcases e.2.2 with h|h
    · exact (restrict_motion mr v).2 i j ⟨e.1,e.2.1,h⟩
    have ij : i ∈ B ∧ j ∈ B := ((SimpleGraph.fromRel_adj _ _ _).mp h).2.elim id And.symm
    rw [sigma,f i ij.1,f j ij.2]
    exact skew_pair sk _ _
  obtain ⟨r,mr,bad⟩ := c.deleted hp hv out incl
  obtain ⟨M,sk,f⟩ := trivial_of_fixed hp big mr.1
    (fun i hi j hj ne => mr.2 i j ⟨bv hi,bv hj,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨ne,.inl ⟨hi,hj⟩⟩)⟩)
  have a : Motion (restrict G (V.erase v)) p r :=
    ⟨mr.1,fun i j e => mr.2 i j ⟨e.1,e.2.1,.inl e.2.2⟩⟩
  exact bad (affine_restore out (c.aff.1 _ (extend a bs f (skew_diag sk _))))

end Rigidity.E3.FiveProof
