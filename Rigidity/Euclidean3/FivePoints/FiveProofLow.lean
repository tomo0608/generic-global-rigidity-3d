module

public import Rigidity.Euclidean3.FivePoints.FiveProofSkew

@[expose] public section

/-! Low pencil rank would leave too many quadrics vanishing on the two
four-sets and the two unremoved neighbours. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof.Cluster
variable {n : ℕ} {G : Graph n} {S V U : Finset (Fin n)} {p q r : Config n 4}
  {i j w : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}

def atLabel (G : Graph n) (V U : Finset (Fin n)) (p : Config n 4) (w : Fin n)
    (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) (i a : Fin n) :=
  pencil G V U p w L i (p a)

variable (c : Cluster G V S U p w L)
include c

lemma old_agree (hj : j ∈ U)
    (h : ∀ a ∈ (nbr G V j).erase w, L j q *ᵥ p a = L i q *ᵥ p a) :
    L j q = L i q := by
  have t := c.stars j hj
  apply fits_eq t.hp t.four.ge (t.fit q)
  intro a ha
  rw [t.fit q a ha,h a ha]

lemma distinct (jt : Source.jt44) (hi : i ∈ U) :
    ∃ j ∈ U, ∃ q ∈ kernelSpace G V S U p w L i, L j q ≠ L i q := by
  have s := c.stars i hi
  obtain ⟨q,m,nt⟩ := s.aff.2
  have h : q ∈ sectionSpace G V S U p w L ∅ :=
    ⟨⟨⟨m.1,fun a b e =>
      m.2 a b ⟨(mem_sdiff.mp e.1).1,(mem_sdiff.mp e.2.1).1,e.2.2⟩⟩,s.aff.1 q m⟩,
      fun j hj => (c.stars j hj).fitted jt m w (c.stars j hj).hw,by simp⟩
  by_contra! no
  exact c.no_agreement jt hi m nt (fun j hj => no j hj q (c.section_le hi h).1)

lemma drop (jt : Source.jt44) (hi : i ∈ U) (hj : j ∈ U)
    (m : q ∈ kernelSpace G V S U p w L i) (ne : L j q ≠ L i q)
    {a} (ha : a ∈ ((nbr G V i).erase w ∩ (nbr G V j).erase w)) :
    finrank ℝ ((kernelSpace G V S U p w L i).map (atLabel G V U p w L i a)) <
      finrank ℝ (imageAt G V S U p w L i) := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne (c.image_sub jt hi (p a))
  intro eq
  apply ne
  apply c.old_agree hj
  intro k _
  have mem : pencil G V U p w L i (p k) q ∈ imageAt G V S U p w L i :=
    c.image_sub jt hi _ ⟨q,m,rfl⟩
  rw [← eq] at mem
  obtain ⟨r,_,e⟩ := mem
  have z := congrFun (congrArg Prod.fst e) (⟨j,hj⟩ : U)
  change L j r *ᵥ p a - L i r *ᵥ p a = L j q *ᵥ p k - L i q *ᵥ p k at z
  rw [← (c.stars i hi).fit r a (mem_inter.mp ha).1,
    ← (c.stars j hj).fit r a (mem_inter.mp ha).2,sub_self] at z
  exact sub_eq_zero.mp z.symm

lemma common_kernel (hi : i ∈ U) {X : Finset (Fin n)} (size : 4 ≤ X.card)
    (z : ∀ a ∈ X, atLabel G V U p w L i a r = 0) :
    (∀ j ∈ U, L j r = L i r) ∧
      ∀ b ∈ nbr G (V \ U) w, r b = -((L i r)ᵀ *ᵥ p b) := by
  have hp := (c.stars i hi).hp
  constructor
  · intro j hj
    apply fits_eq hp size (q := fun a => L j r *ᵥ p a) (fun _ _ => rfl)
    intro a ha
    exact sub_eq_zero.mp (congrFun (congrArg Prod.fst (z a ha)) ⟨j,hj⟩)
  intro b hb
  apply eq_neg_of_add_eq_zero_left
  apply orthogonal_four hp size
  intro a ha
  rw [dotProduct_add,mulVec_transpose,dotProduct_comm (p a) (p b ᵥ* L i r),← dotProduct_mulVec]
  exact congrFun (congrArg Prod.snd (z a ha)) ⟨b,hb⟩

lemma zeros_count (jt : Source.jt44) (hi : i ∈ U) (hj : j ∈ U) :
    let A := (nbr G V i).erase w
    let B := (nbr G V j).erase w
    let C := A ∪ B ∪ nbr G (V \ U) w
    C ⊆ V ∧ C.card + (A ∩ B).card = 10 := by
  intro A B C
  have t (a) (h : a ∈ U) : Disjoint ((nbr G V a).erase w) (nbr G (V \ U) w) :=
    Disjoint.mono (erase_subset _ _) (filter_subset_filter _ sdiff_subset)
      ((c.stars a h).disjoint_stars jt)
  have d : Disjoint (A ∪ B) (nbr G (V \ U) w) := disjoint_union_left.mpr ⟨t i hi,t j hj⟩
  refine ⟨union_subset (union_subset (Subset.trans (erase_subset _ _) (filter_subset _ _))
    (Subset.trans (erase_subset _ _) (filter_subset _ _))) (Subset.trans (filter_subset _ _) sdiff_subset),?_⟩
  unfold C
  rw [card_union_of_disjoint d,neighbours,card_sdiff_of_subset c.sub,c.degree,c.size]
  have a := card_union_add_card_inter A B
  have b : A.card = 4 := (c.stars i hi).four
  have g : B.card = 4 := (c.stars j hj).four
  omega

lemma zeros (hi : i ∈ U) (hj : j ∈ U)
    (m : q ∈ kernelSpace G V S U p w L i)
    (same : ∀ j ∈ U, L j q = L i q)
    (op : ∀ b ∈ nbr G (V \ U) w, q b = -((L i q)ᵀ *ᵥ p b)) :
    ∀ k ∈ (nbr G V i).erase w ∪ (nbr G V j).erase w ∪ nbr G (V \ U) w,
      quadratic (L i q) (p k) = 0 := by
  intro k hk
  have z := (show Motion (restrict G ((V \ U).erase w)) p q from m.1.1).1 k
  rcases mem_union.mp hk with h|h
  · rcases mem_union.mp h with t|t
    · rwa [(c.stars i hi).fit q k t] at z
    rwa [(c.stars j hj).fit q k t,same j hj] at z
  rwa [op k h,polar_flip,neg_eq_zero] at z


lemma pad_bound (jt : Source.jt44) (hi : i ∈ U) (hj : j ∈ U)
    {X : Finset (Fin n)} (sz : 4 ≤ X.card) {B : Submodule ℝ (Config n 4)}
    (inc : B ≤ kernelSpace G V S U p w L i)
    (van : ∀ r ∈ B, ∀ a ∈ X, atLabel G V U p w L i a r = 0) :
    finrank ℝ B ≤ finrank ℝ (cliqueSpace ((V \ U).erase w) p) +
      ((nbr G V i).erase w ∩ (nbr G V j).erase w).card := by
  let C := (nbr G V i).erase w ∪ (nbr G V j).erase w ∪ nbr G (V \ U) w
  have z := c.zeros_count jt hi hj
  change C ⊆ V ∧ C.card + _ = 10 at z
  obtain ⟨T,sub,_,tn⟩ := exists_subsuperset_card_eq z.1 (by omega : C.card ≤ 10)
    ((show 10 ≤ 12 by decide).trans (c.at_least_twelve jt))
  let f := fun a => Star.second p a (L i)
  obtain ⟨D,ds,v,k⟩ := finite_cut B f (T \ C)
  have small : D ≤ cliqueSpace ((V \ U).erase w) p := by
    intro r dr
    have m := inc (ds dr)
    obtain ⟨same,op⟩ := c.common_kernel hi sz (van _ (ds dr))
    have sk : (L i r)ᵀ = -L i r := by
      obtain ⟨x,a,hx,nz,e⟩ := normalized_generic (c.stars i hi).hp
      apply ten_skew hx nz tn.ge
      rw [← e]
      intro b hb
      by_cases mem : b ∈ C
      · exact c.zeros hi hj m same op b mem
      exact v _ dr b (mem_sdiff.mpr ⟨hb,mem⟩)
    exact c.skew_kernel jt hi ⟨m,skew_diag sk _⟩ (fun a ha => by rw [same a ha,sk])
  have t : (∑ j ∈ T \ C, finrank ℝ (B.map (f j))) ≤ (T \ C).card := by
    apply le_trans (sum_le_sum (g := fun _ => 1) (fun a (_ : a ∈ T \ C) => ?_))
    · simp
    exact (Submodule.finrank_le _).trans (by simp)
  have l := Submodule.finrank_mono small
  have h := card_sdiff_add_card_eq_card sub
  omega

theorem kernel_ready (jt : Source.jt44) (hi : i ∈ U) :
    kernelSpace G V S U p w L i = ready G V S U p w L i := by
  by_cases full : 3 ≤ finrank ℝ (imageAt G V S U p w L i)
  · exact c.rank_full jt hi full
  have low := lt_of_not_ge full
  obtain ⟨j,hj,q,m,ne⟩ := c.distinct jt hi
  let T := (nbr G V i).erase w ∩ (nbr G V j).erase w
  have ts : T ⊆ V.erase w := Subset.trans inter_subset_left
    (erase_subset_erase _ (filter_subset _ _))
  have tc : T.card ≤ 3 := by
    by_contra! large
    apply ne
    have s := c.stars i hi
    apply fits_eq s.hp (show 4 ≤ T.card from large) (q := q)
    · exact fun _ k => (c.stars j hj).fit q _ (mem_inter.mp k).2
    exact fun _ k => s.fit q _ (mem_inter.mp k).1
  have big : 3 ≤ (V.erase w).card := by
    have := c.at_least_twelve jt
    rw [card_erase_of_mem (mem_sdiff.mp c.wmem).1]; omega
  obtain ⟨X,tx,xs,xn⟩ := exists_subsuperset_card_eq ts tc big
  let K := kernelSpace G V S U p w L i
  let F := atLabel G V U p w L i
  have sum : (∑ a ∈ X, finrank ℝ (K.map (F a))) + T.card ≤ 6 := by
    have b (a) (_ : a ∈ X) : finrank ℝ (K.map (F a)) + (if a ∈ T then 1 else 0) ≤ 2 := by
      by_cases h : a ∈ T
      · rw [if_pos h]
        exact Nat.le_trans (c.drop jt hi hj m ne h) (Nat.le_of_lt_succ low)
      rw [if_neg h,add_zero]
      exact le_trans (Submodule.finrank_mono (c.image_sub jt hi (p a))) (Nat.le_of_lt_succ low)
    have e : X.filter (· ∈ T) = T := by ext a; simp; exact fun h => tx h
    have l := sum_le_sum b
    rwa [sum_add_distrib,← card_filter,e,sum_const,xn,smul_eq_mul] at l
  obtain ⟨B,bs,v,k⟩ := finite_cut K F X
  have sz : 4 ≤ (insert w X).card := by
    rw [card_insert_of_notMem (fun h => notMem_erase _ _ (xs h)),xn]
  have van (r) (h : r ∈ B) (a) (ha : a ∈ insert w X) : F a r = 0 := by
    rcases mem_insert.mp ha with rfl | l
    · exact (bs h).2
    exact v r h a l
  have pad := c.pad_bound jt hi hj sz bs van
  change finrank ℝ B ≤ _ + T.card at pad
  have h := c.ready_lower jt hi
  have sub : ready G V S U p w L i ≤ K := inf_le_left
  exact (Submodule.eq_of_le_of_finrank_eq sub
    (le_antisymm (Submodule.finrank_mono sub) (by omega))).symm

end Rigidity.E3.FiveProof.Cluster
