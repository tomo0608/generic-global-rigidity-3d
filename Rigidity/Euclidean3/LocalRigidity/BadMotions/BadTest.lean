module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadBasis

@[expose] public section

/-! A common linear condition for both types of badness. For type B, the
matrix removes the rotation on the triangle, leaving a single scalar test.
It is stable under derivations away from the marked set. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}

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


lemma Minimal.active (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (miss : ¬ G.Adj i j) : sigma p q i j ≠ 0 := by
  intro z
  apply miss
  apply c.saturated _ hi _ hj ne
  intro r mr
  obtain ⟨t,K,sk,f⟩ := c.unimotion hp m nt mr
  have h : sigma p (r - t • q) i j = 0 := by
    rw [sigma,f i (c.sub hi),f j (c.sub hj)]
    exact skew_pair sk _ _
  simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h z ⊢
  linear_combination h + t * z

structure Form (n : ℕ) where
  D : Finset (Fin n)
  a : Fin n
  b : Fin n

def Test (F : Form n) (S : Finset (Fin n)) (p q : Config n 4) (M : Mat4) :=
  Fits F.D p q M ∧ (F.D ≠ S → Mᵀ = -M ∧ p F.b ⬝ᵥ q F.a = p F.b ⬝ᵥ M *ᵥ p F.a)

def Pass (F : Form n) (S : Finset (Fin n)) (p q : Config n 4) := ∃ M, Test F S p q M

structure Mark (F : Form n) (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) : Prop where
  sub : F.D ⊆ S
  left : F.a ∈ S
  right : F.b ∈ S
  holds : ∀ q, Motion (restrict G V) p q → Pass F S p q
  deleted : ∀ {v H}, v ∈ V → v ∉ S → G ≤ H →
    (∀ q, Motion (restrict G V) p q → Motion (restrict H (V.erase v)) p q) →
    ∃ r, Motion (restrict H (V.erase v)) p r ∧ ¬ Pass F S p r

variable {F : Form n}

lemma pass_sub (af : Pass F S p q) (ag : Pass F S p r) (t : ℝ) :
    Pass F S p (q - t • r) := by
  obtain ⟨K,f,h⟩ := af
  obtain ⟨M,g,k⟩ := ag
  refine ⟨K - t • M,fun i hi => ?_,fun ne => ?_⟩
  · rw [Pi.sub_apply,Pi.smul_apply,f i hi,g i hi,sub_mulVec,smul_mulVec]
  obtain ⟨a,b⟩ := h ne
  obtain ⟨c,d⟩ := k ne
  exact ⟨by rw [transpose_sub,transpose_smul,a,c,smul_neg,neg_sub_neg,neg_sub],
    by rw [Pi.sub_apply,Pi.smul_apply,sub_mulVec,smul_mulVec,dotProduct_sub,
      dotProduct_smul,dotProduct_sub,dotProduct_smul,b,d]⟩

lemma pass_back {t : ℝ} (af : Pass F S p (q - t • r)) (ag : Pass F S p r) : Pass F S p q := by
  simpa using pass_sub af ag (-t)

lemma Mark.restore (k : Mark F G V S p) (out : v ∉ S) {x : Point 4}
    (a : Pass F S p (Function.update q v x)) : Pass F S p q := by
  obtain ⟨A,f,h⟩ := a
  refine ⟨A,fun i hi => ?_,fun ne => ?_⟩
  · simpa [show i ≠ v from fun e => out (e ▸ k.sub hi)] using f i hi
  simpa [show F.a ≠ v from fun e => out (e ▸ k.left)] using h ne

lemma Mark.diff (k : Mark F G V S p) (out : v ∉ S)
    {R : Rule} {dq : Config n 4} {dA : Mat4} (h : Test F S p q A)
    (dp : ∀ i, i ≠ v → R.vec (p i) 0)
    (d : ∀ i, R.vec (q i) (dq i)) (da : R.mat A dA) :
    Pass F S p (Function.update dq v 0) := by
  refine ⟨dA,derivative_fits h.1 (fun e => out (k.sub e)) dp d da,fun ne => ?_⟩
  obtain ⟨sk,eq⟩ := h.2 ne
  constructor
  · ext i j
    have z : A j i + A i j = 0 := by
      rw [show A j i = -A i j from congrFun (congrArg (fun m : Mat4 => m i) sk) j,neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left (Rule.eqZero (R.add (da j i) (da i j)) z)
  have av : F.a ≠ v := fun e => out (e ▸ k.left)
  have bv : F.b ≠ v := fun e => out (e ▸ k.right)
  have t := Rule.dot (dp F.b bv) (d F.a)
  rw [eq] at t
  simpa [av] using R.unique t (Rule.dot (dp F.b bv) (Rule.mv da (dp F.a av)))

lemma Minimal.mark (hp : AlgebraicGeneric p) (c : Minimal G V S p) : ∃ F, Mark F G V S p := by
  have rem {v} (out : v ∉ S) : S ⊆ V.erase v :=
    fun _ hi => mem_erase.mpr ⟨fun e => out (e ▸ hi),c.sub hi⟩
  have fixed {v H} (out : v ∉ S) (le : G ≤ H) {i j} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
      (k : FixedPair (motions G V p) p i j) : FixedPair (motions H (V.erase v) p) p i j :=
    fun r m => m.2 _ _ ⟨rem out hi,rem out hj,le (c.saturated i hi j hj ne k)⟩
  rcases c.bad with ⟨⟨aff,q,m,nt⟩,i,hi,j,hj,ne,z⟩|⟨a,ha,b,hb,ne,fix,⟨ρ,nz,rat⟩,q,m,pq,act⟩
  · refine ⟨⟨S,i,j⟩,Subset.refl _,hi,hj,fun r mr => ?_,?_⟩
    · obtain ⟨A,f⟩ := aff _ mr
      exact ⟨A,f,fun h => False.elim (h rfl)⟩
    intro v H hv out le incl
    by_contra! all
    apply c.minimal _ (card_erase_lt_of_mem hv) H S
    refine ⟨rem out,c.size,.inl ⟨⟨?_,q,incl _ m,nt⟩,i,hi,j,hj,ne,fixed out le hi hj ne z⟩⟩
    intro r mr
    obtain ⟨K,f,_⟩ := all _ mr
    exact ⟨K,f⟩
  let D := S \ {a,b}
  have ds : D ⊆ S := sdiff_subset
  have dc : D.card = 3 := triple c.size ha hb ne
  have diff : D ≠ S := fun e => by rw [e,c.size] at dc; contradiction
  refine ⟨⟨D,a,b⟩,ds,ha,hb,fun r mr => ?_,?_⟩
  · obtain ⟨t,mt,pt,same⟩ := pin hp dc (a := a) (by simp [D]) fix mr
    obtain ⟨M,sk,f⟩ := trivial_of_fixed hp (show 4 ≤ S.card by rw [c.size]; decide)
      (motion_sub mt mr 1).1 (by
        intro i hi j hj _
        have e := same i j
        simp only [one_smul,sigma,Pi.sub_apply,dotProduct_sub] at e ⊢
        linarith)
    simp only [one_smul] at f
    refine ⟨M,fun i hi => ?_,fun _ => ⟨sk,?_⟩⟩
    · simpa [pt i hi] using f i (ds hi)
    change p b ⬝ᵥ r a = p b ⬝ᵥ M *ᵥ p a
    rw [← f a ha,Pi.sub_apply,dotProduct_sub,(pinned_ab mt nz (rat _ mt pt)).1,sub_zero]
  intro v H hv out le incl
  by_contra! all
  have fix' : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair (motions H (V.erase v) p) p i j :=
    fun i hi j hj d => fixed out le (ds hi) (ds hj) d (fix _ hi _ hj d)
  apply c.minimal _ (card_erase_lt_of_mem hv) H S
  refine ⟨rem out,c.size,.inr ⟨a,ha,b,hb,ne,fix',⟨ρ,nz,?_⟩,q,incl _ m,pq,act⟩⟩
  have z (r) (mr : Motion (restrict H (V.erase v)) p r) (pr : Pinned D r) : p b ⬝ᵥ r a = 0 := by
    obtain ⟨M,f,k⟩ := all _ mr
    obtain ⟨sk,e⟩ := k diff
    have za := skew_pinned sk hp dc (fun i hi => (f i hi).symm.trans (pr i hi)) a
    change p b ⬝ᵥ r a = p b ⬝ᵥ M *ᵥ p a at e
    rw [e,za,dotProduct_zero]
  exact fun r mr pr => ratio_test hp (incl _ m) pq act (rat _ m pq) z mr pr

end Rigidity.E3.Bad
