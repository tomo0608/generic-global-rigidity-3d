module

public import Rigidity.Euclidean3.Mirror.MirrorPlane

@[expose] public section

/-! Alignment on the large fixed side. The rows of changed distances
on the moving side are proportional. Evaluating at the fixed triangle
and the centre lifts this identity to the homogeneous mirror normals. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
open Star
variable {n : ℕ} {G : Graph n} {V W L A : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3}

def z (x : Point 3) : Point 4 := Fin.cons 1 x
def u (x : Point 3) : Point 4 := Fin.cons (-(x ⬝ᵥ x) / 2) x
def gap (p q : Config n 3) (i : Fin n) := u (q i) - u (p i)

lemma z_dot (x : Point 3) (y : Point 4) :
    z x ⬝ᵥ y = y 0 + x ⬝ᵥ (fun k : Fin 3 => y k.succ) := by
  simp [z,dotProduct,Fin.sum_univ_succ]

lemma gap_eval (x : Point 3) (i : Fin n) :
    -2 * (z x ⬝ᵥ gap p q i) = sq x (q i) - sq x (p i) := by
  rw [z_dot]
  simp only [gap,u,Pi.sub_apply,Fin.cons_zero,Fin.cons_succ,sq,measure_sq,dotProduct,
    Fin.sum_univ_three]
  ring

lemma z_span (hp : AlgebraicGeneric p) (sz : 4 ≤ W.card) {x : Point 4}
    (orth : ∀ i ∈ W, z (p i) ⬝ᵥ x = 0) : x = 0 := by
  obtain ⟨c,hy,_⟩ := generic_scale hp
  apply orthogonal_four hy sz
  intro i hi
  change (c i • z (p i)) ⬝ᵥ x = 0
  rw [smul_dotProduct,orth i hi,smul_zero]

structure Aligned (G : Graph n) (V : Finset (Fin n)) (v : Fin n) (p q : Config n 3)
    (L A : Finset (Fin n)) (a : Fin n) : Prop where
  witness : Witness G V v p q
  split : nbr G V v = L ∪ A
  dis : Disjoint L A
  small : 2 ≤ L.card
  large : 3 ≤ A.card
  left : a ∈ L
  fix : ∀ i ∈ insert v A, q i = p i
  moved : ∀ i ∈ L, q i ≠ p i
  flat : ∀ i ∈ L, ∀ j ∈ L, sq (p i) (p j) = sq (q i) (q j)
  normal : ∀ i ∈ L, ∃ t : ℝ, gap p q i = t • gap p q a

lemma row_ratio {ι : Type} [Finite ι] (f : ι → ι → ℝ) (a b : ι)
    (span : ∃ k, ∃ y : ι → ℝ, ∀ j, ∃ c t : ℝ, f j = c • y + t • f k)
    (diag : f a a = 0) (ab : f a b ≠ 0) (ba : f b a ≠ 0)
    {i : ι} (ia : f i a = 0) : ∃ t : ℝ, f i = t • f a := by
  obtain ⟨k,y,sp⟩ := span
  let S := Submodule.span ℝ ({y,f k} : Set (ι → ℝ))
  have dim : Module.finrank ℝ S ≤ 2 := by
    refine (finrank_span_le_card (R := ℝ) ({y,f k} : Set (ι → ℝ))).trans ?_
    by_cases e : y = f k <;> simp [e]
  have mem (j) : f j ∈ S := by
    obtain ⟨s,t,h⟩ := sp j
    exact Submodule.mem_span_pair.mpr ⟨s,t,h.symm⟩
  have nz : f a ≠ 0 := fun e => ab (congrFun e b)
  have no : f b ∉ Submodule.span ℝ {f a} := by
    intro h
    obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp h
    exact ba (by rw [← e,Pi.smul_apply,diag,smul_zero])
  obtain ⟨t,h⟩ := codim_one _ _ ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem a))
    (by rw [finrank_span_singleton nz]; exact dim) (mem b) no _ (mem i)
  obtain ⟨s,e⟩ := Submodule.mem_span_singleton.mp h
  have z := congrFun e a
  simp only [Pi.smul_apply,Pi.sub_apply,ia,diag,smul_eq_mul,mul_zero,zero_sub] at z
  have t0 := (mul_eq_zero.mp (neg_eq_zero.mp z.symm)).resolve_right ba
  exact ⟨s,by simpa [t0] using e.symm⟩

lemma align_side (s : OneStep G V v) (w : Witness G V v p q)
    (out : (1 : nbr G V v → ℝ) ∉ space G V v p)
    (b a : nbr G V v) (ba : delta p q (nbr G V v) b a ≠ 0)
    (dis : ∀ i, delta p q (nbr G V v) b i = 0 ∨ delta p q (nbr G V v) a i = 0)
    (rect : ∀ i j, delta p q (nbr G V v) i j ≠ 0 ↔
      (delta p q (nbr G V v) b i ≠ 0 ∧ delta p q (nbr G V v) a j ≠ 0) ∨
      (delta p q (nbr G V v) a i ≠ 0 ∧ delta p q (nbr G V v) b j ≠ 0))
    (large : 3 ≤ (nbr G V v \ Star.side p q (nbr G V v) b).card) :
    ∃ q' L A i, Aligned G V v p q' L A i := by
  let W := nbr G V v
  let L := Star.side p q W b
  let A := W \ L
  let f := delta p q W
  have ls : L ⊆ W := filter_subset _ _
  have sub : A ⊆ W := sdiff_subset
  have al : a.val ∈ L := (mem_side b a).mpr ba
  have bm : b.val ∈ A := mem_sdiff.mpr ⟨b.property,fun h =>
    (mem_side b b).mp h (diag _ _ _ _)⟩
  have lm (i : W) (hi : i.val ∈ L) : f a i = 0 :=
    (dis i).resolve_left ((mem_side b i).mp hi)
  have am (i : W) (hi : i.val ∈ A) : f b i = 0 :=
    by_contra fun ne => (mem_sdiff.mp hi).2 ((mem_side b i).mpr ne)
  have fixed (i) (hi : i ∈ A) (j) (hj : j ∈ A) : sq (q i) (q j) = sq (p i) (p j) := by
    let x : W := ⟨i,sub hi⟩
    let y : W := ⟨j,sub hj⟩
    apply sub_eq_zero.mp
    exact by_contra fun k => ((rect y x).mp k).elim (fun h => h.1 (am y hj)) (fun h => h.2 (am x hi))
  have star (i) (hi : i ∈ W) : sq (q v) (q i) = sq (p v) (p i) :=
    (w.2.1 _ _ ⟨s.1.1,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩).symm
  obtain ⟨T,t,_,fit⟩ := align (insert v A) q p (by
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|mi <;> rcases mem_insert.mp hj with rfl|mj
    · rw [sq_zero,sq_zero]
    · exact star _ (sub mj)
    · rw [sq_symm,sq_symm (p i)]; exact star _ (sub mi)
    exact fixed _ mi _ mj)
  let q' := fun i => T (q i)
  have eq (i j) : sq (q' i) (q' j) = sq (q i) (q j) := t _ _
  have hw : Witness G V v p q' := by
    refine ⟨w.1,fun i j h => (w.2.1 i j h).trans (eq i j).symm,?_⟩
    obtain ⟨e,m⟩ := w.2.2
    exact ⟨e,mem_filter.mpr ⟨(mem_filter.mp m).1,fun k => (mem_filter.mp m).2 (k.trans (eq _ _))⟩⟩
  have same (j) (hj : j ∈ insert v A) : q' j = p j := fit j hj
  refine ⟨q',L,A,a.val,hw,(union_sdiff_of_subset ls).symm,disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi),
    side_big s.1 w b a ba,large,al,same,?_,?_,?_⟩
  · intro i hi k
    exact (mem_filter.mp hi).2 (by rw [← eq i b,k,same b (mem_insert_of_mem bm)])
  · intro i hi j hj
    let x : W := ⟨i,ls hi⟩
    let y : W := ⟨j,ls hj⟩
    rw [eq,eq_comm,← sub_eq_zero]
    exact by_contra fun k => ((rect y x).mp k).elim (fun h => h.2 (lm x hi)) (fun h => h.1 (lm y hj))
  intro i hi
  let x : W := ⟨i,ls hi⟩
  obtain ⟨r,e⟩ := row_ratio f a b (two_rows s w out) (diag _ _ _ _)
    (by unfold f; rwa [Star.symm]) ba (i := x) (by unfold f; rw [Star.symm]; exact lm x hi)
  refine ⟨r,sub_eq_zero.mp ?_⟩
  have vn : v ∉ A := fun h => (mem_erase.mp (nbr_subset (sub h))).1 rfl
  apply z_span w.1 (show 4 ≤ (insert v A).card by rw [card_insert_of_notMem vn]; exact Nat.succ_le_succ large)
  intro j hj
  have rel (k) : -2 * (z (p j) ⬝ᵥ gap p q' k) = sq (q j) (q k) - sq (p j) (p k) := by
    rw [gap_eval,← same j hj,eq,same j hj]
  have val : sq (q j) (q i) - sq (p j) (p i) = r * (sq (q j) (q a) - sq (p j) (p a)) := by
    rcases mem_insert.mp hj with rfl|mj
    · rw [star _ (ls hi),star _ a.property]; ring
    exact congrFun e ⟨j,sub mj⟩
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linarith only [val,rel i,congrArg (r * ·) (rel a)]


theorem aligned (s : OneStep G V v) (w : Witness G V v p q)
    (out : (1 : nbr G V v → ℝ) ∉ space G V v p) :
    ∃ q' L A i, Aligned G V v p q' L A i := by
  let W := nbr G V v
  let f := delta p q W
  obtain ⟨a,b,ab,dis,rect⟩ := hollow f (diag _ _ _) (Star.symm _ _ _) (nonzero w)
    (two_rows s w out)
  by_cases sz : 3 ≤ (W \ Star.side p q W a).card
  · exact align_side s w out a b ab dis rect sz
  have sub : Star.side p q W a ⊆ W \ Star.side p q W b := by
    intro i hi
    let j : W := ⟨i,(mem_filter.mp hi).1⟩
    exact mem_sdiff.mpr ⟨j.property,fun hb => (dis j).elim ((mem_side a j).mp hi)
      ((mem_side b j).mp hb)⟩
  have small : 3 ≤ (W \ Star.side p q W b).card := by
    rw [card_sdiff_of_subset (show Star.side p q W a ⊆ W from filter_subset _ _)] at sz
    have bound := card_le_card sub
    have size : 5 ≤ W.card := big s w out
    omega
  exact align_side s w out b a (by rw [Star.symm]; exact ab) (fun i => (dis i).symm)
    (fun i j => (rect i j).trans or_comm) small

end Rigidity.E3.Mirror
