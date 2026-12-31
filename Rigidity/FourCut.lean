module

public import Rigidity.FourSmall

@[expose] public section

open Function Matrix Finset SimpleGraph MvPolynomial
open scoped Classical
noncomputable section
namespace Rigidity.Four
variable {n d m : ℕ} {G : Graph n} {x : Config n d} {p : ℝ}

def column (T : Finset (Edge G)) (m : ℕ) (a : ↥T → ℝ) (z : Fin n → ℝ) (e : ↥T) :=
  a e * (z (src e.val) - z (dst e.val))^m

lemma total_column (T : Finset (Edge G)) (hm : 2 ≤ m) {a : ↥T → ℝ} (ha : ∀ i, a i ≠ 0)
    (L : (↥T → ℝ) →ₗ[ℝ] ℝ) (h : ∀ t, L (column T m a t) = 0) : ∀ r, L r = 0 := by
  have mp : m ≠ 0 := by omega
  have big : (2:ℝ)^2 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  have z (e : ↥T) : L (Pi.single e (1 : ℝ)) = 0 := by
    let u : Fin n → ℝ := Pi.single (src e.val) 1
    let v : Fin n → ℝ := Pi.single (dst e.val) (-1)
    have ne : src e.val ≠ dst e.val := e.val.property.1.ne
    have eq : column T m a (u+v) - column T m a u - column T m a v =
        (a e * (2^m-2)) • (Pi.single e 1 : ↥T → ℝ) := by
      funext i
      by_cases hi : i = e
      · subst i
        simp [column,u,v,Pi.single_apply,ne,ne.symm,show (1:ℝ) + 1 = 2 by norm_num]
        ring
      have off : (src i.val ≠ src e.val ∧ dst i.val ≠ src e.val) ∨
          (src i.val ≠ dst e.val ∧ dst i.val ≠ dst e.val) := by
        by_contra bad
        push_neg at bad
        by_cases he : src i.val = src e.val
        · exact hi (Subtype.ext (edge_inj (Sym2.eq_iff.mpr (.inl
            ⟨he,bad.2 (he ▸ ne)⟩))))
        · have e1 := bad.1 he
          have e2 : src i.val = dst e.val := by
            by_contra h'
            exact ne (e1.symm.trans (bad.2 h'))
          exact hi (Subtype.ext (edge_inj (Sym2.eq_iff.mpr (.inr ⟨e2,e1⟩))))
      rcases off with ⟨a1,a2⟩|⟨a1,a2⟩
      · simp [column,u,Pi.single_apply,a1,a2,zero_pow mp,hi]
      · simp [column,v,Pi.single_apply,a1,a2,zero_pow mp,hi]
    have val := congrArg L eq
    simp only [map_sub,h,sub_self,map_smul,smul_eq_mul] at val
    exact (mul_eq_zero.mp val.symm).resolve_left (mul_ne_zero (ha e) (by linarith))
  intro r
  have dec : r = ∑ e, r e • (Pi.single e 1 : ↥T → ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [dec,map_sum]
  simp [z]

def dirMatrix {R : Type} (T : Finset (Edge G)) (j : ↥T → Fin d) (g : Slot G d → R) :
    Matrix (↥T) (↥T) R := Matrix.of fun i e => g (e.val,j i)

lemma generic_dir (T : Finset (Edge G)) (hm : 2 ≤ m) {j : ↥T → Fin d} (hj : Injective j)
    (hx : AlgebraicGeneric x) :
    (dirMatrix T j (weights G ((m:ℝ)+1) x)).det ≠ 0 := by
  let σ := signs G m x
  let a := fun i (e : ↥T) => epsilon (σ (e.val,j i))
  obtain ⟨t,ht⟩ := select_rows (fun i => column T m (a i))
    (fun _ => total_column T hm (fun _ => eps_ne _))
  let y : Config n d := fun v k => extend j t 0 k v
  have eq : dirMatrix T j (signedPower m σ y) = Matrix.of (fun i => column T m (a i) (t i)) := by
    ext i e
    simp only [dirMatrix,signedPower,Matrix.of_apply,diff,y,hj.extend_apply,column,a,epsilon]
  let P := (dirMatrix T j (symbolic m σ)).det
  have val (u : Config n d) : evaluate u P = (dirMatrix T j (signedPower m σ u)).det := by
    unfold P
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i e
    exact eval_sym _ _ _ _
  rw [weights_integer,← val x,eval_ne hx]
  intro hz
  apply ht
  rw [← eq,← val y,hz,map_zero]

theorem independent_directions (T : Finset (Edge G)) (hm : 2 ≤ m) (le : T.card ≤ d)
    (hx : AlgebraicGeneric x) (r : ↥T → ℝ) :
    ∃ v : Point d, ∀ e : ↥T, (∑ k, weights G ((m:ℝ)+1) x (e.val,k) * v k) = r e := by
  let j : ↥T → Fin d := fun i => Fin.castLE le ((Fintype.equivFinOfCardEq (Fintype.card_coe T)) i)
  have hj : Injective j := fun i l e =>
    (Fintype.equivFinOfCardEq (Fintype.card_coe T)).injective (Fin.ext (congrArg (fun z : Fin d => z.val) e))
  let A := (dirMatrix T j (weights G ((m:ℝ)+1) x))ᵀ
  have hn : A.det ≠ 0 := by rw [show A = _ᵀ from rfl,det_transpose]; exact generic_dir T hm hj hx
  obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn)) r
  refine ⟨fun k => ∑ i, if k = j i then w i else 0,?_⟩
  intro e
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true]
  exact congrFun hw e


def crossing (G : Graph n) (S A : Finset (Fin n)) :=
  (inside G S).filter (fun e => ¬ (src e ∈ A ↔ dst e ∈ A))

/-- Every induced graph with more than 2d vertices admits a cut of size at most d. -/
def Splits (G : Graph n) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), 2*d < S.card →
    ∃ A : Finset (Fin n), A.Nonempty ∧ A ⊂ S ∧ (crossing G S A).card ≤ d

lemma Splits.mono {H : Graph n} (h : Splits G d) (le : H ≤ G) : Splits H d := by
  intro S hs
  obtain ⟨A,ha,lt,b⟩ := h S hs
  refine ⟨A,ha,lt,le_trans ?_ b⟩
  apply card_le_card_of_injOn (fun e : Edge H =>
    (⟨e.val,e.property.1,le e.property.2⟩ : Edge G))
  · intro e he
    obtain ⟨hi,hc⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨in_inside.mpr ((in_inside (G := H) (e := e)).mp hi),hc⟩
  · intro e _ f _ he
    exact Subtype.ext (congrArg (fun z : Edge G => z.val) he)

def Solvable (G : Graph n) (p : ℝ) (x : Config n d) (S : Finset (Fin n)) :=
  ∀ r : Edge G → ℝ, ∃ u : Config n d, ∀ e ∈ inside G S, rate (weights G p x) u e = r e

lemma small_solvable [NeZero d] (hm : 2 ≤ m) (hx : AlgebraicGeneric x)
    (S : Finset (Fin n)) (le : S.card ≤ 2*d) : Solvable G ((m:ℝ)+1) x S := by
  let H : Graph n := {
    Adj := fun i j => G.Adj i j ∧ i ∈ S ∧ j ∈ S
    symm := by constructor; rintro i j ⟨a,b,c⟩; exact ⟨a.symm,c,b⟩
    loopless := by constructor; rintro i ⟨a,_⟩; exact a.ne rfl }
  obtain ⟨y,hy⟩ := small_witness hm (signs H m x) S le (fun e => e.property.2.2)
  intro r
  obtain ⟨u,hu⟩ := fullRows_iff_surjective.mp (generic_independent_of_witness m hx y hy)
    (fun e => r ⟨e.val,e.property.1,e.property.2.1⟩)
  exact ⟨u,fun e he => congrFun hu ⟨e.val,e.property.1,e.property.2,in_inside.mp he⟩⟩

lemma translate_rate (g : Slot G d → ℝ) (u : Config n d) (v : Point d)
    (A : Finset (Fin n)) (e : Edge G) :
    rate g (fun i => if i ∈ A then u i + v else u i) e =
      rate g u e + ((if src e ∈ A then 1 else 0) - (if dst e ∈ A then 1 else 0)) *
        ∑ k, g (e,k) * v k := by
  simp only [rate,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [diff]
  split_ifs <;> (try simp only [Pi.add_apply]) <;> ring

lemma cut_solvable (hm : 2 ≤ m) (hx : AlgebraicGeneric x)
    {S A : Finset (Fin n)} (le : (crossing G S A).card ≤ d)
    (left : Solvable G ((m:ℝ)+1) x A) (right : Solvable G ((m:ℝ)+1) x (S \ A)) :
    Solvable G ((m:ℝ)+1) x S := by
  intro r
  obtain ⟨u,hu⟩ := left r
  obtain ⟨w,hw⟩ := right r
  let y : Config n d := fun i => if i ∈ A then u i else w i
  let g := weights G ((m:ℝ)+1) x
  let q : Edge G → ℝ := fun e => (if src e ∈ A then 1 else 0) - (if dst e ∈ A then 1 else 0)
  obtain ⟨v,hv⟩ := independent_directions _ hm le hx
    (fun e => (r e.val - rate g y e.val) / q e.val)
  refine ⟨fun i => if i ∈ A then y i + v else y i,?_⟩
  intro e he
  rw [translate_rate]
  change rate g y e + q e * (∑ k, g (e,k) * v k) = r e
  by_cases same : src e ∈ A ↔ dst e ∈ A
  · have hz : q e = 0 := by simp [q,same]
    rw [hz,zero_mul,add_zero]
    by_cases a : src e ∈ A
    · have b := same.mp a
      simpa only [y,rate,g,diff,if_pos a,if_pos b] using hu e (in_inside.mpr ⟨a,b⟩)
    · have b := mt same.mpr a
      obtain ⟨l,k⟩ := in_inside.mp he
      simpa only [y,rate,g,diff,if_neg a,if_neg b] using hw e
        (in_inside.mpr ⟨mem_sdiff.mpr ⟨l,a⟩,mem_sdiff.mpr ⟨k,b⟩⟩)
  · have nz : q e ≠ 0 := by
      by_cases a : src e ∈ A <;> by_cases b : dst e ∈ A <;> simp [q,a,b] at same ⊢
    have val : (∑ k, g (e,k) * v k) = (r e - rate g y e) / q e :=
      hv ⟨e,mem_filter.mpr ⟨he,same⟩⟩
    rw [val,mul_div_cancel₀ _ nz,add_sub_cancel]

theorem split_independent [NeZero d] (hm : 2 ≤ m) (hx : AlgebraicGeneric x)
    (h : Splits G d) : IndependentAt G ((m:ℝ)+1) x := by
  have all (S : Finset (Fin n)) : Solvable G ((m:ℝ)+1) x S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases le_or_gt S.card (2*d) with small|large
      · exact small_solvable hm hx S small
      obtain ⟨A,⟨a,ha⟩,lt,le⟩ := h S large
      have lt' : S \ A ⊂ S := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (lt.1 ha))).2 ha⟩
      exact cut_solvable hm hx le (ih _ lt) (ih _ lt')
  apply fullRows_iff_surjective.mpr
  intro r
  obtain ⟨u,hu⟩ := all univ r
  exact ⟨u,funext fun e => hu e (in_inside.mpr ⟨mem_univ _,mem_univ _⟩)⟩

theorem split_all [NeZero d] [NeZero n] (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (h : Splits G d) : Characterization G p x := by
  rcases regular_generic hp hx with ⟨_,hs⟩|⟨ha,m,rfl⟩
  · exact ⟨generic_independent_nonint hp hs hx,generic_infRigid_nonint hp hs hx,
      generic_local_nonint hp hs hx⟩
  · have hm : 2 ≤ m := by
      by_contra! lt
      interval_cases m <;> (first | (norm_num at hp; done) | norm_num at hne)
    have ind := split_independent hm ha h
    have iff : InfRigid G ((m:ℝ)+1) x ↔ Packs G d := by
      refine ⟨InfRigid.packs,?_⟩
      intro ht
      obtain ⟨H,le,g,hg,kill⟩ := tree_weights ht
      exact InfRigid.mono (H := H)
        (kills_of_full kill hg (split_independent hm ha (h.mono le))) le
    exact ⟨⟨necessary_forests,fun _ => ind⟩,iff,(integer_local_iff m hm ha).trans iff⟩

end Rigidity.Four
