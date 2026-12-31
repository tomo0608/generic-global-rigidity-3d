module

public import Rigidity.FourStar

@[expose] public section

noncomputable section
open Function Finset Matrix Filter
open scoped Classical
namespace Rigidity.Four
variable {n d m : ℕ} {G : Graph n}

def inside (G : Graph n) (S : Finset (Fin n)) :=
  univ.filter (fun e : Edge G => src e ∈ S ∧ dst e ∈ S)
def fan (G : Graph n) (S : Finset (Fin n)) (v : Fin n) :=
  (inside G S).filter (fun e => v = src e ∨ v = dst e)

lemma in_inside {S : Finset (Fin n)} {e : Edge G} :
    e ∈ inside G S ↔ src e ∈ S ∧ dst e ∈ S := by simp [inside]

lemma sparse {g : Slot G d → ℝ} (hg : FullRows g) {S : Finset (Fin n)} (h : S.Nonempty) :
    (inside G S).card ≤ (S.card - 1) * d := by
  obtain ⟨o,ho⟩ := h
  let A := S.erase o
  let V := ↥A × Fin d
  let lift := fun u : V → ℝ => fun i k => if hi : i ∈ A then u (⟨i,hi⟩,k) else 0
  let L : (V → ℝ) →ₗ[ℝ] (↥(inside G S) → ℝ) := {
    toFun := fun u e => rate g (lift u) e.val
    map_add' := by
      intro u v
      funext e
      simp only [Pi.add_apply, rate, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro k _
      simp only [diff,lift]
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
    map_smul' := by
      intro r u
      funext e
      simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,rate,Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      simp only [diff,lift]
      split_ifs <;> (try simp only [Pi.smul_apply,smul_eq_mul]) <;> ring }
  have surj : Surjective L := by
    intro b
    obtain ⟨u,hu⟩ := fullRows_iff_surjective.mp hg (fun e =>
      if he : e ∈ inside G S then b ⟨e,he⟩ else 0)
    let w := fun i : V => u i.1.val i.2 - u o i.2
    have hw (i : Fin n) (hi : i ∈ S) (k) : lift w i k = u i k - u o k := by
      by_cases he : i = o
      · subst i; simp [lift,A]
      · simp [lift,A,hi,he,w]
    refine ⟨w,?_⟩
    funext e
    have eq : rate g u e.val = b e := by simp [hu,e.property]
    change rate g (lift w) e.val = b e
    rw [← eq]
    apply sum_congr rfl
    intro k _
    obtain ⟨a,b'⟩ := in_inside.mp e.property
    simp only [diff,hw _ a,hw _ b']
    ring
  have le := L.finrank_range_le
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_pi,Module.finrank_pi] at le
  simpa only [V,A,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,card_erase_of_mem ho] using le

lemma low_fan [NeZero d] {g : Slot G d → ℝ} (hg : FullRows g)
    {S : Finset (Fin n)} (h : S.Nonempty) :
    ∃ v ∈ S, (fan G S v).card < 2*d := by
  have tot : ∑ v ∈ S, (fan G S v).card = (inside G S).card * 2 := by
    have deg (v : Fin n) : (fan G S v).card = ∑ e ∈ inside G S,
        if v = src e ∨ v = dst e then 1 else 0 := by simp [fan]
    simp_rw [deg]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _e ∈ inside G S, (2:ℕ) := by
        apply sum_congr rfl
        intro e he
        obtain ⟨ha,hb⟩ := in_inside.mp he
        have ne : src e ≠ dst e := e.property.1.ne
        have eq : S.filter (fun v => v = src e ∨ v = dst e) = {src e, dst e} := by
          ext i
          simp only [mem_filter,mem_insert,mem_singleton]
          exact ⟨And.right, fun a => ⟨a.elim (fun e' => e' ▸ ha) (fun e' => e' ▸ hb),a⟩⟩
        rw [sum_boole,eq,card_pair ne]
        rfl
      _ = _ := by simp
  apply exists_lt_of_sum_lt (f := fun v => (fan G S v).card) (g := fun _ => 2*d)
  rw [tot,sum_const,smul_eq_mul]
  have lt := (sparse hg h).trans_lt (Nat.mul_lt_mul_of_pos_right
    (Nat.sub_lt (card_pos.mpr h) (by decide : 0 < 1)) (NeZero.pos d))
  rw [show S.card * (2*d) = S.card*d*2 by ring]
  exact Nat.mul_lt_mul_of_pos_right lt (by decide)


def hybrid (g : Slot G d → ℝ) (m : ℕ) (σ : Slot G d → Bool)
    (S : Finset (Fin n)) (x : Config n d) (i : Slot G d) :=
  if i.1 ∈ inside G S then signedPower m σ x i else g i

lemma test_continuous (g : Slot G d → ℝ) (m : ℕ) (σ : Slot G d → Bool)
    (S : Finset (Fin n)) (W : Edge G → Config n d) :
    Continuous (fun x => (test W (hybrid g m σ S x)).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro e f
  simp only [test,Matrix.of_apply,rate]
  apply continuous_finsetSum
  intro k _
  apply Continuous.mul _ continuous_const
  unfold hybrid signedPower
  split_ifs <;> first | exact continuous_const | exact continuous_const.mul ((diff_cont _).pow _)

def other (v : Fin n) (e : Edge G) := if v = src e then dst e else src e

lemma pair_other {v : Fin n} {e : Edge G} (h : v = src e ∨ v = dst e) :
    s(src e,dst e) = s(v,other v e) := by
  have ne : dst e ≠ src e := e.property.1.ne.symm
  rcases h with rfl|rfl
  · simp [other]
  · simp only [other,if_neg ne]
    exact Sym2.eq_swap

def scaleStar (v : Fin n) (m : ℕ) (σ : Slot G d → Bool) (e : Edge G) (k : Fin d) :=
  (if σ (e,k) then (-1:ℝ) else 1) * (if v = src e then (-1:ℝ) else 1)^m

lemma star_entry {S : Finset (Fin n)} {v : Fin n} {e : Edge G} (he : e ∈ fan G S v)
    (g : Slot G d → ℝ) (σ : Slot G d → Bool) (x : Config n d) (z : Point d) (k : Fin d) :
    hybrid g m σ S (update x v z) (e,k) =
      scaleStar v m σ e k * (x (other v e) k - z k)^m := by
  obtain ⟨hi,hv⟩ := mem_filter.mp he
  have ne : src e ≠ dst e := e.property.1.ne
  simp only [hybrid, if_pos hi, signedPower, diff,scaleStar,other]
  rcases hv with rfl|rfl
  · rw [if_pos rfl,if_pos rfl,update_self,update_of_ne ne.symm,
      mul_assoc,← mul_pow,neg_one_mul,neg_sub]
  · simp [ne.symm,ne]

lemma off_entry {S : Finset (Fin n)} {v : Fin n} {e : Edge G} (he : e ∉ fan G S v)
    (g : Slot G d → ℝ) (σ : Slot G d → Bool) (x : Config n d) (z : Point d) (k : Fin d) :
    hybrid g m σ S (update x v z) (e,k) = hybrid g m σ (S.erase v) x (e,k) := by
  by_cases hi : e ∈ inside G S
  · have hv : ¬ (v = src e ∨ v = dst e) := fun h => he (mem_filter.mpr ⟨hi,h⟩)
    obtain ⟨hs,hd⟩ := not_or.mp hv
    change v ≠ src e at hs
    change v ≠ dst e at hd
    have hi' : e ∈ inside G (S.erase v) :=
      in_inside.mpr ⟨mem_erase.mpr ⟨hs.symm,(in_inside.mp hi).1⟩,
        mem_erase.mpr ⟨hd.symm,(in_inside.mp hi).2⟩⟩
    simp [hybrid,hi,hi',signedPower,diff,hs.symm,hd.symm]
  · have hi' : e ∉ inside G (S.erase v) := fun h => hi (in_inside.mpr
      ⟨mem_of_mem_erase (in_inside.mp h).1,mem_of_mem_erase (in_inside.mp h).2⟩)
    simp [hybrid,hi,hi']

/-- The bound on the interpolation problem is independent of the order of the graph. -/
def Good (d m : ℕ) := ∀ t : ℕ, t < 2*d → Interpolates (Fin t) d m

theorem lift_star {g : Slot G d → ℝ} {W : Edge G → Config n d} (σ : Slot G d → Bool)
    {S : Finset (Fin n)} {v : Fin n} (hm : Good d m) (lt : (fan G S v).card < 2*d)
    (hw : ∃ x, (test W (hybrid g m σ (S.erase v) x)).det ≠ 0) :
    ∃ x, (test W (hybrid g m σ S x)).det ≠ 0 := by
  let T := fan G S v
  let e : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let b := fun j => other v (e j).val
  have hb : Injective b := by
    intro i j he
    apply e.injective
    apply Subtype.ext
    apply edge_inj
    rw [pair_other (mem_filter.mp (e i).property).2,pair_other (mem_filter.mp (e j).property).2]
    exact congrArg (fun w => s(v,w)) he
  let U := {x | (test W (hybrid g m σ (S.erase v) x)).det ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (test_continuous _ _ _ _ _) continuous_const
  obtain ⟨x,hx,z,hz⟩ := common_samples (hm T.card lt) hb ho hw
  let q := fun i => hybrid g m σ S (update x v (z i))
  let u := fun j k => scaleStar v m σ (e j) k
  have hu : ∀ j k, u j k ≠ 0 := by
    intro j k
    unfold u scaleStar
    split_ifs <;> simp
  obtain ⟨i,hi⟩ := star_replace W T e (g := hybrid g m σ (S.erase v) x) hx hz q u hu
    (fun i _ hf => off_entry hf g σ x (z i))
    (fun i j => star_entry (e j).property g σ x (z i))
  exact ⟨update x v (z i),hi⟩

theorem signed_witness [NeZero d] (hm : Good d m) {g : Slot G d → ℝ}
    {W : Edge G → Config n d} (hw : (test W g).det ≠ 0) (σ : Slot G d → Bool) :
    ∃ x, (test W (signedPower m σ x)).det ≠ 0 := by
  have H (S : Finset (Fin n)) : ∃ x, (test W (hybrid g m σ S x)).det ≠ 0 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl|hs
      · have e : hybrid g m σ ∅ 0 = g := by funext i; simp [hybrid,inside]
        exact ⟨0,by rwa [e]⟩
      obtain ⟨v,hv,lt⟩ := low_fan (g := g) ⟨W,hw⟩ hs
      exact lift_star σ hm lt (ih _ (erase_ssubset hv))
  obtain ⟨x,hx⟩ := H univ
  have e : hybrid g m σ univ x = signedPower m σ x := by funext i; simp [hybrid,inside]
  exact ⟨x,by rwa [e] at hx⟩


theorem eventually_good (d : ℕ) : ∀ᶠ m : ℕ in atTop, Good d m := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ t : Fin (2*d), Interpolates (Fin t.val) d m :=
    eventually_all.mpr fun t => eventually_interpolates (Fin t.val) d
  exact h.mono fun _ hm t ht => hm ⟨t,ht⟩

theorem good_independent [NeZero d] (hm : Good d m) {x : Config n d}
    (hx : AlgebraicGeneric x) : IndependentAt G ((m:ℝ)+1) x ↔ Forests G d := by
  refine ⟨necessary_forests,?_⟩
  intro hf
  obtain ⟨g,W,hw⟩ := forest_formal hf
  obtain ⟨y,hy⟩ := signed_witness hm hw (signs G m x)
  exact generic_independent_of_witness m hx y ⟨W,hy⟩

theorem good_rigidity [NeZero n] [NeZero d] (hm : Good d m) {x : Config n d}
    (hx : AlgebraicGeneric x) : InfRigid G ((m:ℝ)+1) x ↔ Packs G d := by
  refine ⟨infRigid_packs,?_⟩
  intro ht
  obtain ⟨H,le,g,⟨W,hw⟩,kill⟩ := tree_weights ht
  obtain ⟨y,hy⟩ := signed_witness hm hw (signs H m x)
  exact InfRigid.mono (H := H)
    (generic_infRigid_of_witness 0 m hx y (kills_transfer kill hw hy)) le

/-- Uniform over all graph sizes. The finite exceptional set depends only on d. -/
theorem uniform_dimension (d : ℕ) [NeZero d] :
    ∃ M : ℕ, ∀ p : ℝ, 1 < p → (∀ m : ℕ, m < M → p ≠ (m:ℝ)+1) →
      ∀ (n : ℕ) [NeZero n] (G : Graph n) (x : Config n d), PGeneric p x →
        (IndependentAt G p x ↔ Forests G d) ∧
        (InfRigid G p x ↔ Packs G d) ∧ (Packs G d → Local G p x) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_good d)
  refine ⟨M,?_⟩
  intro p hp h n _ G x hx
  by_cases z : ∃ z : ℤ, p = z
  · obtain ⟨m,rfl⟩ := integer_form hp z
    have hm := hM m (le_of_not_gt (fun he => h m he rfl))
    have ha := algebraic_of_pGeneric hx
    exact ⟨good_independent hm ha,good_rigidity hm ha,
      fun ht => ((good_rigidity hm ha).mpr ht).localRigidity hp hx.strict 0⟩
  · have hi : ∀ z : ℤ, p ≠ z := fun t e => z ⟨t,e⟩
    exact ⟨generic_independent_nonint hp hi hx,generic_infRigid_nonint hp hi hx,
      generic_local_of_packs hp hi hx⟩

end Rigidity.Four
