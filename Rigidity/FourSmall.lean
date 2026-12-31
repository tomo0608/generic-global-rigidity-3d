module

public import Rigidity.FourCone
public import Rigidity.Synthesis

@[expose] public section

open Function Matrix Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Rigidity.Four
variable {n d m : ℕ} {G : Graph n} {x : Config n d} {p : ℝ}

theorem bound_edges (G : Graph n) : Fintype.card (Edge G) ≤ n.choose 2 := by
  let T := (⊤ : Graph n).edgeFinset
  have eq : T.card = n.choose 2 := by
    unfold T
    rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  rw [← eq,← card_univ]
  apply card_le_card_of_injOn (fun e : Edge G => s(src e,dst e))
  · intro a _
    exact mem_edgeFinset.mpr a.property.1.ne
  · exact fun _ _ _ _ h => edge_inj h

lemma surj_of_small (g : Slot G d → ℝ) (o : Fin n) (h : Rigid g)
    (le : Fintype.card (Edge G) + d ≤ n * d) : FullRows g := by
  let L := (pinnedMatrix o g).mulVecLin
  have inj : Injective L := (pinned_iff o g).mpr h
  have surj : Surjective L := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [LinearMap.finrank_range_of_inj inj]
    simpa only [Index,Module.finrank_pi,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_fin] using le
  apply fullRows_iff_surjective.mpr
  intro r
  obtain ⟨u,hu⟩ := surj (Sum.elim r (fun _ => 0))
  let w : Config n d := fun i k => u (i,k)
  change pinnedMatrix o g *ᵥ flat w = _ at hu
  rw [pinned_apply] at hu
  exact ⟨w,funext fun e => congrFun hu (.inl e)⟩

theorem complete_full [NeZero d] (hm : 2 ≤ m) (hn : n = 2*d) (σ : Slot (⊤ : Graph n) d → Bool)
    (hx : AlgebraicGeneric x) : FullRows (signedPower m σ x) := by
  have pos := NeZero.pos d
  apply surj_of_small _ ⟨0,by omega⟩ (complete_signed hm hn σ hx)
  apply le_trans (Nat.add_le_add_right (bound_edges _) d)
  rw [Nat.choose_two_right, Nat.mul_sub, Nat.mul_one,hn]
  have h : 2*d*(2*d) = 2*(2*d*d) := by ring
  rw [h]
  have k : d ≤ 2*d*d := Nat.le_mul_of_pos_left d (by omega)
  omega

lemma small_witness [NeZero d] (hm : 2 ≤ m) (σ : Slot G d → Bool)
    (S : Finset (Fin n)) (hS : S.card ≤ 2*d)
    (sub : ∀ e : Edge G, src e ∈ S ∧ dst e ∈ S) :
    ∃ z : Config n d, FullRows (signedPower m σ z) := by
  let j : ↥S → Fin (2*d) := fun i => Fin.castLE hS ((S.orderIsoOfFin rfl).symm i)
  have mono : StrictMono j := fun _ _ h =>
    (Fin.castLE_lt_castLE_iff hS).mpr ((S.orderIsoOfFin rfl).symm.strictMono h)
  let f : Fin n → Fin (2*d) := extend Subtype.val j (fun _ => 0)
  have hf (i) (hi : i ∈ S) : f i = j ⟨i,hi⟩ :=
    Subtype.val_injective.extend_apply j _ ⟨i,hi⟩
  have hi (i l) (a : i ∈ S) (b : l ∈ S) (e : f i = f l) : i = l := by
    rw [hf i a,hf l b] at e
    exact congrArg Subtype.val (mono.injective e)
  have lt (e : Edge G) : f (src e) < f (dst e) := by
    rw [hf _ (sub e).1,hf _ (sub e).2]
    exact mono (show (⟨src e,(sub e).1⟩ : ↥S) < ⟨dst e,(sub e).2⟩ from e.property.1)
  let E : Edge G → Edge (⊤ : Graph (2*d)) := fun e => ⟨(f (src e),f (dst e)),lt e,(lt e).ne⟩
  have einj : Injective E := by
    intro e l eq
    exact Subtype.ext (Prod.ext
      (hi _ _ (sub e).1 (sub l).1 (congrArg src eq))
      (hi _ _ (sub e).2 (sub l).2 (congrArg dst eq)))
  let τ := fun i : Slot (⊤ : Graph (2*d)) d =>
    extend E (fun e => σ (e,i.2)) (fun _ => false) i.1
  have hτ (e k) : τ (E e,k) = σ (e,k) := einj.extend_apply _ _ e
  obtain ⟨y,hy⟩ := (dense_algebraic (2*d) d).nonempty
  have full := fullRows_iff_surjective.mp (complete_full hm rfl τ (x := y) hy)
  refine ⟨y ∘ f,fullRows_iff_surjective.mpr ?_⟩
  intro r
  obtain ⟨w,hw⟩ := full (extend E r 0)
  refine ⟨w ∘ f,?_⟩
  funext e
  have he := congrFun hw (E e)
  rw [einj.extend_apply] at he
  rw [← he]
  simp only [rate,signedPower,hτ]
  rfl

theorem small_independent [NeZero d] (hm : 2 ≤ m) (hn : n ≤ 2*d)
    (hx : AlgebraicGeneric x) : IndependentAt G ((m:ℝ)+1) x := by
  obtain ⟨y,hy⟩ := small_witness hm (signs G m x) univ (by simpa using hn)
    (fun e => ⟨mem_univ _,mem_univ _⟩)
  exact generic_independent_of_witness m hx y hy


theorem small_all [NeZero d] [NeZero n] (hp : 1 < p) (hne : p ≠ 2)
    (hn : n ≤ 2*d) (hx : PGeneric p x) : Characterization G p x := by
  rcases regular_generic hp hx with ⟨_,hs⟩|⟨ha,m,rfl⟩
  · exact ⟨generic_independent_nonint hp hs hx,generic_infRigid_nonint hp hs hx,
      generic_local_nonint hp hs hx⟩
  · have hm : 2 ≤ m := by
      by_contra! lt
      interval_cases m <;> (first | (norm_num at hp; done) | norm_num at hne)
    have ind (H : Graph n) : IndependentAt H ((m:ℝ)+1) x := small_independent hm hn ha
    have iff : InfRigid G ((m:ℝ)+1) x ↔ Packs G d :=
      ⟨InfRigid.packs,rigid_of_independence fun H _ => ind H⟩
    exact ⟨⟨necessary_forests,fun _ => ind G⟩,iff,(integer_local_iff m hm ha).trans iff⟩

end Rigidity.Four
