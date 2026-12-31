module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadTrap

@[expose] public section

/-! If adding the edge between the two active points is exceptional,
replace the third pinned point by one of the deleted labels. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star
variable {W : Finset (Fin n)}

lemma along_line (hp : AlgebraicGeneric p) (dc : D.card = 3) (ad : a ∉ D)
    {x z : Point 4} (nz : z ≠ 0) (f : ∀ i ∈ D, p i ⬝ᵥ z = 0) (g : ∀ i ∈ D, p i ⬝ᵥ x = 0) :
    ∃ t : ℝ, x = t • z := by
  have sz : 4 ≤ (insert a D).card := by rw [card_insert_of_notMem ad,dc]
  have l : p a ⬝ᵥ z ≠ 0 := fun h => nz (orthogonal_four hp sz _
    (fun i hi => (mem_insert.mp hi).elim (fun e => e.symm ▸ h) (fun k => f _ k)))
  refine ⟨p a ⬝ᵥ x / (p a ⬝ᵥ z),sub_eq_zero.mp (orthogonal_four hp sz _ ?_)⟩
  intro i hi
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rcases mem_insert.mp hi with rfl|k
  · rw [div_mul_cancel₀ _ l,sub_self]
  rw [g _ k,f _ k,mul_zero,sub_zero]

namespace Trap
variable (s : Trap H W D p a b ρ)
include s

lemma impossible (c : Minimal G V S p) (out : v ∉ W) (less : W.card + 1 < V.card) : False := by
  obtain ⟨z,nz,f,hz⟩ := s.exceptional c (by omega)
  obtain ⟨i,hi,j,hj,ij,choose⟩ := s.choose_two
  let E : Finset (Fin n) := {i,j}
  have es : E ⊆ D := insert_subset hi (singleton_subset_iff.mpr hj)
  have ec : E.card = 2 := by simp [E,ij]
  have ae : a ∉ E := fun h => s.ad (es h)
  have be : b ∉ E := fun h => s.bd (es h)
  let X := insert a (insert b E)
  have xs : X ⊆ W := insert_subset s.ha (insert_subset s.hb (Subset.trans es s.ds))
  have xc : X.card = 4 := by simp [X,ae,be,s.ne,ec]
  let D' := insert v E
  have ve : v ∉ E := fun h => out (s.ds (es h))
  have dc : D'.card = 3 := by simp [D',ve,ec]
  have av : a ≠ v := fun e => out (e ▸ s.ha)
  have bv : b ≠ v := fun e => out (e ▸ s.hb)
  let U := insert v W
  have vu : v ∈ U := mem_insert_self _ _
  have eu : U.erase v = W := erase_insert out
  have un : U.card < V.card := by rw [show U = _ from rfl,card_insert_of_notMem out]; exact less
  have ds : D' ⊆ U := insert_subset_insert _ (Subset.trans es s.ds)
  let J := redirect H U X v
  have no : v ∉ X := fun h => out (xs h)
  have eq : nbr J U v = X := redirect_nbr _ (Subset.trans xs (subset_insert _ _)) no
  have old : restrict J (U.erase v) = restrict H W := (redirect_old H U X v).trans (by rw [eu])
  have inc (r) (m : Motion (restrict J U) p r) : Motion (restrict H W) p r := by
    rw [← old]; exact restrict_motion m v
  have edge (r) (m : Motion (restrict J U) p r) (k) (hk : k ∈ X) : sigma p r v k = 0 :=
    m.2 _ _ ⟨vu,mem_filter.mp (show k ∈ nbr J U v by rw [eq]; exact hk)⟩
  have fixed (k) (hk : k ∈ D') (l) (hl : l ∈ D') (ne : k ≠ l) :
      FixedPair (motions J U p) p k l := by
    intro r m
    rcases mem_insert.mp hk with rfl|k'
    · exact edge r m _ (mem_insert_of_mem (mem_insert_of_mem ((mem_insert.mp hl).resolve_left ne.symm)))
    rcases mem_insert.mp hl with rfl|l'
    · simpa only [sigma,add_comm] using edge r m _ (mem_insert_of_mem (mem_insert_of_mem k'))
    exact s.fixed _ (es k') _ (es l') ne r (inc _ m)
  have ab (r) (mr : Motion (restrict H W) p r) : sigma p r a b = 0 := by
    obtain ⟨t,mt,pt,same⟩ := pin s.hp s.dc s.ad s.fixed mr
    obtain ⟨u,k⟩ := along_line s.hp s.dc s.ad nz f (fun _ hi => s.diff_vanish mt pt hi)
    have e := diff_cross (a := a) (b := b) (ρ := ρ) mt
    rw [k,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,hz,
      mul_left_comm u ρ,sub_self,same] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr s.nz)
  have rat (r) (mr : Motion (restrict J U) p r) (pr : Pinned D' r) : r b = ρ • r a := by
    let x := r b - ρ • r a
    have h (k) (hk : k ∈ E) : p k ⬝ᵥ x = 0 := by
      have e := s.rat _ (inc r mr) k (es hk)
      simp only [sigma,pr _ (mem_insert_of_mem hk),dotProduct_zero,add_zero] at e
      rw [show x = _ from rfl,dotProduct_sub,dotProduct_smul,smul_eq_mul,e,sub_self]
    have av' := edge _ mr a (mem_insert_self _ _)
    have bv' := edge _ mr b (mem_insert_of_mem (mem_insert_self _ _))
    simp only [sigma,pr _ (mem_insert_self _ _),dotProduct_zero,add_zero] at av' bv'
    have hv : p v ⬝ᵥ x = 0 := by
      rw [show x = _ from rfl,dotProduct_sub,dotProduct_smul,smul_eq_mul,av',bv',mul_zero,sub_zero]
    have bn := diff_cross (a := a) (b := b) (ρ := ρ) (inc r mr)
    rw [ab r (inc r mr),mul_zero] at bn
    have hx : p b ⬝ᵥ x = ρ * (p a ⬝ᵥ x) := sub_eq_zero.mp bn
    have nz' : p a ⬝ᵥ z ≠ 0 := fun e => nz (orthogonal_four s.hp
      (show 4 ≤ (insert a D).card by rw [card_insert_of_notMem s.ad,s.dc]) _
      (fun k hk => (mem_insert.mp hk).elim (fun l => l.symm ▸ e) (fun h => f _ h)))
    let u := p a ⬝ᵥ x / (p a ⬝ᵥ z)
    have k : x - u • z = 0 := by
      apply orthogonal_four s.hp xc.ge _
      intro k hk
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
      rcases mem_insert.mp hk with rfl|g
      · rw [div_mul_cancel₀ _ nz',sub_self]
      rcases mem_insert.mp g with rfl|l
      · rw [hx,hz,mul_left_comm u ρ,div_mul_cancel₀ _ nz',sub_self]
      rw [h k l,f _ (es l),mul_zero,sub_zero]
    have vd : v ∉ D := fun h => out (s.ds h)
    apply sub_eq_zero.mp
    apply orthogonal_four s.hp (show 4 ≤ (insert v D).card by rw [card_insert_of_notMem vd,s.dc]) _
    intro l hl
    rcases mem_insert.mp hl with rfl|g
    · exact hv
    change p l ⬝ᵥ x = 0
    rw [sub_eq_zero.mp k,dotProduct_smul,f l g,smul_zero]
  obtain ⟨L,g⟩ := interpolation s.hp xc
  obtain ⟨q,mq,t,act⟩ := choose (second p v L)
  have m : Motion (restrict J (U.erase v)) p q := by rw [old]; exact mq
  have x := extend m (B := X) (by rw [eq]) (g q) t
  have ad : a ∉ D' := by simp [D',av,ae]
  have bd : b ∉ D' := by simp [D',bv,be]
  obtain ⟨r,mr,pr,same⟩ := pin s.hp dc ad fixed x
  have za := c.pin_forbidden un dc ds (mem_insert_of_mem s.ha) (mem_insert_of_mem s.hb) s.ne
    ad bd s.nz fixed rat mr pr
  have kill (k) (hk : k ∈ E) : sigma p q k b = 0 := by
    have kv : k ≠ v := fun e => ve (e ▸ hk)
    have e := same k b
    simp only [sigma,Function.update_of_ne kv,Function.update_of_ne bv,pr _ (mem_insert_of_mem hk),
      rat r mr pr,za,smul_zero,dotProduct_zero,add_zero] at e
    exact e.symm
  exact act.elim (fun a => a (kill i (by simp [E]))) (fun a => a (kill j (by simp [E])))

end Trap
end Rigidity.E3.Bad
