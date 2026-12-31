module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadTransfer

@[expose] public section

/-! Quadrics on two five-sets. At a common label, opposite fits give
a singular point, which compensates for the repeated evaluation. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}

lemma polar_comm (A : Mat4) (x y : Point 4) :
    x ⬝ᵥ polar A y = y ⬝ᵥ polar A x := by rw [polar_eval,polar_eval,add_comm]

lemma singular_two (hp : AlgebraicGeneric p) (sz : B.card = 5)
    (hi : i ∈ B) (hj : j ∈ B) (ne : i ≠ j) (zi : polar A (p i) = 0) (zj : polar A (p j) = 0)
    (zero : ∀ k ∈ B, quadratic A (p k) = 0) : Aᵀ = -A := by
  let D := B \ {i,j}
  have dc : D.card = 3 := triple sz hi hj ne
  have dim {x y} (hx : x ∈ D) (hy : y ∈ D) (d : x ≠ y) : 4 ≤ ({i,j,x,y} : Finset _).card := by
    have z := (mem_sdiff.mp hx).2
    have e := (mem_sdiff.mp hy).2
    simp only [mem_insert,mem_singleton,not_or] at z e
    simp [ne,Ne.symm z.1,Ne.symm z.2,Ne.symm e.1,Ne.symm e.2,d]
  have diag {x} (hx : x ∈ D) : p x ⬝ᵥ polar A (p x) = 0 := by
    rw [polar_eval]
    have z : p x ⬝ᵥ A *ᵥ p x = 0 := zero _ (mem_sdiff.mp hx).1
    rw [z,add_zero]
  have kill {x y} (hx : x ∈ D) (hy : y ∈ D) (d : x ≠ y)
      (z : p y ⬝ᵥ polar A (p x) = 0) : polar A (p x) = 0 := by
    apply orthogonal_four hp (dim hx hy d) _
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl
    · rw [polar_comm,zi,dotProduct_zero]
    · rw [polar_comm,zj,dotProduct_zero]
    · exact diag hx
    exact z
  have finish {x y} (hx : x ∈ D) (hy : y ∈ D) (d : x ≠ y)
      (z : p y ⬝ᵥ polar A (p x) = 0) : Aᵀ = -A := by
    have zx := kill hx hy d z
    have zy := kill hy hx d.symm ((polar_comm _ _ _).trans z)
    have h : A + Aᵀ = (0 : Mat4) := by
      apply fits_eq hp (dim hx hy d) (q := 0)
      · intro k hk
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl|rfl|rfl|rfl
        · exact zi.symm
        · exact zj.symm
        · exact zx.symm
        exact zy.symm
      intro k _
      simp
    exact eq_neg_of_add_eq_zero_right h
  apply Classical.byContradiction
  intro bad
  have nz {x y} (hx : x ∈ D) (hy : y ∈ D) (d : x ≠ y) : p y ⬝ᵥ polar A (p x) ≠ 0 :=
    fun e => bad (finish hx hy d e)
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < D.card by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((D.erase x).erase y).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩),card_erase_of_mem hx,dc]; decide)
  obtain ⟨zy,h⟩ := mem_erase.mp hz
  obtain ⟨zx,hd⟩ := mem_erase.mp h
  let g := p y ⬝ᵥ polar A (p x)
  let l := p x ⬝ᵥ polar A (p z)
  let r := p y ⬝ᵥ polar A (p z)
  have t : g • polar A (p z) - l • polar A (p y) - r • polar A (p x) = 0 := by
    apply orthogonal_four hp (dim hx hy xy) _
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rcases hk with rfl|rfl|rfl|rfl
    · simp only [polar_comm A (p k),zi,dotProduct_zero,mul_zero,sub_zero]
    · simp only [polar_comm A (p k),zj,dotProduct_zero,mul_zero,sub_zero]
    · rw [diag hx,polar_comm A (p k) (p y)]
      unfold g l; ring
    rw [diag hy]
    unfold g r; ring
  have a := congrArg (fun u => p z ⬝ᵥ u) t
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,diag hd,dotProduct_zero,
    polar_comm A (p z) (p x),polar_comm A (p z) (p y)] at a
  apply mul_ne_zero (nz hd hx zx) (nz hd hy zy)
  unfold l r at a
  linarith

lemma opposite_skew (hp : AlgebraicGeneric p) (bs : B.card = 5) (ds : D.card = 5)
    (zero : ∀ i ∈ B ∪ D, quadratic A (p i) = 0)
    (both : ∀ i ∈ B ∩ D, polar A (p i) = 0) : Aᵀ = -A := by
  have h := card_union_add_card_inter B D
  by_cases big : 10 ≤ (B ∪ D).card
  · obtain ⟨x,a,hx,nz,e⟩ := normalized_generic hp
    apply ten_skew hx nz big
    rwa [← e]
  by_cases many : 1 < (B ∩ D).card
  · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
    exact singular_two hp bs (mem_inter.mp hi).1 (mem_inter.mp hj).1 ne (both _ hi)
      (both _ hj) (fun k hk => zero _ (mem_union_left _ hk))
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (B ∩ D).card by omega)
  have hu : i ∈ B ∪ D := mem_union_left _ (mem_inter.mp hi).1
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((B ∪ D).erase i).card by rw [card_erase_of_mem hu]; omega)
  apply nine_skew hp (by omega : (B ∪ D).card = 9) hu (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm zero
  rw [add_comm,← polar_eval,both _ hi,dotProduct_zero]

end Rigidity.E3.Bad
