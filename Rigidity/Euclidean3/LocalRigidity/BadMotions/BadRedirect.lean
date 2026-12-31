module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadType
public import Rigidity.Euclidean3.FivePoints.FiveProofSpace

@[expose] public section

/-! Secondary maximization for JT Claim 6.5. Rerouting a star towards
the marked vertices preserves the edge count. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star

def weight (G : Graph n) (V S : Finset (Fin n)) :=
  ∑ i ∈ V, (nbr G S i).card

structure Best (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) : Prop
    extends Minimal G V S p where
  maximum : ∀ J, Minimal J V S p → weight J V S ≤ weight G V S

lemma best_exists (c : Minimal G V S p) : ∃ J, Best J V S p := by
  letI : Finite (Graph n) := Finite.of_injective (fun H : Graph n => H.Adj)
    (by intro H J eq; ext a b; change H.Adj = J.Adj at eq; rw [eq])
  letI := Fintype.ofFinite (Graph n)
  let T := (univ : Finset (Graph n)).filter fun H => Minimal H V S p
  obtain ⟨J,h,max⟩ := exists_max_image T (fun H => weight H V S) ⟨G,mem_filter.mpr ⟨mem_univ _,c⟩⟩
  exact ⟨J,(mem_filter.mp h).2,fun H k => max H (mem_filter.mpr ⟨mem_univ _,k⟩)⟩

def redirect (G : Graph n) (V S : Finset (Fin n)) (v : Fin n) : Graph n :=
  restrict G (V.erase v) ⊔ SimpleGraph.fromRel (fun i j => i = v ∧ j ∈ S)

lemma redirect_old (G : Graph n) (V S : Finset (Fin n)) (v : Fin n) :
    restrict (redirect G V S v) (V.erase v) = restrict G (V.erase v) := by
  ext i j
  refine ⟨fun h => ?_,fun h => ⟨h.1,h.2.1,.inl h⟩⟩
  rcases h.2.2 with e|e
  · exact e
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp e).2 with g|g
  · exact False.elim ((mem_erase.mp h.1).1 g.1)
  exact False.elim ((mem_erase.mp h.2.1).1 g.1)

lemma redirect_nbr (G : Graph n) (sub : S ⊆ V) (out : v ∉ S) :
    nbr (redirect G V S v) V v = S := by
  ext i
  constructor
  · intro h
    rcases (mem_filter.mp h).2 with e|e
    · exact False.elim (notMem_erase _ _ e.1)
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp e).2 with g|g
    · exact g.2
    exact False.elim (out g.2)
  intro h
  exact mem_filter.mpr ⟨sub h,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨fun e => out (e.symm ▸ h),.inl ⟨rfl,h⟩⟩)⟩

lemma remove_count (G : Graph n) (hv : v ∈ V) :
    (edges G (V.erase v)).card + (nbr G V v).card = (edges G V).card := by
  rw [← star_complement,← star_card hv]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

lemma redirect_count (c : Minimal G V S p) (hv : v ∈ V) (five : Five G V S v) :
    (edges (redirect G V S v) V).card + 7 = 3 * V.card := by
  have eq : edges (redirect G V S v) (V.erase v) = edges G (V.erase v) := by
    ext ⟨i,j⟩
    simp only [edges,pairs,mem_filter,mem_product]
    refine ⟨fun h => ?_,fun h => ⟨h.1,.inl ⟨h.1.1.1,h.1.1.2,h.2⟩⟩⟩
    exact ⟨h.1,(show (restrict G (V.erase v)).Adj i j by
      rw [← redirect_old G V S v]; exact ⟨h.1.1.1,h.1.1.2,h.2⟩).2.2⟩
  rw [← remove_count _ hv,eq,redirect_nbr _ c.sub five.1,c.size,← five.2,remove_count _ hv]
  exact c.count

lemma redirect_weight (c : Minimal G V S p) (hv : v ∈ V) (five : Five G V S v)
    (hw : w ∈ nbr G V v) (out : w ∉ S) : weight G V S < weight (redirect G V S v) V S := by
  have eq : nbr (redirect G V S v) S v = S := by
    ext i
    constructor
    · exact fun h => (mem_filter.mp h).1
    intro hi
    exact mem_filter.mpr ⟨hi,(mem_filter.mp (show i ∈ nbr (redirect G V S v) V v by
      rw [redirect_nbr _ c.sub five.1]; exact hi)).2⟩
  apply sum_lt_sum
  · intro i hi
    by_cases iv : i = v
    · rw [iv,eq]; exact card_filter_le _ _
    apply card_le_card
    intro j hj
    obtain ⟨k,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨k,.inl ⟨mem_erase.mpr ⟨iv,hi⟩,mem_erase.mpr
      ⟨fun h => five.1 (h ▸ k),c.sub k⟩,e⟩⟩
  refine ⟨v,hv,?_⟩
  have small := card_lt_card (show nbr G S v ⊂ nbr G V v from
    ⟨filter_subset_filter _ c.sub,fun h => out (mem_filter.mp (h hw)).1⟩)
  rw [eq,c.size,← five.2]
  exact small

end Rigidity.E3.Bad
