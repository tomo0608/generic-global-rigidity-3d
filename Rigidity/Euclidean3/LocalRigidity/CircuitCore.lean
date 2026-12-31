module

public import Rigidity.Euclidean3.Covers.Flat
public import Rigidity.Euclidean3.Elimination.Freedom
public import Rigidity.Euclidean3.Covers.NoBlocks

@[expose] public section

/-! Extract a minimal dependent set through any edge whose removal
preserves rank. The rank is one less than its size. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V : Finset (Fin n)} {F C : Pairs n} {e : Fin n × Fin n}

lemma circuit_core (fs : F ⊆ pairs V) (he : e ∈ F)
    (nc : euclideanRank V (F.erase e) = euclideanRank V F) :
    ∃ C ⊆ F, e ∈ C ∧ euclideanRank V C + 1 = C.card ∧
      ∀ f ∈ C, euclideanRank V (C.erase f) = euclideanRank V C := by
  obtain ⟨B,bs,ind,r⟩ := (euclidean_matroid V).basis (Subset.trans (erase_subset e F) fs)
  have out : e ∉ B := fun m => (mem_erase.mp (bs m)).1 rfl
  have bf := Subset.trans bs (erase_subset e F)
  have s := insert_subset he bf
  let T := (insert e B).powerset.filter fun X => euclideanRank V X < X.card
  have dep : insert e B ∈ T := by
    have h := rank_inc s fs
    apply mem_filter.mpr
    rw [card_insert_of_notMem out]
    exact ⟨mem_powerset.mpr (Subset.refl _),by omega⟩
  obtain ⟨C,mc,minC⟩ := exists_min_image T card ⟨_,dep⟩
  obtain ⟨sub,lt⟩ := mem_filter.mp mc
  have cb := mem_powerset.mp sub
  have cf := Subset.trans cb s
  have cs := Subset.trans cf fs
  have ec : e ∈ C := by
    apply by_contra; intro absent
    exact lt.ne (independent_sub (Subset.trans bf fs) ind (fun i hi =>
      (mem_insert.mp (cb hi)).resolve_left (fun eq => absent (eq ▸ hi))))
  have er (f) (hf : f ∈ C) :
      euclideanRank V C + 1 = C.card ∧ euclideanRank V (C.erase f) = euclideanRank V C := by
    have u := rank_inc (erase_subset f C) cs
    have a : ¬ euclideanRank V (C.erase f) < (C.erase f).card := by
      intro k
      exact not_le_of_gt (card_erase_lt_of_mem hf) (minC _ (mem_filter.mpr
        ⟨mem_powerset.mpr (Subset.trans (erase_subset f C) cb),k⟩))
    rw [card_erase_of_mem hf] at a
    omega
  exact ⟨C,cf,ec,(er e ec).1,fun f hf => (er f hf).2⟩

lemma small_radial {v : Fin n} {W : Finset (Fin n)} (away : v ∉ W)
    (size : W.card ≤ 3) (b : Fin n → ℝ) :
    ∃ p : Config n 3, AlgebraicGeneric p ∧ ∃ z : Point 3, ∀ i ∈ W, (p i - p v) ⬝ᵥ z = b i := by
  obtain ⟨q,hq⟩ := generic_exists (n+4)
  let j : Fin n ↪ Fin (n+4) := Fin.castAddEmb 4
  let p : Config n 3 := fun i => q (j i)
  have hp : AlgebraicGeneric p := hq.comp (fun x : Fin n × Fin 3 => (j x.1,x.2))
    (fun _ _ e => Prod.ext (j.injective (congrArg Prod.fst e)) (congrArg (fun p : Fin (n+4) × Fin 3 => p.2) e))
  have sub : W.map j ⊆ univ.erase (j v) := by
    intro i m
    exact mem_erase.mpr ⟨by rintro rfl; exact away ((mem_map' j).mp m),mem_univ _⟩
  obtain ⟨Y,ws,ys,sz⟩ := exists_subsuperset_card_eq sub (by simpa using size : (W.map j).card ≤ 3)
    (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
  let t := (equivFinOfCardEq sz).symm
  let f := fun k => (t k).val
  have unit := frame_unit hq (j v) f (fun _ _ h => t.injective (Subtype.ext h))
    (fun k => (mem_erase.mp (ys (t k).property)).1)
  obtain ⟨z,hz⟩ := mulVec_surjective_iff_isUnit.mpr unit (fun k => Function.extend j b 0 (f k))
  refine ⟨p,hp,z,fun i hi => ?_⟩
  obtain ⟨k,hk⟩ := t.surjective ⟨j i,ws (mem_map_of_mem j hi)⟩
  have h : f k = j i := congrArg Subtype.val hk
  have eq : (q (f k) - q (j v)) ⬝ᵥ z = Function.extend j b 0 (f k) := congrFun hz k
  rw [h,j.injective.extend_apply] at eq
  exact eq

end Rigidity.E3
