module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorSpecialize

@[expose] public section

/-! Specializing just the centre can lower the rank of a star on any
space cut out by old edges and old correction conditions. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S : Finset (Fin n)} {p : Config n 2} {u : Config n 3}
  {F : Pairs n} {v : Fin n}

def incident (N : Finset (Fin n)) (v : Fin n) (p : Config n 2) :
    Config n 3 →ₗ[ℝ] (N → ℝ) where
  toFun u i := rate p u v i
  map_add' := by
    intro u z
    funext e
    simp only [rate,Pi.add_apply,add_sub_add_comm,dotProduct_add]
  map_smul' := by
    intro a u
    funext e
    simp only [rate,Pi.smul_apply,← smul_sub,dotProduct_smul,RingHom.id_apply]

def augmented (F : Pairs n) (S N : Finset (Fin n)) (v : Fin n) : Finset (Link n) :=
  links F S ∪ N.image (fun i => (false,v,i))

lemma linked (p : Config n 2) (S N : Finset (Fin n)) (v : Fin n) (F : Pairs n) :
    LinearMap.ker (linkMap (augmented F S N v) p) =
      LinearMap.ker (linkMap (links F S) p) ⊓ LinearMap.ker ((incident N v p).comp (forget n)) := by
  ext u
  simp only [Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨funext fun e => congrFun h ⟨e,mem_union_left _ e.property⟩,
      funext fun i => congrFun h ⟨(false,v,i),mem_union_right _ (mem_image.mpr ⟨i,i.property,rfl⟩)⟩⟩
  rintro ⟨h,k⟩
  funext e
  obtain ⟨e,he⟩ := e
  rcases mem_union.mp he with m|m
  · exact congrFun h ⟨e,m⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  exact congrFun k ⟨i,hi⟩

lemma link_cost (fs : F ⊆ pairs V) (p : Config n 2) (S N : Finset (Fin n)) (v : Fin n) :
    finrank ℝ ((flex p F ⊓ mark p S).map (incident N v p)) +
      finrank ℝ (LinearMap.ker (linkMap (augmented F S N v) p)) =
      finrank ℝ (LinearMap.ker (linkMap (links F S) p)) := by
  rw [← forget_range fs,← Submodule.map_comp,linked]
  exact map_null _ _

lemma update_old (fs : F ⊆ pairs (V.erase v)) (no : v ∉ S) (y : Point 2) :
    linkMap (links F S) (Function.update p v y) = linkMap (links F S) p := by
  apply LinearMap.ext; intro u; funext e
  have ne : e.val.2.1 ≠ v ∧ e.val.2.2 ≠ v := by
    obtain ⟨e,he⟩ := e
    rcases mem_union.mp he with m|m
    · obtain ⟨a,h,rfl⟩ := mem_image.mp m
      obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp (fs h)).1
      exact ⟨(mem_erase.mp i).1,(mem_erase.mp j).1⟩
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := mem_product.mp h
    exact ⟨fun k => no (k ▸ a),fun k => no (k ▸ b)⟩
  simp [linkMap,ne.1,ne.2]

lemma specialize (hp : AlgebraicGeneric p) (fs : F ⊆ pairs (V.erase v)) (no : v ∉ S)
    (N : Finset (Fin n)) (y : Point 2) :
    finrank ℝ ((flex p F ⊓ mark p S).map (incident N v (Function.update p v y))) ≤
      finrank ℝ ((flex p F ⊓ mark p S).map (incident N v p)) := by
  let q := Function.update p v y
  have a := link_cost fs p S N v
  have b := link_cost fs q S N v
  have eq : linkMap (links F S) q = linkMap (links F S) p := update_old fs no _
  rw [← forget_range fs S q,eq,forget_range fs S p] at b
  have z := links_max hp q (augmented F S N v)
  have h := (linkMap (augmented F S N v) q).finrank_range_add_finrank_ker
  have k := (linkMap (augmented F S N v) p).finrank_range_add_finrank_ker
  change finrank ℝ ((flex p F ⊓ mark p S).map (incident N v q)) ≤ _
  omega

end Rigidity.E3.Cofactor
