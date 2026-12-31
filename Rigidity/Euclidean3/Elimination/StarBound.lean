module

public import Rigidity.Euclidean3.Geometry.Polar

@[expose] public section

/-! An old graph containing the cross pairs can gain at most four
ranks from a star. Redundancy thus forces each uncovered singleton of
a sharp flat cover to be a cross pair. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G T : Graph n} {V W A : Finset (Fin n)} {v i j : Fin n}
  {F : Pairs n} {p : Config n 3}

lemma relative_upper {X Y Z U : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] [AddCommGroup U] [Module ℝ U]
    (f : X →ₗ[ℝ] Y) (g : X →ₗ[ℝ] Z) (h : X →ₗ[ℝ] U)
    (sub : ∀ x ∈ LinearMap.ker f, g x = 0 → x ∈ LinearMap.ker h) :
    Module.finrank ℝ (LinearMap.range h) ≤ Module.finrank ℝ (LinearMap.range f) +
      Module.finrank ℝ (LinearMap.range (g.comp (LinearMap.ker f).subtype)) := by
  let k := g.comp (LinearMap.ker f).subtype
  let t : LinearMap.ker k →ₗ[ℝ] LinearMap.ker h :=
    ((LinearMap.ker f).subtype.comp (LinearMap.ker k).subtype).codRestrict _
      (fun x => sub _ x.val.property x.property)
  have it : Function.Injective t := fun _ _ e => Subtype.ext (Subtype.ext
    (congrArg (fun z : LinearMap.ker h => z.val) e))
  have a := LinearMap.finrank_le_finrank_of_injective it
  have b := k.finrank_range_add_finrank_ker
  have c := f.finrank_range_add_finrank_ker
  have d := h.finrank_range_add_finrank_ker
  change _ ≤ _ + Module.finrank ℝ (LinearMap.range k)
  omega

def linearValues (W : Finset (Fin n)) (p : Config n 3) : ℝ × Point 3 →ₗ[ℝ] (W → ℝ) where
  toFun z i := z.1 + p i ⬝ᵥ z.2
  map_add' := by intros; ext; simp [dotProduct_add]; ring
  map_smul' := by intros; ext; simp [dotProduct_smul,mul_add]

lemma common_bound (d : CommonFour T V W A) (hp : AlgebraicGeneric p) (v : Fin n) :
    Module.finrank ℝ (LinearMap.range ((Star.incident W v p).comp
      (LinearMap.ker (rowMap (restrict T V) 2 p)).subtype)) ≤ 4 := by
  obtain ⟨a,hy,nz⟩ := generic_scale hp
  refine le_trans (Submodule.finrank_mono (show _ ≤ LinearMap.range (linearValues W p) from ?_)) ?_
  · rintro _ ⟨⟨u,h⟩,rfl⟩
    obtain ⟨c,z,m⟩ := affine_incident nz
      (common_affine hy d.lift (lift_motion a (mem_row_ker.mp h))) v
    exact ⟨(c,z),funext fun i => (m _ i.property).symm⟩
  refine le_trans (LinearMap.finrank_range_le _) ?_
  simp [Point,Module.finrank_prod]

lemma graphOf_pair (h : pairOf i j ∈ F) (ne : i ≠ j) : (graphOf F).Adj i j := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨ne,?_⟩
  rcases le_total i j with k|k
  · exact .inl (by simpa [pairOf,min_eq_left k,max_eq_right k] using h)
  exact .inr (by simpa [pairOf,min_eq_right k,max_eq_left k] using h)

lemma common_of_cross (sa : A ⊆ V \ W) (sw : W ⊆ V) (an : A.card = 4)
    (c : cross A W ⊆ F) : CommonFour (graphOf F) V W A := by
  obtain ⟨p,hp⟩ := generic_exists n
  have dis : Disjoint A W := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sa h)).2
  refine ⟨sa,an,fun i hi j hj => ?_⟩
  have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp dis hi hj
  have vi := (mem_sdiff.mp (sa hi)).1
  exact (closed_iff hp vi (sw hj) ne).mpr fun _ h =>
    h _ vi _ (sw hj) (graphOf_pair (c (pair_cross dis hi hj)) ne)

lemma star_upper (d : CommonFour (graphOf F) (V.erase v) (nbr G V v) A)
    (sub : edges T (V.erase v) ⊆ F) (t : T ≤ G) :
    rank T V ≤ euclideanRank (V.erase v) F + 4 := by
  obtain ⟨p,hp⟩ := generic_exists n
  rw [euclideanRank,rank_at_generic hp,rank_at_generic hp]
  let g := Star.incident (nbr G V v) v p
  refine le_trans (relative_upper _ g _ ?_) (Nat.add_le_add_left (common_bound d hp v) _)
  intro u m z
  apply mem_row_ker.mpr
  intro i hi j hj adj
  by_cases iv : i = v
  · subst i
    rw [vel_comm]
    exact congrFun z ⟨j,mem_filter.mpr ⟨hj,t adj⟩⟩
  by_cases jv : j = v
  · subst j
    exact congrFun z ⟨i,mem_filter.mpr ⟨hi,t adj.symm⟩⟩
  have vi := mem_erase.mpr ⟨iv,hi⟩
  have vj := mem_erase.mpr ⟨jv,hj⟩
  exact mem_row_ker.mp m i vi j vj (graphOf_pair (sub (pair_edge vi vj adj)) adj.ne)


lemma RR.erase_pair (hr : RR G V) (v : Fin n) (e : Fin n × Fin n) :
    ∃ T ≤ G, Rigid T V ∧ edges T (V.erase v) ⊆ (edges G (V.erase v)).erase e := by
  by_cases mem : e ∈ edges G (V.erase v)
  · obtain ⟨m,a⟩ := mem_filter.mp mem
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp m).1
    refine ⟨dropEdge G e.1 e.2,fun _ _ adj => (SimpleGraph.deleteEdges_adj.mp adj).1,
      hr.2 e.1 (mem_erase.mp hi).2 e.2 (mem_erase.mp hj).2 a,?_⟩
    intro x hx
    obtain ⟨k,z⟩ := mem_filter.mp hx
    obtain ⟨b,diff⟩ := SimpleGraph.deleteEdges_adj.mp z
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨k,b⟩⟩
    rintro rfl
    exact diff (Set.mem_singleton _)
  exact ⟨G,le_rfl,hr.1,fun _ h => mem_erase.mpr ⟨fun k => mem (k ▸ h),h⟩⟩

theorem singles_cross (s : OneStep G V v) (d : CommonFour G (V.erase v) (nbr G V v) A)
    (sz : (nbr G V v).card = 5) (fs : F ⊆ pairs (V.erase v))
    (sub : edges G (V.erase v) ⊆ F) (ps : cross A (nbr G V v) ⊆ F)
    {L : Blocks n} (sh : Shell (V.erase v) 2 L)
    (eq : (rank G (V.erase v) : ℤ) = (F \ covered L).card + value (V.erase v) L) :
    F \ covered L ⊆ cross A (nbr G V v) := by
  let U := V.erase v
  let W := nbr G V v
  have big : 5 ≤ U.card := sz.ge.trans (card_le_card nbr_subset)
  intro e he
  by_contra out
  have c : cross A W ⊆ F.erase e := fun x hx =>
    mem_erase.mpr ⟨fun h => out (h ▸ hx),ps hx⟩
  obtain ⟨T,t,r,z⟩ := s.1.2.2.1.erase_pair v e
  have k := star_upper (G := G) (common_of_cross d.1 nbr_subset d.2.1 c)
    (Subset.trans z (erase_subset_erase e sub)) t
  have l := shell_plus (E := F.erase e) (P := F.erase e) big sh.weaken
    (Subset.trans (erase_subset _ _) fs) subset_union_left
  have a : F.erase e \ covered L = (F \ covered L).erase e := by
    ext x
    simp [and_assoc]
  rw [a,card_erase_of_mem he] at l
  have p := card_pos.mpr (show (F \ covered L).Nonempty from ⟨e,he⟩)
  have g : 3 * U.card - 6 - rank G U = 1 := s.2
  have u : U.card = V.card - 1 := card_erase_of_mem s.1.1
  change rank T V ≤ euclideanRank U (F.erase e) + 4 at k
  rw [r.2] at k
  change (rank G U : ℤ) = (F \ covered L).card + value U L at eq
  omega

end Rigidity.E3
