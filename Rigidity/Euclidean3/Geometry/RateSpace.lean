module

public import Rigidity.Euclidean3.Geometry.Radial

@[expose] public section

/-! Two spaces of rates for a one-degree-of-freedom deletion. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3

section Relative
variable {A B C D : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
  [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]

lemma relative_bound (f : A →ₗ[ℝ] B) (g : A →ₗ[ℝ] C) (h : A →ₗ[ℝ] D)
    (inc : LinearMap.ker h ≤ LinearMap.ker f) (zero : LinearMap.ker h ≤ LinearMap.ker g) :
    Module.finrank ℝ (LinearMap.range (g.comp (LinearMap.ker f).subtype)) +
      Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (LinearMap.range h) := by
  let k := g.comp (LinearMap.ker f).subtype
  let t : LinearMap.ker h →ₗ[ℝ] LinearMap.ker k :=
    (Submodule.inclusion inc).codRestrict _ (fun x => zero x.property)
  have it : Function.Injective t := fun _ _ e => Subtype.ext
    (congrArg (fun z : LinearMap.ker k => z.val.val) e)
  have a := LinearMap.finrank_le_finrank_of_injective it
  have b := k.finrank_range_add_finrank_ker
  have c := f.finrank_range_add_finrank_ker
  have d := h.finrank_range_add_finrank_ker
  change Module.finrank ℝ (LinearMap.range k) + _ ≤ _
  omega

lemma codim_one (S T : Submodule ℝ A) (sub : S ≤ T)
    (dim : Module.finrank ℝ T ≤ Module.finrank ℝ S + 1)
    {x : A} (mem : x ∈ T) (out : x ∉ S) :
    ∀ y ∈ T, ∃ t : ℝ, y - t • x ∈ S := by
  let X := Submodule.span ℝ {x}
  have nx : x ≠ 0 := by rintro rfl; exact out S.zero_mem
  have dis : Disjoint S X := by
    rw [Submodule.disjoint_def]
    intro z hz k
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp k
    by_cases n : t = 0
    · simp [n]
    exact (out (by simpa [smul_smul,n] using S.smul_mem t⁻¹ hz)).elim
  have d := Submodule.finrank_sup_add_finrank_inf_eq S X
  rw [dis.eq_bot,finrank_bot,show Module.finrank ℝ X = 1 from finrank_span_singleton nx] at d
  have s : S ⊔ X ≤ T := sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
  have eq := Submodule.eq_of_le_of_finrank_eq s (le_antisymm (Submodule.finrank_mono s) (by omega))
  intro y hy
  rw [← eq] at hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨t,by simpa using ha⟩

end Relative

variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q u : Config n 3} {v : Fin n}

lemma mem_row_ker : u ∈ LinearMap.ker (rowMap (restrict G V) 2 p) ↔ FixedAt G V p u := by
  constructor
  · intro h i hi j hj a
    have z : rowMap (restrict G V) 2 p u = 0 := h
    have l (x) (hx : x ∈ V) (y) (hy : y ∈ V) (r : G.Adj x y) (lt : x < y) :
        vel p u x y = 0 := by
      let e : Edge (restrict G V) := ⟨(x,y),lt,hx,hy,r⟩
      exact (eval_row e p u).symm.trans (congrFun z e)
    rcases lt_or_gt_of_ne a.ne with lt|lt
    · exact l _ hi _ hj a lt
    rw [vel_comm]
    exact l _ hj _ hi a.symm lt
  intro h
  rw [LinearMap.mem_ker]
  funext e
  rw [eval_row]
  exact h _ e.property.2.1 _ e.property.2.2.1 e.property.2.2.2

def rates (W : Finset (Fin n)) (q : Config n 3) : Config n 3 →ₗ[ℝ] (W → W → ℝ) where
  toFun u i j := vel q u i j
  map_add' := by
    intros; ext; simp only [vel,Pi.add_apply,dotProduct_sub,dotProduct_add]; ring
  map_smul' := by
    intros; ext; simp [vel,dotProduct_sub,dotProduct_smul,mul_sub]

lemma one_rate (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (he : Equivalent (restrict G V) 2 p q) (sub : W ⊆ V.erase v) :
    ∃ b : W → W → ℝ, ∀ u, FixedAt G (V.erase v) q u →
      ∃ t : ℝ, ∀ i j : W, vel q u i j = t * b i j := by
  let H := V.erase v
  let f := rowMap (restrict G H) 2 q
  let g := rates W q
  let h := rowMap (restrict (graphOf (pairs H)) V) 2 q
  have hs : H ⊆ V := erase_subset _ _
  have size := s.1.2.1.1
  have sz : H.card = V.card - 1 := card_erase_of_mem s.1.1
  have d : Module.finrank ℝ (LinearMap.range h) ≤ 3 * H.card - 6 := by
    apply le_trans (at_generic hp q _)
    rw [← rank_at_generic hp]
    exact (clique_rank size hs (by omega)).le
  have inc : LinearMap.ker h ≤ LinearMap.ker f := by
    intro u k
    exact mem_row_ker.mpr fun _ i _ j _ => clique_flex hs k i j
  have zero : LinearMap.ker h ≤ LinearMap.ker g := by
    intro u k
    rw [LinearMap.mem_ker]
    exact funext fun i => funext fun j => clique_flex hs k (sub i.property) (sub j.property)
  have eh : Equivalent (restrict G H) 2 p q :=
    fun _ _ e => he _ _ ⟨hs e.1,hs e.2.1,e.2.2⟩
  have a : rank G H = Module.finrank ℝ (LinearMap.range f) := by
    rw [rank_at_generic hp,rowRank,differential_image hp eh]
  have b := relative_bound f g h inc zero
  have one : 3 * H.card - 6 - rank G H = 1 := s.2
  obtain ⟨w,hw⟩ := (finrank_le_one_iff (K := ℝ)
    (V := LinearMap.range (g.comp (LinearMap.ker f).subtype))).mp (by omega)
  refine ⟨w.val,fun u m => ?_⟩
  let k : LinearMap.ker f := ⟨u,mem_row_ker.mpr m⟩
  obtain ⟨t,e⟩ := hw ⟨g u,k,rfl⟩
  exact ⟨t,fun i j => congrArg (fun r => r.val i j) e.symm⟩

end Rigidity.E3
