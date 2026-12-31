module

public import Rigidity.Euclidean3.Stress.OrbitChart
public import Rigidity.Euclidean3.Stress.OrbitGauge

@[expose] public section

/-! No isolated crossing on the compact one-dimensional Gram image. -/
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace Rigidity.E3
namespace Orbit
variable {n : ℕ} {V : Finset (Fin n)} {p : Config n 3} {X : Set (Config n 3)}

theorem chart (compact : IsCompact X) (span : ∀ x ∈ X, FullSpan V x)
    (rot : Stable X) (slice : OrbitSlice X) (z : Space X) : LineChart z := by
  obtain ⟨x,hx⟩ := project_surjective X z
  obtain ⟨p,hp,eq,a,b,c,gp,pos⟩ := rot.positive_rep span x.property
  let Y := {y : Config n 3 | y ∈ X ∧ gauge a b y = gauge a b p}
  let u : Y := ⟨p,hp,rfl⟩
  let g : Y → Space X := fun y => project X ⟨y.val,y.property.1⟩
  have gu : g u = z := (show g u = project X x from Subtype.ext eq).trans hx
  have cg : Continuous g := (continuous_project X).comp
    (continuous_subtype_val.subtype_mk (fun y : Y => y.property.1))
  have line : LineChart u := slice p hp (gauge a b) (transverse gp pos)
  have closed : IsClosed {y | gauge a b y = gauge a b p} :=
    isClosed_eq (gauge a b).continuous_of_finiteDimensional continuous_const
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp (compact.inter_right closed)
  let K := {y : Y | weak a b c y.val}
  let U := {y : Y | positive a b c y.val}
  have ct (i : Fin n) (k : Fin 3) : Continuous (fun y : Y => y.val i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp continuous_subtype_val)
  have ck : IsClosed K := (isClosed_le continuous_const (ct a 0)).inter
    ((isClosed_le continuous_const (ct b 1)).inter (isClosed_le continuous_const (ct c 2)))
  have ou : IsOpen U := (isOpen_lt continuous_const (ct a 0)).inter
    ((isOpen_lt continuous_const (ct b 1)).inter (isOpen_lt continuous_const (ct c 2)))
  rw [← gu]
  refine chart_of_representatives cg ck.isCompact ?_ ou (fun _ h => positive.weak h) ?_ pos line
  · intro z
    obtain ⟨w,rfl⟩ := project_surjective X z
    obtain ⟨y,my,gy,ey,nn⟩ := rot.representative w.property a b c
    exact ⟨⟨y,my,ey.trans gp.symm⟩,nn,Subtype.ext gy⟩
  intro y hy w hw e
  exact Subtype.ext (unique (y.property.2.trans gp) (w.property.2.trans gp) hy hw
    (congrArg Subtype.val e))

lemma parity_crossing {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (line : ∀ y : Y, LineChart y) (h : Y → ℝ) (ch : Continuous h) (y : Y)
    (sides : ∀ S ∈ 𝓝 y, ∃ a ∈ S, ∃ b ∈ S, h a < h y ∧ h y < h b) :
    ∃ w, h w = h y ∧ w ≠ y := by
  have op := chart_component_open line y
  have ck : IsCompact (connectedComponent y) := isClosed_connectedComponent.isCompact
  obtain ⟨a,ha,b,hb,l,r⟩ := sides _ (op.mem_nhds mem_connectedComponent)
  obtain ⟨w,_,e,n⟩ := Crossing.crossing Y _ ck op isPreconnected_connectedComponent
    line h ch a ha b hb y mem_connectedComponent l r
  exact ⟨w,e,n⟩

theorem crossing (compact : IsCompact X) (base : p ∈ X)
    (span : ∀ x ∈ X, FullSpan V x) (rot : Stable X) (slice : OrbitSlice X)
    (f : Config n 3 → ℝ) (cf : Continuous f)
    (inv : ∀ x ∈ X, ∀ y ∈ X, gram x = gram y → f x = f y)
    (cross : ∀ U ∈ 𝓝 p, ∃ a ∈ X ∩ U, ∃ b ∈ X ∩ U, f a < f p ∧ f p < f b) :
    ∃ q ∈ X, f q = f p ∧ gram p ≠ gram q := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp compact
  letI : CompactSpace (Space X) := isCompact_iff_compactSpace.mp (compact.image gram_continuous)
  let o : X := ⟨p,base⟩
  obtain ⟨h,ch,fit⟩ := factor (project X) (continuous_project X) (project_surjective X)
    (fun x => f x.val) (cf.comp continuous_subtype_val)
    (fun x y e => inv _ x.property _ y.property (congrArg Subtype.val e))
  have sides (S) (m : S ∈ 𝓝 (project X o)) :
      ∃ a ∈ S, ∃ b ∈ S, h a < h (project X o) ∧ h (project X o) < h b := by
    have e := (continuous_project X).continuousAt.preimage_mem_nhds m
    rw [IsInducing.subtypeVal.nhds_eq_comap] at e
    obtain ⟨U,hu,sub⟩ := Filter.mem_comap.mp e
    obtain ⟨a,⟨ha,ua⟩,b,⟨hb,ub⟩,l,r⟩ := cross U hu
    exact ⟨project X ⟨a,ha⟩,sub (show (⟨a,ha⟩ : X) ∈ Subtype.val ⁻¹' U from ua),
      project X ⟨b,hb⟩,sub (show (⟨b,hb⟩ : X) ∈ Subtype.val ⁻¹' U from ub),
      by rw [fit,fit]; exact l,by rw [fit,fit]; exact r⟩
  obtain ⟨w,e,n⟩ := parity_crossing (chart compact span rot slice) h ch (project X o) sides
  obtain ⟨q,rfl⟩ := project_surjective X w
  rw [fit,fit] at e
  exact ⟨q.val,q.property,e,fun k => n (Subtype.ext k.symm)⟩

end Orbit

theorem orbit_crossing {n : ℕ} {V : Finset (Fin n)} {p : Config n 3} {X : Set (Config n 3)}
    (compact : IsCompact X) (base : p ∈ X) (span : ∀ x ∈ X, FullSpan V x)
    (fixed : ∀ x ∈ X, ∀ i ∉ V, x i = 0)
    (rot : ∀ x ∈ X, ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 → (fun i => Q *ᵥ x i) ∈ X)
    (slice : OrbitSlice X) (f : Config n 3 → ℝ) (cf : Continuous f)
    (invar : ∀ x ∈ X, ∀ y ∈ X, (∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) → f x = f y)
    (cross : ∀ U ∈ 𝓝 p, ∃ a ∈ X ∩ U, ∃ b ∈ X ∩ U, f a < f p ∧ f p < f b) :
    ∃ q ∈ X, f q = f p ∧ ¬ ∀ i j, p i ⬝ᵥ p j = q i ⬝ᵥ q j := by
  obtain ⟨q,hq,e,ne⟩ := Orbit.crossing compact base span rot slice f cf
    (fun x hx y hy eq => invar x hx y hy (fun i j => congrFun (congrFun eq i) j)) cross
  have active : ¬ ∀ i ∈ V, ∀ j ∈ V, p i ⬝ᵥ p j = q i ⬝ᵥ q j := by
    intro all
    apply ne
    funext i j
    by_cases hi : i ∈ V
    · by_cases hj : j ∈ V
      · exact all i hi j hj
      simp [Orbit.gram,fixed p base j hj,fixed q hq j hj]
    simp [Orbit.gram,fixed p base i hi,fixed q hq i hi]
  exact ⟨q,hq,e,fun eq => active (fun i _ j _ => eq i j)⟩

end Rigidity.E3
