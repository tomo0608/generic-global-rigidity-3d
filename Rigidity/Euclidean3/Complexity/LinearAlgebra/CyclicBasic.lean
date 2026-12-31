module

public import Rigidity.Euclidean3.Covers.Flat
public import Rigidity.Euclidean3.FivePoints.FiveProofResidual

@[expose] public section

/-! Redundant spokes of a circuit and generic variation of their centre.
The old framework is fixed throughout the variation. -/
noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.Cyclic
open FiveProof FiveProof.Star
variable {n : ℕ} {G : Graph n} {V S : Finset (Fin n)} {p q : Config n 4}
  {v w : Fin n} {A : Mat4} {F : Pairs n}

lemma dense_update (hp : AlgebraicGeneric p) (v : Fin n) :
    Dense {y : Point 4 | AlgebraicGeneric (Function.update p v y)} := by
  letI : Countable (Four.Poly n 4) := by
    let encode : Four.Poly n 4 → ((Four.Index n 4 →₀ ℕ) →₀ ℚ) := fun P =>
      ⟨P.support, fun m => P.coeff m, fun _ => MvPolynomial.mem_support_iff⟩
    apply Function.Injective.countable (f := encode)
    intro P Q eq
    exact MvPolynomial.ext P Q fun m => DFunLike.congr_fun eq m
  let idx := {P : Four.Poly n 4 // P ≠ 0}
  let g (P : idx) (y : Point 4) := Four.evaluate (Function.update p v y) P.val
  have an (P : idx) (x : Point 4) : AnalyticAt ℝ (g P) x := by
    let L : Point 4 →ₗ[ℝ] Config n 4 := LinearMap.single ℝ (fun _ : Fin n => Point 4) v
    have h : AnalyticAt ℝ (fun y => Function.update p v y) x := by
      have eq : (fun y => Function.update p v y) = (fun y => Function.update p v 0 + L y) := by
        funext y i
        by_cases e : i = v
        · subst i; simp [L]
        simp [L,e]
      rw [eq]
      exact analyticAt_const.add (L.toContinuousLinearMap.analyticAt x)
    exact (Four.analytic_eval P.val _).comp h
  have dense (P : idx) : Dense {s | g P s ≠ 0} := by
    rw [dense_iff_inter_open]
    rintro U ho ⟨x,hx⟩
    apply Classical.byContradiction
    intro bad
    have e : g P =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hx] with s hs
      exact by_contra fun z => bad ⟨s,hs,z⟩
    have a : AnalyticOnNhd ℝ (g P) Set.univ := fun x _ => an P x
    have k := congrFun (a.eq_of_eventuallyEq (fun _ _ => analyticAt_const) e) (p v)
    exact (Four.eval_ne hp P.val).mpr P.property (by simpa [g] using k)
  have op (P : idx) : IsOpen {s | g P s ≠ 0} :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x => (an P x).continuousAt) continuous_const
  refine (dense_iInter_of_isOpen op dense).mono ?_
  intro y m
  change Function.Injective (Four.evaluate _)
  rw [injective_iff_map_eq_zero]
  exact fun P h => by_contra fun k => (Set.mem_iInter.mp m ⟨P,k⟩) h

lemma vary_eq (hp : AlgebraicGeneric p) (v : Fin n) {f g : Point 4 → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (h : ∀ y, AlgebraicGeneric (Function.update p v y) → f y = g y) (y) : f y = g y := by
  by_contra ne
  obtain ⟨x,hx,b⟩ := (dense_update hp v).exists_mem_open (isOpen_ne_fun cf cg) ⟨y,ne⟩
  exact b (h _ hx)

lemma redundant (hp : AlgebraicGeneric p) (fs : F ⊆ pairs V)
    {e} (eq : euclideanRank V (F.erase e) = euclideanRank V F)
    (z : VertexMotion p q) (fix : ∀ f ∈ F.erase e, sigma p q f.1 f.2 = 0) :
    ∀ f ∈ F, sigma p q f.1 f.2 = 0 := by
  obtain ⟨x,a,hx,nz,rfl⟩ := normalized_generic hp
  obtain ⟨u,_,rfl⟩ := motion_lift (G := ⊥) (V := V) (p := x) (r := q) nz
    ⟨z,fun _ _ h => False.elim h.2.2⟩
  have old : u ∈ flex V x (F.erase e) := by
    apply (mem_flex (Subset.trans (erase_subset _ _) fs)).mpr
    intro f hf
    have k := fix f hf
    rw [hom_sigma] at k
    exact (mul_eq_zero.mp k).resolve_left (neg_ne_zero.mpr (mul_ne_zero (nz _) (nz _)))
  have all : u ∈ flex V x F := by_contra fun bad =>
    (rank_strict hx (erase_subset _ _) fs old bad).ne eq
  intro f hf
  rw [hom_sigma,(mem_flex fs).mp all f hf,mul_zero]

def Redundant (G : Graph n) (V : Finset (Fin n)) : Prop :=
  ∀ e ∈ edges G V, euclideanRank V ((edges G V).erase e) = euclideanRank V (edges G V)

lemma spoke (red : Redundant G V) (hv : v ∈ V) (hw : w ∈ nbr G V v)
    {y : Point 4} (hy : AlgebraicGeneric (Function.update p v y))
    (m : Motion (restrict G (V.erase v)) p q) {x : Point 4} (z : y ⬝ᵥ x = 0)
    (h : ∀ i ∈ (nbr G V v).erase w, p i ⬝ᵥ x + y ⬝ᵥ q i = 0) :
    ∀ i ∈ nbr G V v, p i ⬝ᵥ x + y ⬝ᵥ q i = 0 := by
  let P := Function.update p v y
  let Q := Function.update q v x
  have vert : VertexMotion P Q := by
    intro i
    by_cases e : i = v
    · simpa [P,Q,e] using z
    simpa [P,Q,e] using m.1 i
  have edge := pair_edge hv (mem_filter.mp hw).1 (mem_filter.mp hw).2
  have old (f) (hf : f ∈ (edges G V).erase (pairOf v w)) : sigma P Q f.1 f.2 = 0 := by
    obtain ⟨i,j⟩ := f
    obtain ⟨ne,mem⟩ := mem_erase.mp hf
    obtain ⟨k,adj⟩ := mem_filter.mp mem
    obtain ⟨ij,lt⟩ := mem_filter.mp k
    obtain ⟨iv,jv⟩ := mem_product.mp ij
    change i < j at lt
    change sigma P Q i j = 0
    by_cases a : i = v
    · subst i
      have b : j ≠ w := by rintro rfl; exact ne (by simp [pairOf,min_eq_left lt.le,max_eq_right lt.le])
      simpa [sigma,P,Q,lt.ne.symm,add_comm] using h j (mem_erase.mpr ⟨b,mem_filter.mpr ⟨jv,adj⟩⟩)
    by_cases b : j = v
    · subst j
      have c : i ≠ w := by rintro rfl; exact ne (by simp [pairOf,min_eq_right lt.le,max_eq_left lt.le])
      simpa [sigma,P,Q,a] using h i (mem_erase.mpr ⟨c,mem_filter.mpr ⟨iv,adj.symm⟩⟩)
    simpa [sigma,P,Q,a,b] using m.2 i j ⟨mem_erase.mpr ⟨a,iv⟩,mem_erase.mpr ⟨b,jv⟩,adj⟩
  have all := redundant hy (show edges G V ⊆ pairs V from filter_subset _ _) (red _ edge) vert old
  intro i hi
  obtain ⟨iv,adj⟩ := mem_filter.mp hi
  have k := all _ (pair_edge hv iv adj)
  rcases le_total v i with l|l
  · simp only [pairOf,min_eq_left l,max_eq_right l] at k
    simpa [sigma,P,Q,adj.ne.symm,add_comm] using k
  simp only [pairOf,min_eq_right l,max_eq_left l] at k
  simpa [sigma,P,Q,adj.ne.symm] using k

end Rigidity.E3.Cyclic
