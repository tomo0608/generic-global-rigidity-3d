module

public import Rigidity.Euclidean3.Stress.PinnedKernel

@[expose] public section

/-! Select independent measured coordinates, retaining the sum of
all squared lengths as a coordinate to make level sets bounded. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n}

abbrev Slots (G : Graph n) (V : Finset (Fin n)) := Finset (Option (Edge (restrict G V)))

def record (G : Graph n) (V : Finset (Fin n)) :
    Data G V →ₗ[ℝ] (Option (Edge (restrict G V)) → ℝ) where
  toFun x e := Option.elim e (∑ i, x i) x
  map_add' := by intros; ext e; cases e <;> simp [Option.elim,sum_add_distrib]
  map_smul' := by intros; ext e; cases e <;> simp [Option.elim,mul_sum]

def pick (S : Slots G V) : Data G V →ₗ[ℝ] (S → ℝ) where
  toFun x e := record G V x e.val
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma record_inj (G : Graph n) (V : Finset (Fin n)) : Function.Injective (record G V) :=
  fun _ _ h => funext fun i => congrFun h (some i)

structure Chart (T : Submodule ℝ (Data G V)) (S : Slots G V) : Prop where
  total : none ∈ S
  onto : ∀ y : S → ℝ, ∃ x ∈ T, pick S x = y
  unique : ∀ x ∈ T, pick S x = 0 → x = 0

lemma chart_exists {T : Submodule ℝ (Data G V)}
    (pos : ∃ x ∈ T, (∑ e, x e) ≠ 0) : ∃ S, Chart T S := by
  obtain ⟨x,m,h⟩ := pos
  let U := T.map (record G V)
  have hit (y : Option (Edge (restrict G V)) → ℝ) : ∃ w ∈ U, ∀ i ∈ ({none} : Slots G V), w i = y i := by
    let t := y none / ∑ e, x e
    refine ⟨record G V (t • x),⟨_,T.smul_mem t m,rfl⟩,?_⟩
    intro i hi
    rw [mem_singleton.mp hi,map_smul]
    exact div_mul_cancel₀ _ h
  obtain ⟨S,base,sur,inj⟩ := coordinates U _ hit
  refine ⟨S,base (mem_singleton_self _),?_,?_⟩
  · intro y
    obtain ⟨_,⟨w,hw,rfl⟩,e⟩ := sur (fun i => if h : i ∈ S then y ⟨i,h⟩ else 0)
    refine ⟨w,hw,funext fun i => ?_⟩
    exact (e _ i.property).trans (dif_pos i.property)
  intro w hw z
  apply record_inj G V
  rw [map_zero]
  exact inj _ ⟨w,hw,rfl⟩ (fun i hi => congrFun z ⟨i,hi⟩)

lemma Chart.card {S : Slots G V} {T : Submodule ℝ (Data G V)} (h : Chart T S) :
    S.card = Module.finrank ℝ T := by
  let f := (pick S).comp T.subtype
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,m,e⟩ := h.onto y
    exact ⟨⟨x,m⟩,e⟩
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun x k => Subtype.ext (h.unique _ x.property k)
  have l := LinearMap.finrank_range_of_inj inj
  rwa [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe] at l

lemma Chart.onto_sub {S A : Slots G V} {T : Submodule ℝ (Data G V)} (h : Chart T S)
    (sub : A ⊆ S) (y : A → ℝ) : ∃ x ∈ T, pick A x = y := by
  obtain ⟨x,m,e⟩ := h.onto (fun i => if a : i.val ∈ A then y ⟨i.val,a⟩ else 0)
  exact ⟨x,m,funext fun i => (congrFun e ⟨i,sub i.property⟩).trans (dif_pos i.property)⟩

lemma Chart.eq {S : Slots G V} {T : Submodule ℝ (Data G V)} (h : Chart T S)
    {x y} (hx : x ∈ T) (hy : y ∈ T) (e : pick S x = pick S y) : x = y :=
  sub_eq_zero.mp (h.unique _ (T.sub_mem hx hy) (by rw [map_sub,e,sub_self]))

lemma pin_lengths (G : Graph n) (V : Finset (Fin n)) (o : Fin n) (p : Config n 3) :
    measurements (restrict G V) 2 (pinAt V o p) = measurements (restrict G V) 2 p := by
  funext e
  unfold measurements
  have k := pin_diff (p := p) o e.property.2.1 e.property.2.2.1
  have r (a b : Point 3) : measureP 2 a b = (a-b) ⬝ᵥ (a-b) := by
    simp [measure_sq,dotProduct,pow_two]
  rw [r,r,src,dst,k]

lemma pinned_range (s : Stress G V p M) (o : Fin n) :
    LinearMap.range (derivative G V M o (pinAt V o p)) = tangent G V p M := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    refine ⟨⟨x.val,x.property.1⟩,?_⟩
    funext e
    change rowMap _ 2 p x.val e = rowMap _ 2 (pinAt V o p) x.val e
    rw [eval_row,eval_row,vel,vel,pin_diff o e.property.2.1 e.property.2.2.1]
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨_,pin_mem s o x.property⟩,pin_rates _ _ G V o⟩

end Rigidity.E3.GHT
