module

public import Rigidity.Euclidean3.Elimination.Lift

@[expose] public section

/-! The four homogeneous motion coordinates, including the vertex
equation, and the existence of a nontrivial five-point restriction. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Star
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p u : Config n 3} {v : Fin n}

lemma aff_inner (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (c : (1 : nbr G V v → ℝ) ∈ space G V v p) (m : FixedAt G (V.erase v) p u) :
    AffineValues (nbr G V v) p (fun i => -(p i ⬝ᵥ u i)) := by
  choose a z h using spatial_affine s hp c m
  obtain ⟨b,y,e⟩ := moment s hp c m
  dsimp only at e h
  refine ⟨-(b + p v ⬝ᵥ a),-(y + ∑ k : Fin 3, p v k • z k),fun i hi => ?_⟩
  have g : p v ⬝ᵥ u i = p v ⬝ᵥ a + p i ⬝ᵥ (∑ k : Fin 3, p v k • z k) := by
    simp only [Fin.sum_univ_three,dotProduct_add,dotProduct_smul,smul_eq_mul]
    conv_lhs => rw [dotProduct,Fin.sum_univ_three,h _ i hi,h _ i hi,h _ i hi]
    conv_rhs => lhs; rw [dotProduct,Fin.sum_univ_three]
    ring
  have k := e i hi
  rw [sub_dotProduct,g] at k
  rw [dotProduct_neg,dotProduct_add]
  dsimp only
  linarith only [k]

lemma affine_lift (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (c : (1 : nbr G V v → ℝ) ∈ space G V v p) {a : Fin n → ℝ} (nz : ∀ i, a i ≠ 0)
    {r : Config n 4} (m : Motion (restrict G (V.erase v)) (homogenize p a) r) :
    AffineOn (nbr G V v) (homogenize p a) r := by
  obtain ⟨u,f,rfl⟩ := motion_lift nz m
  let g (i) := (Fin.cons (-(p i ⬝ᵥ u i)) (u i) : Point 4)
  have vals (k : Fin 4) : AffineValues (nbr G V v) p (fun i => g i k) := by
    cases k using Fin.cases with
    | zero => simpa only [g,Fin.cons_zero] using aff_inner s hp c f
    | succ j => simpa only [g,Fin.cons_succ] using spatial_affine s hp c f j
  choose b z e using vals
  refine ⟨.of (fun k => (Fin.cons (b k) (z k) : Point 4)),fun i hi => ?_⟩
  funext k
  change a i * g i k =
    (Fin.cons (b k) (z k) : Point 4) ⬝ᵥ (a i • (Fin.cons 1 (p i) : Point 4))
  rw [dotProduct_smul,smul_eq_mul]
  congr 1
  have h : g i k = b k + p i ⬝ᵥ z k := e k i hi
  rw [h,dotProduct_comm (p i)]
  unfold dotProduct
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_one]

lemma not_constant_radial (hp : AlgebraicGeneric p) (sz : 4 ≤ W.card) (v : Fin n) :
    (1 : W → ℝ) ∉ LinearMap.range (radial W v p) := by
  rintro ⟨z,e⟩
  have k (i) (h : i ∈ W) : (p i - p v) ⬝ᵥ z = 1 := congrFun e ⟨i,h⟩
  have z0 : z = 0 := full_span hp sz _ (1 + p v ⬝ᵥ z) fun i m =>
    sub_eq_iff_eq_add.mp (by rw [← sub_dotProduct]; exact k i m)
  obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < W.card)
  have h := k i m
  rw [z0,dotProduct_zero] at h
  exact zero_ne_one h

lemma five (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (c : (1 : nbr G V v → ℝ) ∈ space G V v p) : 5 ≤ (nbr G V v).card := by
  have sz := s.1.2.1.degree s.1.1
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (contains hp (q := p) (fun _ _ _ => rfl) s.1.1)
    (fun e => not_constant_radial hp sz v (e.symm ▸ c)))
  rw [dim s.1 hp (fun _ _ _ => rfl)] at lt
  have no : space G V v p ≠ ⊤ := by
    intro eq
    obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < (nbr G V v).card)
    let j : nbr G V v := ⟨i,m⟩
    obtain ⟨k,ne,h⟩ := redundant_support s.1 hp (x := Pi.single j 1) (by rw [eq]; trivial)
      j (by simp)
    exact h (by simp [Pi.single_apply,ne])
  have bound := Submodule.finrank_lt no
  rw [Module.finrank_pi,Fintype.card_coe] at bound
  omega

lemma active_pair (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (c : (1 : nbr G V v → ℝ) ∈ space G V v p) :
    ∃ u, FixedAt G (V.erase v) p u ∧ ∃ i ∈ nbr G V v, ∃ j ∈ nbr G V v, vel p u i j ≠ 0 := by
  let W := nbr G V v
  have sz : 5 ≤ W.card := five s hp c
  obtain ⟨⟨u,m⟩,e⟩ := c
  refine ⟨u,mem_row_ker.mp m,?_⟩
  by_contra! fixed
  have out : v ∉ W := fun h => (mem_erase.mp (nbr_subset h)).1 rfl
  have eq : (insert v W).erase v = W := erase_insert out
  obtain ⟨z,h⟩ := extend_fixed (u := u) hp (mem_insert_self v W)
    (by rw [card_insert_of_notMem out]; omega) (by rw [eq]; exact fixed)
  rw [eq] at h
  apply not_constant_radial hp (by omega : 4 ≤ W.card) v
  refine ⟨z,funext fun i => ?_⟩
  exact (h i i.property).symm.trans (congrFun e i)

end Rigidity.E3.Star
