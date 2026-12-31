module

public import Rigidity.Euclidean3.Stress.GaleKernel

@[expose] public section

/-! From a single maximal stress at a generic placement to a positive
semidefinite maximal stress at another generic placement. This does
not assume an irreducibility or dimension theorem for stress varieties. -/
noncomputable section
open Finset Matrix Polynomial
open scoped Classical
namespace Rigidity.E3.Gale
variable {n : ℕ} {κ : Type} [Fintype κ] {G : Graph n} {V : Finset (Fin n)}
  {M : StressMatrix n} {p : Config n 3}

lemma sparse_deformation [DecidableEq κ] (s : Stress G V p M)
    (hp : AlgebraicGeneric p) (size : 5 ≤ V.card) (r : M.rank = V.card - 4)
    {B : Matrix (Fin n) κ ℝ} {J : Matrix κ κ ℝ}
    (sym : J.IsSymm) (fact : B * J * Bᵀ = M) (off : ∀ i ∉ V, B i = 0) :
    ∃ (Z : Matrix (Fin n) κ P) (D : Matrix κ κ P), Z.map (ev 0) = B ∧
      (Z * D * Zᵀ).map (ev 0) = M ∧ ∀ t : ℝ, 1 < t →
      ((Z * D * Zᵀ).map (ev t)).PosSemidef ∧
      ∀ i j, (Z * D * Zᵀ).map (ev t) i j ≠ 0 →
        i ∈ V ∧ j ∈ V ∧ (i = j ∨ G.Adj i j) := by
  obtain ⟨D,sd,d0,pos⟩ := positive_path sym
  have maximal : MaxStress G V p := ⟨M,s,r⟩
  have sh : MinimalShared G V p := fun _ => (maximal.shared_iff hp (by omega)).mp
  obtain ⟨Z,init,blank,orth⟩ := extend_rows s hp r (fun _ => sh.degree hp size)
    (B := B) sd (by rwa [d0]) (Subset.refl V)
  have z0 : Z.map (ev 0) = B := by
    ext i j
    by_cases h : i ∈ V
    · exact congrFun (init i h) j
    simp [blank i h,off i h]
  refine ⟨Z,D,z0,by rw [Matrix.map_mul,Matrix.map_mul,transpose_map,z0,d0,fact],?_⟩
  intro t ht
  constructor
  · rw [Matrix.map_mul,Matrix.map_mul,transpose_map,← conjTranspose_eq_transpose_of_trivial]
    exact (pos _ ht).mul_mul_conjTranspose_same _
  intro i j k
  have nz : (Z * D * Zᵀ) i j ≠ 0 := fun h => k (by rw [Matrix.map_apply,h,map_zero])
  have row (a b) (m : (Z * D * Zᵀ) a b ≠ 0) : a ∈ V := by
    by_contra out
    exact m (by simp [Matrix.mul_apply,blank a out])
  have iv := row i j nz
  have jv := row j i (by rwa [(gram_symm sd Z).apply i j])
  exact ⟨iv,jv,or_iff_not_imp_left.mpr fun ne => by_contra fun na => nz (orth i iv j jv ne na)⟩

theorem positive_stress (hp : AlgebraicGeneric p) (size : 5 ≤ V.card)
    (maximal : MaxStress G V p) :
    ∃ q : Config n 3, AlgebraicGeneric q ∧ ∃ N, Stress G V q N ∧ N.PosSemidef ∧
      N.rank = V.card - 4 := by
  obtain ⟨M,s,r⟩ := maximal
  obtain ⟨κ,fin,B,J,hi,sym,fact,off,ker⟩ := factor s
  obtain ⟨Z,D,z0,init,h⟩ := sparse_deformation s hp size r sym fact off
  obtain ⟨Y,y0,col⟩ := lift_kernel s Z (by rwa [z0]) (by rwa [z0])
  let N := Z * D * Zᵀ
  have a0 : (scaled N Y).map (ev 0) = M := by
    rw [scaled_map N Y 0 y0,show diagonal (1 : Fin n → ℝ) = 1 from diagonal_one,Matrix.one_mul,Matrix.mul_one]
    exact init
  obtain ⟨t,q,b,gt,hq,yt,le⟩ := choose_parameter hp Y y0 _ a0
  rw [scaled_map N Y t yt,r] at le
  obtain ⟨pd,supp⟩ := h t gt
  have z (k) : N.map (ev t) *ᵥ (fun i => homogenize q b i k) = 0 := by
    have a : N *ᵥ (fun i => Y i k) = 0 := by
      rw [show N = _ from rfl,← mulVec_mulVec,col k,mulVec_zero]
    have e := ev_vec t N (fun i => Y i k)
    rw [a] at e
    rw [← yt]
    exact e.symm.trans (by ext; simp)
  have sy : (N.map (ev t)).IsSymm := by
    show (N.map (ev t))ᵀ = _
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact pd.1
  have st := scaled_stress sy supp z
  refine ⟨q,hq,_,st,?_,le_antisymm (st.rank_bound hq (by omega)) le⟩
  have a := pd.mul_mul_conjTranspose_same (diagonal b)
  rwa [conjTranspose_eq_transpose_of_trivial,diagonal_transpose] at a

end Rigidity.E3.Gale
