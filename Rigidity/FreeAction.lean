module

public import Rigidity.Deletion

@[expose] public section

open Function
open scoped Classical
noncomputable section
namespace Rigidity
variable {n : ℕ} {G : Graph n} {x : Config n 2} {p : ℝ}

lemma invariant_rate (hp : 1 < p) (T : Point 2 ≃ Point 2)
    (iso : ∀ a b, measureP p (T a) (T b) = measureP p a b)
    (fix : ∀ i, T (x i) = x i) (L : Point 2 →ₗ[ℝ] Point 2)
    (hL : ∀ z, L z = T z - T 0) (u : Config n 2) :
    rowMap G p x (fun i => L (u i)) = rowMap G p x u := by
  have der (v : Config n 2) :
      HasDerivAt (fun t : ℝ => measurements G p (x + t • v)) (derivAll G p x v) 0 := by
    have d : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    have a := (all_strict (G := G) (x := x + (0:ℝ) • v) hp).hasFDerivAt.comp_hasDerivAt 0 d
    simpa only [Function.comp_def,zero_smul,add_zero] using a
  let v := fun i => L (u i)
  have eq (t : ℝ) (i : Fin n) : (x + t • v) i = T ((x + t • u) i) := by
    have e := hL (x i + t • u i)
    rw [map_add,map_smul,hL (x i),fix] at e
    change x i + t • L (u i) = T (x i + t • u i)
    rw [← sub_add_cancel (T _) (T 0),← e]
    abel
  have a := der v
  have he : (fun t : ℝ => measurements G p (x + t • v)) =
      fun t => measurements G p (x + t • u) := by
    funext t e
    unfold measurements
    rw [eq,eq,iso]
  rw [he] at a
  funext e
  have z := congrFun (a.unique (der u)) e
  rw [deriv_apply,deriv_apply] at z
  exact mul_left_cancel₀ (show p ≠ 0 by linarith) z

theorem free_action (hn : 3 ≤ n) (hp : 1 < p) (rank : 2*n-3 ≤ rowRank G p x)
    (T : Point 2 ≃ Point 2) (iso : ∀ a b, measureP p (T a) (T b) = measureP p a b)
    (fix : ∀ i, T (x i) = x i) : ∀ z, T z = z := by
  obtain ⟨L,hL⟩ := linear_part hp T iso
  suffices idL : ∀ z, L z = z by
    intro z
    have e := hL z
    rw [idL] at e
    have q := hL (x ⟨0,by omega⟩)
    rw [idL,fix] at q
    have zero : T 0 = 0 := by exact (sub_eq_self.mp q.symm)
    rwa [zero,sub_zero,eq_comm] at e
  by_contra! bad
  obtain ⟨z,hz⟩ := bad
  let w := L z - z
  have nz : w ≠ 0 := sub_ne_zero.mpr hz
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! all
    exact nz (funext all)
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, j ≠ k := exists_ne k
  let K := LinearMap.ker (rowMap G p x)
  have mem (a : Fin n → ℝ) (b : ℝ) :
      (fun i => a i • w + b • unitDir 2 j) ∈ K := by
    let u := fun i => a i • z
    have e : (fun i => a i • w + b • unitDir 2 j) =
        ((fun i => L (u i)) - u) + (fun _ => b • unitDir 2 j) := by
      funext i
      simp [u,w,smul_sub]
    apply LinearMap.mem_ker.mpr
    rw [e,map_add,map_sub,invariant_rate hp T iso fix L hL,sub_self,zero_add]
    funext f
    change rate (weights G p x) (fun _ => b • unitDir 2 j) f = 0
    simp [rate,diff]
  let A : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] K := {
    toFun := fun a => ⟨_,mem a.1 a.2⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      funext i
      simp [add_smul]; abel
    map_smul' := by
      intro a b
      apply Subtype.ext
      funext i
      simp [smul_add,mul_smul] }
  have inj : Injective A := by
    intro a b e
    have eq (i l) : a.1 i * w l + a.2 * unitDir 2 j l = b.1 i * w l + b.2 * unitDir 2 j l :=
      congrFun (congrFun (congrArg Subtype.val e) i) l
    have fst : a.1 = b.1 := by
      funext i
      apply mul_right_cancel₀ hk
      simpa [unitDir,Pi.single_apply,hj.symm] using eq i k
    exact Prod.ext fst (by simpa [fst,unitDir] using eq ⟨0,by omega⟩ j)
  have b := LinearMap.finrank_le_finrank_of_injective inj
  have dim := (rowMap G p x).finrank_range_add_finrank_ker
  change rowRank G p x + Module.finrank ℝ K = Module.finrank ℝ (Config n 2) at dim
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Module.finrank_self] at b
  simp only [Config,Point,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at dim
  change n + 1 ≤ Module.finrank ℝ K at b
  change rowRank G p x + Module.finrank ℝ K = n * 2 at dim
  omega
end Rigidity
