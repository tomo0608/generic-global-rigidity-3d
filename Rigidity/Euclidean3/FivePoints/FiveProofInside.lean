module

public import Rigidity.Euclidean3.FivePoints.FiveProofOutside

@[expose] public section

/-! Internal vertices of small degree. Differentiating in directions
tangent to the quadric replaces polynomial specialization. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V B : Finset (Fin n)} {p q r : Config n 4}
  {v i j w : Fin n} {A : Mat4}

lemma Minimal.fit_update (hp : AlgebraicGeneric p) (c : Minimal G V S p) (hv : v ∈ S)
    {x : Point 4} (m : Motion (restrict G V) p (Function.update q v x))
    (fit : Fits (S.erase v) p q A) : x = A *ᵥ p v := by
  obtain ⟨K,k⟩ := c.aff.1 _ m
  have eq : K = A := by
    refine fits_eq hp (S := S.erase v) (by rw [card_erase_of_mem hv,c.size]) ?_ fit
    intro i hi
    simpa [(mem_erase.mp hi).1] using k i (mem_erase.mp hi).2
  simpa [eq] using k v hv

lemma Minimal.diag (hp : AlgebraicGeneric p) (c : Minimal G V S p) (hv : v ∈ S)
    {x : Point 4} (m : Motion (restrict G V) p (Function.update q v x))
    (fit : Fits (S.erase v) p q A) : quadratic A (p v) = 0 := by
  have h := m.1 v
  rw [Function.update_self,c.fit_update hp hv m fit] at h
  exact h

def ExtTest (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) (v : Fin n) :=
  ∀ r M, Motion (restrict G (V.erase v)) p r → Fits (S.erase v) p r M →
    quadratic M (p v) = 0 → Motion (restrict G V) p (Function.update r v (M *ᵥ p v))

lemma Minimal.ext_test (jt : Source.jt44) (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (hv : v ∈ S) (small : (nbr G V v).card ≤ 4) : ExtTest G V S p v := by
  have cs : (S.erase v).card = 4 := by rw [card_erase_of_mem hv,c.size]
  have big : 4 ≤ (V.erase v).card := cs.ge.trans (card_le_card (erase_subset_erase v c.sub))
  obtain ⟨B,bs,_,sz⟩ := exists_subsuperset_card_eq
    (show nbr G V v ⊆ V.erase v from nbr_subset) small big
  obtain ⟨L,l⟩ := interpolation hp sz
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S.erase v).card by omega)
  obtain ⟨q,m,nt⟩ := c.aff.2
  obtain ⟨A,f⟩ := c.aff.1 q m
  have zm : quadratic A (p v) = 0 := by
    have h : p v ⬝ᵥ q v = 0 := m.1 v
    rw [f v hv] at h
    exact h
  obtain ⟨R,dq,dA,dv,dp,d,da⟩ := ruleAt hp v (p i) q A
  let s := Function.update dq v 0
  have ms : Motion (restrict G (V.erase v)) p s := derivative_delete (restrict_motion m v) dp d
  have fs : Fits (S.erase v) p s dA := derivative_fits
    (fun k hk => f k (mem_erase.mp hk).2) (notMem_erase v S) dp d da
  have nz : quadratic dA (p v) ≠ 0 := by
    intro z
    have t := diff_quad da dv zm
    rw [z,zero_add,polar_eval,← f i (mem_erase.mp hi).2,← f v hv] at t
    exact moving_pair jt hp c.size c.aff.1 m nt (mem_erase.mp hi).2 hv (mem_erase.mp hi).1 t
  have nz' : quadratic (L s) (p v) ≠ 0 :=
    fun h => nz (c.diag hp hv (extend ms bs (l s) h) fs)
  intro r M mr g z
  let t := quadratic (L r) (p v) / quadratic (L s) (p v)
  have ff : Fits (S.erase v) p (r - t • s) (M - t • dA) := by
    intro k hk
    rw [Pi.sub_apply,Pi.smul_apply,g k hk,fs k hk,sub_mulVec,smul_mulVec]
  have test : quadratic (L (r - t • s)) (p v) = 0 := by
    rw [map_sub,map_smul,quad_sub,div_mul_cancel₀ _ nz',sub_self]
  have z' := c.diag hp hv (extend (motion_sub ms mr t) bs (l _) test) ff
  rw [quad_sub,z,zero_sub,neg_eq_zero] at z'
  have u := (mul_eq_zero.mp z').resolve_right nz
  have e : quadratic (L r) (p v) = 0 := by
    simpa [t,nz'] using u
  have k := extend mr bs (l _) e
  rwa [c.fit_update hp hv k g] at k

lemma Minimal.at_least_four (jt : Source.jt44) (hp : AlgebraicGeneric p)
    (c : Minimal G V S p) (hv : v ∈ S) : 4 ≤ (nbr G V v).card := by
  by_contra! small
  obtain ⟨q,m,nt⟩ := c.aff.2
  obtain ⟨A,f⟩ := c.aff.1 _ m
  have cs : (S.erase v).card = 4 := by rw [card_erase_of_mem hv,c.size]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S.erase v).card by omega)
  obtain ⟨R,dq,dA,dv,dp,d,da⟩ := ruleAt hp v (p i) q A
  have ms := derivative_delete (restrict_motion m v) dp d
  have fs : Fits (S.erase v) p (Function.update dq v 0) dA := derivative_fits
    (fun k hk => f k (mem_erase.mp hk).2) (notMem_erase v S) dp d da
  have big := card_le_card c.sub
  rw [c.size] at big
  have sub : insert v (nbr G V v) ⊆ V := insert_subset (c.sub hv) (filter_subset _ _)
  obtain ⟨B,bs,_,sz⟩ := exists_subsuperset_card_eq sub
    (by have := card_insert_le v (nbr G V v); omega : _ ≤ 4) (by omega)
  obtain ⟨L,l⟩ := interpolation hp sz
  have z : quadratic (L (Function.update dq v 0)) (p v) = 0 := by
    rw [quadratic,← l _ v (bs (mem_insert_self _ _)),Function.update_self,dotProduct_zero]
  have t := c.diag hp hv (extend ms (Subset.trans (subset_insert _ _) bs) (l _) z) fs
  have zq : quadratic A (p v) = 0 := by
    rw [quadratic,← f v hv]
    exact m.1 v
  have u := diff_quad da dv zq
  rw [t,zero_add,polar_eval,← f i (mem_erase.mp hi).2,← f v hv] at u
  exact moving_pair jt hp c.size c.aff.1 m nt (mem_erase.mp hi).2 hv (mem_erase.mp hi).1 u

end Rigidity.E3.FiveProof
