module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadOutside
public import Rigidity.Euclidean3.FivePoints.FiveProofTangent

@[expose] public section

/-! JT Lemma 5.9 for the affine type. At degree at most three,
every deleted motion extends. At degree four a moving pair suffices
to get the tangent test used at the end of Proposition 5.10. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}

lemma lift_small (hp : AlgebraicGeneric p) (big : 4 ≤ V.card)
    (hv : v ∈ V) (small : (nbr G V v).card ≤ 3)
    (m : Motion (restrict G (V.erase v)) p q) :
    ∃ x, Motion (restrict G V) p (Function.update q v x) := by
  have sub : insert v (nbr G V v) ⊆ V := insert_subset hv (filter_subset _ _)
  obtain ⟨B,bs,_,sz⟩ := exists_subsuperset_card_eq sub
    (by have := card_insert_le v (nbr G V v); omega : _ ≤ 4) big
  obtain ⟨L,l⟩ := interpolation hp sz
  have z : quadratic (L q) (p v) = 0 := by
    rw [quadratic,← l _ v (bs (mem_insert_self _ _))]
    exact m.1 v
  exact ⟨_,extend m (Subset.trans (subset_insert _ _) bs) (l _) z⟩

lemma Minimal.fit_update (hp : AlgebraicGeneric p) (c : Minimal G V S p) (aff : AffineNontrivial (motions G V p) S p) (hv : v ∈ S)
    {x : Point 4} (m : Motion (restrict G V) p (Function.update q v x))
    (fit : Fits (S.erase v) p q A) : x = A *ᵥ p v := by
  obtain ⟨K,k⟩ := aff.1 _ m
  have eq : K = A := by
    refine fits_eq hp (S := S.erase v) (by rw [card_erase_of_mem hv,c.size]) ?_ fit
    intro i hi
    simpa [(mem_erase.mp hi).1] using k i (mem_erase.mp hi).2
  simpa [eq] using k v hv

lemma Minimal.diag (hp : AlgebraicGeneric p) (c : Minimal G V S p) (aff : AffineNontrivial (motions G V p) S p) (hv : v ∈ S)
    {x : Point 4} (m : Motion (restrict G V) p (Function.update q v x))
    (fit : Fits (S.erase v) p q A) : quadratic A (p v) = 0 := by
  have h := m.1 v
  rw [Function.update_self,c.fit_update hp aff hv m fit] at h
  exact h

lemma Minimal.ext_test (hp : AlgebraicGeneric p) (c : Minimal G V S p) (aff : AffineNontrivial (motions G V p) S p)
    (hv : v ∈ S) (small : (nbr G V v).card ≤ 4)
    (hi : i ∈ S.erase v) (miss : ¬ G.Adj i v) : ExtTest G V S p v := by
  have cs : (S.erase v).card = 4 := by rw [card_erase_of_mem hv,c.size]
  have big : 4 ≤ (V.erase v).card := cs.ge.trans (card_le_card (erase_subset_erase v c.sub))
  obtain ⟨B,bs,_,sz⟩ := exists_subsuperset_card_eq
    (show nbr G V v ⊆ V.erase v from nbr_subset) small big
  obtain ⟨L,l⟩ := interpolation hp sz
  obtain ⟨q,m,nt⟩ := aff.2
  obtain ⟨A,f⟩ := aff.1 q m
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
    exact c.active hp m nt (mem_erase.mp hi).2 hv (mem_erase.mp hi).1 miss t
  have nz' : quadratic (L s) (p v) ≠ 0 :=
    fun h => nz (c.diag hp aff hv (extend ms bs (l s) h) fs)
  intro r M mr g z
  let t := quadratic (L r) (p v) / quadratic (L s) (p v)
  have ff : Fits (S.erase v) p (r - t • s) (M - t • dA) := by
    intro k hk
    rw [Pi.sub_apply,Pi.smul_apply,g k hk,fs k hk,sub_mulVec,smul_mulVec]
  have test : quadratic (L (r - t • s)) (p v) = 0 := by
    rw [map_sub,map_smul,quad_sub,div_mul_cancel₀ _ nz',sub_self]
  have z' := c.diag hp aff hv (extend (motion_sub ms mr t) bs (l _) test) ff
  rw [quad_sub,z,zero_sub,neg_eq_zero] at z'
  have u := (mul_eq_zero.mp z').resolve_right nz
  have e : quadratic (L r) (p v) = 0 := by
    simpa [t,nz'] using u
  have k := extend mr bs (l _) e
  rwa [c.fit_update hp aff hv k g] at k


lemma Minimal.big (c : Minimal G V S p) : 4 ≤ V.card :=
  le_trans (by rw [c.size]; decide : 4 ≤ S.card) (card_le_card c.sub)

lemma Minimal.affine_degree (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (aff : AffineNontrivial (motions G V p) S p) (hv : v ∈ S) : 4 ≤ (nbr G V v).card := by
  by_contra! small
  have diag {r K} (mr : Motion (restrict G (V.erase v)) p r) (g : Fits (S.erase v) p r K) :
      quadratic K (p v) = 0 := by
    obtain ⟨x,h⟩ := lift_small hp c.big (c.sub hv) (by omega) mr
    exact c.diag hp aff hv h g
  have first {r K} (mr : Motion (restrict G (V.erase v)) p r) (g : Fits (S.erase v) p r K) :
      polar K (p v) = 0 := by
    obtain ⟨R,dr,dK,dv,dp,d,dk⟩ := ruleAt hp v (polar K (p v)) r K
    have z := diag (derivative_delete mr dp d) (derivative_fits g (notMem_erase _ _) dp d dk)
    have t := diff_quad dk dv (diag mr g)
    rw [z,zero_add] at t
    exact Four.dot_self_zero t
  obtain ⟨q,m,nt⟩ := aff.2
  obtain ⟨M,f⟩ := aff.1 _ m
  have g : Fits (S.erase v) p q M := fun i hi => f _ (mem_erase.mp hi).2
  have mr := restrict_motion m v
  have z := first mr g
  refine nt ⟨M,?_,f⟩
  apply skew_of_quadratic
  intro a
  obtain ⟨R,dq,dM,dv,dp,d,dm⟩ := ruleAt hp v a q M
  have t := first (derivative_delete mr dp d) (derivative_fits g (notMem_erase _ _) dp d dm)
  have dQ : R.mat (M + Mᵀ) (dM + dMᵀ) := fun i j => R.add (dm i j) (dm j i)
  have hq := Rule.vecEq (Rule.mv dQ dv) (show R.vec 0 0 from fun _ => R.zero) z
  change polar M a + polar dM (p v) = 0 at hq
  rw [t,add_zero] at hq
  have b := polar_eval M a a
  rw [hq,dotProduct_zero] at b
  unfold quadratic
  linarith

lemma tangent (hp : AlgebraicGeneric p) (c : Minimal G V S p) (aff : AffineNontrivial (motions G V p) S p) (hv : v ∈ S)
    (test : ExtTest G V S p v) (hi : i ∈ S.erase v) (hj : j ∈ S.erase v)
    (hw : w ∈ nbr G V v) (m : Motion (restrict G V) p q) :
    sigma p q v j * sigma p q i w = sigma p q v i * sigma p q j w ∧
    ∃ R : Rule, ∃ r, Motion (restrict G V) p r ∧
      R.relate (sigma p q i w) (sigma p r i w) ∧ R.relate (sigma p q j w) (sigma p r j w) ∧
      R.relate (sigma p q v i) (sigma p r v i - sigma p q v i * sigma p q i j) ∧
      R.relate (sigma p q v j) (sigma p r v j + sigma p q v j * sigma p q i j) := by
  let x := along p q v i j
  obtain ⟨A,f⟩ := aff.1 q m
  have niv := (mem_erase.mp hi).1
  have njv := (mem_erase.mp hj).1
  have nwv := (mem_erase.mp (nbr_subset hw)).1
  have is := (mem_erase.mp hi).2
  have js := (mem_erase.mp hj).2
  have e (k) (hk : k ∈ S) : p k ⬝ᵥ polar A (p v) = sigma p q v k := by
    rw [polar_eval,sigma,f _ hk,f v hv,add_comm]
  have z : x ⬝ᵥ polar A (p v) = 0 := by
    rw [show x = along p q v i j from rfl,along,sub_dotProduct,smul_dotProduct,smul_dotProduct,e i is,e j js,
      smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  obtain ⟨R,dq,dA,dv,dp,d,da⟩ := ruleAt hp v x q A
  have ms := derivative_delete (restrict_motion m v) dp d
  have fs : Fits (S.erase v) p (Function.update dq v 0) dA := derivative_fits
    (fun k hk => f k (mem_erase.mp hk).2) (notMem_erase v S) dp d da
  have zq : quadratic A (p v) = 0 := by rw [quadratic,← f v hv]; exact m.1 v
  have u := diff_quad da dv zq
  rw [z,add_zero] at u
  let r := Function.update (Function.update dq v 0) v (dA *ᵥ p v)
  have mr : Motion (restrict G V) p r := test _ _ ms fs u
  have ev : dq v = A *ᵥ x + dA *ᵥ p v := Rule.vecEq (d v) (Rule.mv da dv) (f v hv)
  have ev' : dq v = A *ᵥ x + r v := by simpa [r] using ev
  have other (k) (ne : k ≠ v) : dq k = r k := by simp [r,ne]
  have rel (k) (ne : k ≠ v) :
      R.relate (sigma p q v k) (sigma p r v k + (x ⬝ᵥ q k + p k ⬝ᵥ A *ᵥ x)) := by
    have t := R.add (Rule.dot dv (d k)) (Rule.dot (dp k ne) (d v))
    rw [ev',other k ne,dotProduct_add,zero_dotProduct,add_zero] at t
    unfold sigma
    convert t using 1
    ring
  have fix (k) (ne : k ≠ v) : R.relate (sigma p q k w) (sigma p r k w) := by
    have t := R.add (Rule.dot (dp k ne) (d w)) (Rule.dot (dp w nwv) (d k))
    simpa only [sigma,other k ne,other w nwv,zero_dotProduct,add_zero] using t
  refine ⟨?_,R,r,mr,fix i niv,fix j njv,?_,?_⟩
  · have adj : (restrict G V).Adj v w := ⟨c.sub hv,mem_filter.mp hw⟩
    have t := Rule.eqZero (rel w nwv) (m.2 _ _ adj)
    rw [mr.2 _ _ adj,zero_add] at t
    simp only [x,along,sub_dotProduct,smul_dotProduct,mulVec_sub,mulVec_smul,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,← f i is,← f j js] at t
    unfold sigma
    unfold sigma at t; linear_combination t
  · convert rel i niv using 1
    simp only [x,along,sub_dotProduct,smul_dotProduct,mulVec_sub,mulVec_smul,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,← f i is,← f j js,m.1 i,sigma]
    ring
  · convert rel j njv using 1
    simp only [x,along,sub_dotProduct,smul_dotProduct,mulVec_sub,mulVec_smul,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,← f i is,← f j js,m.1 j,sigma]
    ring

lemma fixed_inside (hp : AlgebraicGeneric p) (c : Minimal G V S p) (aff : AffineNontrivial (motions G V p) S p) (hv : v ∈ S)
    (test : ExtTest G V S p v) (hi : i ∈ S.erase v) (hj : j ∈ S.erase v)
    (hw : w ∈ nbr G V v) (m : Motion (restrict G V) p q)
    (nj : sigma p q v j ≠ 0) (nij : sigma p q i j ≠ 0) :
    sigma p q i w = 0 := by
  obtain ⟨eq,R,r,mr,x,y,u,t⟩ := tangent hp c aff hv test hi hj hw m
  have z := R.unique (R.mul t x) (show R.relate (sigma p q v j * sigma p q i w) _ by
    rw [eq]; exact R.mul u y)
  have a := (tangent hp c aff hv test hi hj hw mr).1
  have b := (tangent hp c aff hv test hi hj hw (motion_sub mr m 1)).1
  have sub (k l) : sigma p (q - (1 : ℝ) • r) k l = sigma p q k l - sigma p r k l := by
    simp only [one_smul,sigma,Pi.sub_apply,dotProduct_sub]
    ring
  simp only [sub] at b
  apply (mul_eq_zero.mp (show (2 * sigma p q v j * sigma p q i j) * sigma p q i w = 0 from ?_)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) nj) nij)
  linear_combination z + b - a + (sigma p q i j - 1) * eq


end Rigidity.E3.Bad
