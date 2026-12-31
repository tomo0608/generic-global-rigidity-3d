module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadTest

@[expose] public section

/-! JT Lemma 5.8. Outside the marked set the linear test is stable under
two successive differentiations at the deleted vertex. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n}

lemma Mark.vanish (hp : AlgebraicGeneric p) (k : Mark F G V S p) (hv : v ∈ V)
    (out : v ∉ S) (bs : nbr G V v ⊆ B) (sz : B.card = 4)
    (m : Motion (restrict G (V.erase v)) p q) (af : Pass F S p q) (f : Fits B p q A) :
    quadratic A (p v) = 0 := by
  obtain ⟨r,mr,bad⟩ := k.deleted hv out (H := G) le_rfl (fun _ h => restrict_motion h _)
  obtain ⟨L,h⟩ := interpolation hp sz
  by_contra nz
  let t := quadratic (L r) (p v) / quadratic A (p v)
  have z : quadratic (L r - t • A) (p v) = 0 := by
    rw [quad_sub,div_mul_cancel₀ _ nz,sub_self]
  have g : Fits B p (r - t • q) (L r - t • A) := by
    intro i hi
    rw [Pi.sub_apply,Pi.smul_apply,h r i hi,f i hi,sub_mulVec,smul_mulVec]
  exact bad (pass_back (k.restore out (k.holds _ (extend (motion_sub m mr t) bs g z))) af)

lemma Mark.polar_zero (hp : AlgebraicGeneric p) (k : Mark F G V S p) (hv : v ∈ V)
    (out : v ∉ S) (bs : nbr G V v ⊆ B) (sz : B.card = 4) (bv : v ∉ B)
    (m : Motion (restrict G (V.erase v)) p q) (af : Pass F S p q) (f : Fits B p q A) :
    polar A (p v) = 0 := by
  have z := k.vanish hp hv out bs sz m af f
  obtain ⟨M,g⟩ := af
  let a := polar A (p v)
  -- Include both interpolants in a single list of values.
  obtain ⟨R,dq,dA,dM,da,dm,dv,dp,dr⟩ := two_rules hp v a q A M
  have t := k.vanish hp hv out bs sz (derivative_delete m dp dr)
    (k.diff out g dp dr dm) (derivative_fits f bv dp dr da)
  have b := diff_quad da dv z
  rw [t,zero_add] at b
  simpa [a] using b

lemma Mark.skew (hp : AlgebraicGeneric p) (k : Mark F G V S p) (hv : v ∈ V)
    (out : v ∉ S) (bs : nbr G V v ⊆ B) (sz : B.card = 4) (bv : v ∉ B)
    (m : Motion (restrict G V) p q) (f : Fits B p q A) : Aᵀ = -A := by
  have af := k.holds _ m
  have z := k.polar_zero hp hv out bs sz bv (restrict_motion m _) af f
  obtain ⟨M,g⟩ := af
  apply skew_of_quadratic
  intro a
  obtain ⟨R,dq,dA,dM,da,dm,dv,dp,dr⟩ := two_rules hp v a q A M
  have t := k.polar_zero hp hv out bs sz bv (derivative_delete (restrict_motion m _) dp dr)
    (k.diff out g dp dr dm) (derivative_fits f bv dp dr da)
  have dQ : R.mat (A + Aᵀ) (dA + dAᵀ) := fun i j => R.add (da i j) (da j i)
  have hq := Rule.vecEq (Rule.mv dQ dv) (show R.vec 0 0 from fun _ => R.zero) z
  change polar A a + polar dA (p v) = 0 at hq
  rw [t,add_zero] at hq
  have b := polar_eval A a a
  rw [hq,dotProduct_zero] at b
  unfold quadratic
  linarith

theorem Minimal.outside (hp : AlgebraicGeneric p) (c : Minimal G V S p) (hv : v ∈ V)
    (out : v ∉ S) : 5 ≤ (nbr G V v).card := by
  obtain ⟨F,k⟩ := c.mark hp
  by_contra! small
  have big : 4 ≤ (V.erase v).card := by
    have t := card_le_card c.sub
    rw [c.size] at t
    rw [card_erase_of_mem hv]; omega
  obtain ⟨B,bs,bv,sz⟩ := exists_subsuperset_card_eq
    (show nbr G V v ⊆ V.erase v from nbr_subset) (by omega : _ ≤ 4) big
  have no : v ∉ B := fun h => notMem_erase _ _ (bv h)
  obtain ⟨L,fit⟩ := interpolation hp sz
  let H := G ⊔ SimpleGraph.fromRel (fun i j => i ∈ B ∧ j ∈ B)
  have incl (q) (m : Motion (restrict G V) p q) : Motion (restrict H (V.erase v)) p q := by
    have sk := k.skew hp hv out bs sz no m (fit q)
    refine ⟨m.1,?_⟩
    intro i j e
    rcases e.2.2 with h|h
    · exact (restrict_motion m v).2 i j ⟨e.1,e.2.1,h⟩
    have ij : i ∈ B ∧ j ∈ B := ((SimpleGraph.fromRel_adj _ _ _).mp h).2.elim id And.symm
    rw [sigma,fit q i ij.1,fit q j ij.2]
    exact skew_pair sk _ _
  obtain ⟨q,m,bad⟩ := k.deleted hv out le_sup_left (H := H) incl
  have fixed (i) (hi : i ∈ B) (j) (hj : j ∈ B) : sigma p q i j = 0 := by
    by_cases e : i = j
    · subst j; simp [sigma,m.1 i]
    exact m.2 i j ⟨bv hi,bv hj,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨e,.inl ⟨hi,hj⟩⟩)⟩
  obtain ⟨M,sk,f⟩ := fixed_trivial hp sz.ge ⟨L q,fit q⟩ fixed
  have r : Motion (restrict G (V.erase v)) p q :=
    ⟨m.1,fun i j e => m.2 i j ⟨e.1,e.2.1,.inl e.2.2⟩⟩
  exact bad (k.restore out (k.holds _ (extend r bs f (skew_diag sk _))))

lemma Minimal.neighbour_nontrivial (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (hv : v ∈ V) (out : v ∉ S) (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (bs : nbr G V v ⊆ B) (bv : B ⊆ V.erase v) (big : 4 ≤ B.card) : ¬ TrivialOn B p q := by
  intro tr
  obtain ⟨F,k⟩ := c.mark hp
  let H := G ⊔ SimpleGraph.fromRel (fun i j => i ∈ B ∧ j ∈ B)
  have incl (r) (mr : Motion (restrict G V) p r) : Motion (restrict H (V.erase v)) p r := by
    obtain ⟨M,sk,f⟩ := c.spread hp m nt (Subset.trans bv (erase_subset _ _)) tr mr
    refine ⟨mr.1,?_⟩
    intro i j e
    rcases e.2.2 with h|h
    · exact (restrict_motion mr v).2 i j ⟨e.1,e.2.1,h⟩
    have ij : i ∈ B ∧ j ∈ B := ((SimpleGraph.fromRel_adj _ _ _).mp h).2.elim id And.symm
    rw [sigma,f i ij.1,f j ij.2]
    exact skew_pair sk _ _
  obtain ⟨r,mr,bad⟩ := k.deleted hv out (H := H) le_sup_left incl
  obtain ⟨M,sk,f⟩ := trivial_of_fixed hp big mr.1
    (fun i hi j hj ne => mr.2 i j ⟨bv hi,bv hj,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨ne,.inl ⟨hi,hj⟩⟩)⟩)
  have a : Motion (restrict G (V.erase v)) p r :=
    ⟨mr.1,fun i j e => mr.2 i j ⟨e.1,e.2.1,.inl e.2.2⟩⟩
  exact bad (k.restore out (k.holds _ (extend a bs f (skew_diag sk _))))


end Rigidity.E3.Bad
