module

public import Rigidity.Euclidean3.FivePoints.FiveProofDelete

@[expose] public section

/-! For an external vertex of degree at most four the extension test
is a single quadratic equation. Two differentiations at that vertex
force a trivial motion on the four interpolation points. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G H : Graph n} {S V B : Finset (Fin n)} {p q r : Config n 4}
  {v : Fin n} {A : Mat4}

lemma affine_restore (out : v ∉ S) {x : Point 4}
    (a : AffineOn S p (Function.update q v x)) : AffineOn S p q := by
  obtain ⟨K,f⟩ := a
  refine ⟨K,fun i hi => ?_⟩
  simpa [show i ≠ v from fun e => out (e ▸ hi)] using f i hi

lemma quad_sub (A B : Mat4) (x : Point 4) (t : ℝ) :
    quadratic (A - t • B) x = quadratic A x - t * quadratic B x := by
  rw [quadratic,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rfl

lemma Minimal.vanish (hp : AlgebraicGeneric p) (c : Minimal G V S p) (hv : v ∈ V)
    (out : v ∉ S) (bs : nbr G V v ⊆ B) (sz : B.card = 4)
    (m : Motion (restrict G (V.erase v)) p q) (af : AffineOn S p q) (f : Fits B p q A) :
    quadratic A (p v) = 0 := by
  obtain ⟨r,mr,bad⟩ := c.deleted hp hv out (H := G) (fun _ h => restrict_motion h _)
  obtain ⟨L,h⟩ := interpolation hp sz
  by_contra nz
  let t := quadratic (L r) (p v) / quadratic A (p v)
  have z : quadratic (L r - t • A) (p v) = 0 := by
    rw [quad_sub,div_mul_cancel₀ _ nz,sub_self]
  have g : Fits B p (r - t • q) (L r - t • A) := by
    intro i hi
    rw [Pi.sub_apply,Pi.smul_apply,h r i hi,f i hi,sub_mulVec,smul_mulVec]
  obtain ⟨K,k⟩ := affine_restore out (c.aff.1 _ (extend (motion_sub m mr t) bs g z))
  obtain ⟨M,l⟩ := af
  apply bad
  refine ⟨K + t • M,fun i hi => ?_⟩
  have a := k i hi
  rw [Pi.sub_apply,Pi.smul_apply,l i hi] at a
  rw [add_mulVec,smul_mulVec,← a,sub_add_cancel]

lemma two_rules (hp : AlgebraicGeneric p) (v : Fin n) (a : Point 4)
    (q : Config n 4) (A M : Mat4) :
    ∃ R : Rule, ∃ dq : Config n 4, ∃ dA dM : Mat4, R.mat A dA ∧ R.mat M dM ∧
      R.vec (p v) a ∧ (∀ i, i ≠ v → R.vec (p i) 0) ∧ ∀ i, R.vec (q i) (dq i) := by
  let y : (Fin n × Fin 4) ⊕ ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4)) → ℝ :=
    Sum.elim (flat q) (Sum.elim (fun e => A e.1 e.2) (fun e => M e.1 e.2))
  let w := fun i : Fin n × Fin 4 => if i.1 = v then a i.2 else 0
  obtain ⟨R,u,h⟩ := Rule.direction hp w y
  choose d e using h
  let dq : Config n 4 := fun i k => d (.inl (i,k))
  let dA : Mat4 := .of fun i k => d (.inr (.inl (i,k)))
  let dM : Mat4 := .of fun i k => d (.inr (.inr (i,k)))
  have da : R.mat A dA := fun i k => e (.inr (.inl (i,k)))
  have dm : R.mat M dM := fun i k => e (.inr (.inr (i,k)))
  have dv : R.vec (p v) a := fun k => by simpa [flat,w] using u (v,k)
  have dp (i) (ne : i ≠ v) : R.vec (p i) 0 := fun k => by simpa [flat,w,ne] using u (i,k)
  have dr (i) : R.vec (q i) (dq i) := fun k => e (.inl (i,k))
  exact ⟨R,dq,dA,dM,da,dm,dv,dp,dr⟩

lemma Minimal.polar_zero (hp : AlgebraicGeneric p) (c : Minimal G V S p) (hv : v ∈ V)
    (out : v ∉ S) (bs : nbr G V v ⊆ B) (sz : B.card = 4) (bv : v ∉ B)
    (m : Motion (restrict G (V.erase v)) p q) (af : AffineOn S p q) (f : Fits B p q A) :
    polar A (p v) = 0 := by
  have z := c.vanish hp hv out bs sz m af f
  obtain ⟨M,g⟩ := af
  let a := polar A (p v)
  -- Include both interpolants in a single list of values.
  obtain ⟨R,dq,dA,dM,da,dm,dv,dp,dr⟩ := two_rules hp v a q A M
  have t := c.vanish hp hv out bs sz (derivative_delete m dp dr)
    ⟨dM,derivative_fits g out dp dr dm⟩ (derivative_fits f bv dp dr da)
  have b := diff_quad da dv z
  rw [t,zero_add] at b
  simpa [a] using b

lemma Minimal.skew (hp : AlgebraicGeneric p) (c : Minimal G V S p) (hv : v ∈ V)
    (out : v ∉ S) (bs : nbr G V v ⊆ B) (sz : B.card = 4) (bv : v ∉ B)
    (m : Motion (restrict G V) p q) (f : Fits B p q A) : Aᵀ = -A := by
  have af := c.aff.1 _ m
  have z := c.polar_zero hp hv out bs sz bv (restrict_motion m _) af f
  obtain ⟨M,g⟩ := af
  apply skew_of_quadratic
  intro a
  obtain ⟨R,dq,dA,dM,da,dm,dv,dp,dr⟩ := two_rules hp v a q A M
  have t := c.polar_zero hp hv out bs sz bv (derivative_delete (restrict_motion m _) dp dr)
    ⟨dM,derivative_fits g out dp dr dm⟩ (derivative_fits f bv dp dr da)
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
    have sk := c.skew hp hv out bs sz no m (fit q)
    refine ⟨m.1,?_⟩
    intro i j e
    rcases e.2.2 with h|h
    · exact (restrict_motion m v).2 i j ⟨e.1,e.2.1,h⟩
    have ij : i ∈ B ∧ j ∈ B := ((SimpleGraph.fromRel_adj _ _ _).mp h).2.elim id And.symm
    rw [sigma,fit q i ij.1,fit q j ij.2]
    exact skew_pair sk _ _
  obtain ⟨q,m,bad⟩ := c.deleted hp hv out incl
  have fixed (i) (hi : i ∈ B) (j) (hj : j ∈ B) : sigma p q i j = 0 := by
    by_cases e : i = j
    · subst j; simp [sigma,m.1 i]
    exact m.2 i j ⟨bv hi,bv hj,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨e,.inl ⟨hi,hj⟩⟩)⟩
  obtain ⟨M,sk,f⟩ := fixed_trivial hp sz.ge ⟨L q,fit q⟩ fixed
  have r : Motion (restrict G (V.erase v)) p q :=
    ⟨m.1,fun i j e => m.2 i j ⟨e.1,e.2.1,.inl e.2.2⟩⟩
  exact bad (affine_restore out (c.aff.1 _ (extend r bs f (skew_diag sk _))))

end Rigidity.E3.FiveProof
