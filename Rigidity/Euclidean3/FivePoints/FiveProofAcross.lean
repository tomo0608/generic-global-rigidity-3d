module

public import Rigidity.Euclidean3.FivePoints.FiveProofTwin

@[expose] public section

/-! Transfer the three equations past both deleted neighbours. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
open Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

def edgeForm (p : Config n 4) (i j : Fin n) : Config n 4 →ₗ[ℝ] ℝ where
  toFun q := sigma p q i j
  map_add' q r := by simp only [sigma,Pi.add_apply,dotProduct_add]; ring
  map_smul' t q := by
    simp only [sigma,Pi.smul_apply,dotProduct_smul,RingHom.id_apply,smul_add]

namespace Six
variable {d : Six G V S p u v a M} {e : Six G V S p u w a M}
local notation "J₁" => Finset.erase (V.erase u) v
local notation "J₂" => Finset.erase (V.erase u) w
local notation "J₀" => Finset.erase J₁ w
local notation "W₁" => W G J₁ p u a M
local notation "W₂" => W G J₂ p u a M
local notation "W₀" => W G J₀ p u a M
local notation "B₁" => nbr G (V.erase u) v
local notation "B₂" => nbr G (V.erase u) w
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "Y₂" => Finset.erase (nbr G V u) w
local notation "Δ" => Finset.erase Y₁ w

def defect (d : Six G V S p u v a M) (j : Fin n) (t : ℝ) (i : Fin n) :=
  edgeForm p i j - t • line d.alpha (p i)

namespace Twin
variable (c : Twin d e) {t : ℝ} (hj : j ∈ nbr G (V.erase u) v)
  (rat : ∀ q ∈ W G ((V.erase u).erase v) p u a M, d.beta j q = t • d.alpha q)
include c hj rat

lemma zero (i) (hi : i ∈ Δ) (q) (m : q ∈ e.K) : d.defect j t i q = 0 :=
  sub_eq_zero.mpr (c.on_K hj rat hi m)

lemma diff (f : Raw e) (q) (m : q ∈ e.K) (r) (k : r ∈ e.K) (x : Point 4) :
    ∃ s : ℝ, ∀ i ∈ Δ,
      x ⬝ᵥ f.grad (d.defect j t i) q = line d.alpha (p i) q * s ∧
      x ⬝ᵥ f.grad (d.defect j t i) r = line d.alpha (p i) r * s := by
  let Q (l : Bool) := if l then r else q
  have mem (l) : Q l ∈ e.K := by cases l; exact m; exact k
  let extra : Unit ⊕ (Bool × Fin 4 × Fin 4) → ℝ :=
    Sum.elim (fun _ => t) (fun y => d.X (Q y.1) y.2.1 y.2.2)
  obtain ⟨R,h,dw,dp,ex,der⟩ := e.move Q (fun l => (mem l).1) x extra
  let dt := h (.inl ())
  have de : R.relate t dt := ex (.inl ())
  refine ⟨-dt,fun i hi => ?_⟩
  have iw := (mem_erase.mp hi).1
  have jw := (mem_erase.mp (c.oldB hj)).1
  have test (l) : x ⬝ᵥ f.grad (d.defect j t i) (Q l) = line d.alpha (p i) (Q l) * -dt := by
    obtain ⟨s,z⟩ := der l
    let A : Mat4 := .of fun i j => h (.inr (l,i,j))
    have mat : R.mat (d.X (Q l)) A := fun i j => ex (.inr (l,i,j))
    have a := (d.hx.derivative c.outside dp z.rate mat).2
    change R.vec (d.alpha (Q l)) (d.alpha s) at a
    have b := R.add (Rule.dot (dp i iw) (z.rate j jw)) (Rule.dot (dp j jw) (z.rate i iw))
    change R.relate (sigma p (Q l) i j) _ at b
    rw [c.on_K hj rat hi (mem l)] at b
    have g := R.unique b (R.mul de (Rule.dot (dp i iw) a))
    simp only [zero_dotProduct,add_zero] at g
    obtain ⟨aa,bb⟩ := e.rate (mem l) dw z
    have u := f.equation (d.defect j t i) (c.zero hj rat i hi) z.mem
    rw [aa,bb] at u
    have eq : d.defect j t i s = dt * (p i ⬝ᵥ d.alpha (Q l)) := by
      change p i ⬝ᵥ s j + p j ⬝ᵥ s i - t * (p i ⬝ᵥ d.alpha s) = _
      linear_combination g
    rw [Raw.grad,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    change _ = (p i ⬝ᵥ d.alpha (Q l)) * -dt
    linear_combination u - eq
  exact ⟨test false,test true⟩

lemma second_side (hi : i ∈ Δ) (m : q ∈ W₂) : d.defect j t i q = 0 := by
  obtain ⟨f⟩ := e.raw c.jt
  exact f.vanish (H := fun i => line d.alpha (p i))
    (fun _ m => c.inject m) (c.zero hj rat) (c.diff hj rat f) _ hi _ m

lemma extension_zero (hi : i ∈ Δ) (m : q ∈ W₀) (y : d.tests q = 0) : d.defect j t i q = 0 := by
  let r := Function.update q v (-((d.X q)ᵀ *ᵥ p v))
  have mr : r ∈ W₂ := by
    have o : Motion (restrict G ((J₂).erase v)) p q := by rw [erase_right_comm]; exact m.1
    refine ⟨update_motion o _ ?_ ?_,?_⟩
    · rw [polar_flip,neg_eq_zero]
      exact congrArg Prod.snd y
    · intro b hb
      obtain ⟨g,l⟩ := mem_filter.mp hb
      have h : b ∈ B₁ := mem_filter.mpr ⟨(mem_erase.mp g).2,l⟩
      rw [polar_flip]
      by_cases z : b = d.b
      · subst b
        have x : p v ⬝ᵥ (q d.b - d.X q *ᵥ p d.b) = 0 := congrArg Prod.fst y
        rw [dotProduct_sub] at x
        linarith
      rw [d.hx.fit q _ (mem_erase.mpr ⟨z,h⟩),neg_add_cancel]
    change first p u a M r = 0
    rw [d.k.test_same (r := q) u (fun i hi => Function.update_of_ne
      (fun e : i = v => d.out (e ▸ hi)) _ _)]
    exact m.2
  have l := c.second_side hj rat hi mr
  have z : d.alpha r = d.alpha q :=
    d.hx.same (fun a ha => Function.update_of_ne (mem_erase.mp (nbr_subset ha)).1 _ _)
  change sigma p r i j - t * (p i ⬝ᵥ d.alpha r) = 0 at l
  rw [z,sigma,show r j = q j from Function.update_of_ne (mem_erase.mp (nbr_subset hj)).1 _ _,
    show r i = q i from Function.update_of_ne (mem_erase.mp (mem_erase.mp hi).2).1 _ _] at l
  exact l

theorem across (hi : i ∈ Δ) (m : q ∈ W₀) : sigma p q i j = t * (p i ⬝ᵥ d.alpha q) := by
  have test : d.tests q ∈ (W₁).map d.tests := by rw [d.tests_full c.jt]; trivial
  obtain ⟨r,mr,h⟩ := test
  have r0 : r ∈ W₀ := ⟨restrict_motion (G := G) (V := J₁) mr.1 w,mr.2⟩
  have u := c.extension_zero hj rat hi (Submodule.sub_mem _ m r0)
    (by rw [map_sub,h,sub_self])
  have z : d.defect j t i r = 0 := by
    change sigma p r i j - t * (p i ⬝ᵥ d.alpha r) = 0
    rw [d.edge_value (mem_erase.mp hi).2,rat _ mr,dotProduct_smul,smul_eq_mul,sub_self]
  rw [map_sub,z,sub_zero] at u
  exact sub_eq_zero.mp u

end Twin
end Six
end Rigidity.E3.FiveProof
