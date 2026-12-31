module

public import Rigidity.Euclidean3.LocalRigidity.Matroids

@[expose] public section

/-! JT Definition 4.1, Lemma 4.2 and Theorem 4.4 in homogeneous coordinates.
The predicates on a graph inspect the full motion space, including rotations. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {S : Finset (Fin n)} {p q : Config n 4}
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

def sigma (p q : Config n 4) (i j : Fin n) := p i ⬝ᵥ q j + p j ⬝ᵥ q i
def VertexMotion (p q : Config n 4) : Prop := ∀ i, p i ⬝ᵥ q i = 0
def Motion (G : Graph n) (p q : Config n 4) : Prop :=
  VertexMotion p q ∧ ∀ i j, G.Adj i j → sigma p q i j = 0

def Fits (S : Finset (Fin n)) (p q : Config n 4) (A : Mat4) : Prop :=
  ∀ i ∈ S, q i = A *ᵥ p i
def TrivialOn (S : Finset (Fin n)) (p q : Config n 4) : Prop :=
  ∃ K : Mat4, Kᵀ = -K ∧ Fits S p q K
def AffineOn (S : Finset (Fin n)) (p q : Config n 4) : Prop := ∃ A, Fits S p q A

def FixedPair (U : Set (Config n 4)) (p : Config n 4) (i j : Fin n) : Prop :=
  ∀ q ∈ U, sigma p q i j = 0
def Pinned (D : Finset (Fin n)) (q : Config n 4) : Prop := ∀ i ∈ D, q i = 0

def AffineNontrivial (U : Set (Config n 4)) (S : Finset (Fin n)) (p : Config n 4) : Prop :=
  (∀ q ∈ U, AffineOn S p q) ∧ ∃ q ∈ U, ¬ TrivialOn S p q

def BadA (U : Set (Config n 4)) (S : Finset (Fin n)) (p : Config n 4) : Prop :=
  AffineNontrivial U S p ∧ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ FixedPair U p i j

def BadB (U : Set (Config n 4)) (S : Finset (Fin n)) (p : Config n 4) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
    let D := S \ {a,b}
    (∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair U p i j) ∧
    (∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ q ∈ U, Pinned D q → q b = ρ • q a) ∧
    ∃ q ∈ U, Pinned D q ∧ q a ≠ 0

def OneDimOn (U : Set (Config n 4)) (S : Finset (Fin n)) (p : Config n 4) : Prop :=
  ∃ q ∈ U, ¬ TrivialOn S p q ∧ ∀ r ∈ U, ∃ t : ℝ, TrivialOn S p (r - t • q)

/-- For S = Fin 5, Y = S - o, the dependence is normalized to coefficient
one at o. Its evaluation on q is precisely the interpolation residual. -/
def DependentForms (p : Config 5 4) (U : Submodule ℝ (Config 5 4)) (o : Fin 5) : Prop :=
  ∀ (y : Point 4) (q : Config 5 4), q ∈ U → ∀ r ∈ U, ∀ A B : Mat4,
    Fits (univ.erase o) p q A → Fits (univ.erase o) p r B →
      (y ⬝ᵥ A *ᵥ y) * (y ⬝ᵥ (r o - B *ᵥ p o)) =
      (y ⬝ᵥ B *ᵥ y) * (y ⬝ᵥ (q o - A *ᵥ p o))

namespace Source
def jt42 : Prop :=
  ∀ p : Config 5 4, AlgebraicGeneric p → ∀ U : Submodule ℝ (Config 5 4),
    (∀ q, TrivialOn univ p q → q ∈ U) → (∀ q ∈ U, VertexMotion p q) →
    8 ≤ Module.finrank ℝ U → ∀ o : Fin 5, DependentForms p U o →
    (∀ q ∈ U, AffineOn univ p q) ∨ BadB U univ p ∨
      ∃ X : Finset (Fin 5), X.card = 4 ∧ ∀ q ∈ U, TrivialOn X p q

def jt44 : Prop :=
  ∀ {n} (G : Graph n) (p : Config n 4), AlgebraicGeneric p →
    ∀ S : Finset (Fin n), S.card = 5 →
      ¬ BadA {q | Motion G p q} S p ∧ ¬ BadB {q | Motion G p q} S p
end Source

def addPair (G : Graph n) (i j : Fin n) : Graph n :=
  G ⊔ SimpleGraph.fromRel (fun a b => a = i ∧ b = j)

lemma motion_addPair (m : Motion G p q) {i j} (h : sigma p q i j = 0) :
    Motion (addPair G i j) p q := by
  refine ⟨m.1,?_⟩
  intro a b e
  rcases e with e | e
  · exact m.2 a b e
  rcases (SimpleGraph.fromRel_adj _ _ _).mp e with ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact h
  simpa [sigma,add_comm] using h

lemma motion_sub {r : Config n 4} (m : Motion G p q) (m' : Motion G p r) (t : ℝ) :
    Motion G p (r - t • q) := by
  constructor
  · intro i
    simp [dotProduct_sub,dotProduct_smul,m.1 i,m'.1 i]
  intro i j e
  simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have h := m.2 i j e
  have h' := m'.2 i j e
  unfold sigma at h h'
  linear_combination h' - t * h

theorem affine_fixed_trivial (jt : Source.jt44) (hp : AlgebraicGeneric p) (size : S.card = 5)
    (aff : ∀ q, Motion G p q → AffineOn S p q) {i j} (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) (fix : FixedPair {q | Motion G p q} p i j) (m : Motion G p q) :
    TrivialOn S p q := by
  by_contra bad
  exact (jt G p hp S size).1 ⟨⟨aff,q,m,bad⟩,i,hi,j,hj,ne,fix⟩

theorem pinned_zero (jt : Source.jt44) (hp : AlgebraicGeneric p) (size : S.card = 5)
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (fix : ∀ i ∈ S \ {a,b}, ∀ j ∈ S \ {a,b}, i ≠ j → FixedPair {q | Motion G p q} p i j)
    {ρ : ℝ} (nz : ρ ≠ 0) (ratio : ∀ q, Motion G p q → Pinned (S \ {a,b}) q → q b = ρ • q a)
    (m : Motion G p q) (pin : Pinned (S \ {a,b}) q) : q a = 0 ∧ q b = 0 := by
  have z : q a = 0 := by
    by_contra bad
    exact (jt G p hp S size).2 ⟨a,ha,b,hb,ne,fix,⟨ρ,nz,ratio⟩,q,m,pin,bad⟩
  exact ⟨z,by rw [ratio q m pin,z,smul_zero]⟩

theorem affine_one_dim (jt : Source.jt44) (hp : AlgebraicGeneric p) (size : S.card = 5)
    (h : AffineNontrivial {q | Motion G p q} S p) : OneDimOn {q | Motion G p q} S p := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have nf : ¬ FixedPair {q | Motion G p q} p i j :=
    fun fix => (jt G p hp S size).1 ⟨h,i,hi,j,hj,ne,fix⟩
  unfold FixedPair at nf
  push_neg at nf
  obtain ⟨q,m,nz⟩ := nf
  have e : (addPair G i j).Adj i j := Or.inr
    ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,.inl ⟨rfl,rfl⟩⟩)
  have reduce (r) (mr : Motion G p r) :
      TrivialOn S p (r - (sigma p r i j / sigma p q i j) • q) := by
    apply affine_fixed_trivial jt hp size (G := addPair G i j)
      (fun z mz => h.1 z ⟨mz.1,fun a b adj => mz.2 a b (.inl adj)⟩) hi hj ne
      (fun z mz => mz.2 i j e)
    apply motion_addPair (motion_sub m mr _)
    rw [show ∀ t : ℝ, sigma p (r - t • q) i j = sigma p r i j - t * sigma p q i j by
      intro t
      simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
      ring,div_mul_cancel₀ _ nz,sub_self]
  refine ⟨q,m,?_,fun r mr => ⟨_,reduce r mr⟩⟩
  rintro ⟨K,sk,fit⟩
  apply nz
  rw [sigma,fit i hi,fit j hj,dotProduct_mulVec]
  rw [← mulVec_transpose,sk,neg_mulVec,neg_dotProduct,dotProduct_comm]
  ring

end Rigidity.E3
