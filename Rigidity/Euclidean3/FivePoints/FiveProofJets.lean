module

public import Rigidity.Euclidean3.Geometry.Polar
public import Rigidity.Euclidean3.Geometry.Jets

@[expose] public section

/-! Real linear combinations of the coordinate derivations. A finite list
of auxiliary real values can be differentiated in the same direction. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof

structure Rule where
  relate : ℝ → ℝ → Prop
  unique : ∀ {a da db}, relate a da → relate a db → da = db
  zero : relate 0 0
  add : ∀ {a b da db}, relate a da → relate b db → relate (a+b) (da+db)
  sub : ∀ {a b da db}, relate a da → relate b db → relate (a-b) (da-db)
  mul : ∀ {a b da db}, relate a da → relate b db → relate (a*b) (a*db+da*b)

namespace Rule

variable {R : Rule} {a b da db : ℝ}

def nil : Rule where
  relate _ d := d = 0
  unique h g := h.trans g.symm
  zero := rfl
  add := by intros; simp_all
  sub := by intros; simp_all
  mul := by intros; simp_all

def combine (P Q : Rule) (c : ℝ) : Rule where
  relate a da := ∃ x y, P.relate a x ∧ Q.relate a y ∧ da = c*x + y
  unique := by
    rintro _ _ _ ⟨x,y,h,k,rfl⟩ ⟨u,v,g,l,rfl⟩
    rw [P.unique h g,Q.unique k l]
  zero := ⟨0,0,P.zero,Q.zero,by ring⟩
  add := by
    rintro _ _ _ _ ⟨x,y,h,k,rfl⟩ ⟨u,v,g,l,rfl⟩
    exact ⟨_,_,P.add h g,Q.add k l,by ring⟩
  sub := by
    rintro _ _ _ _ ⟨x,y,h,k,rfl⟩ ⟨u,v,g,l,rfl⟩
    exact ⟨_,_,P.sub h g,Q.sub k l,by ring⟩
  mul := by
    rintro _ _ _ _ ⟨x,y,h,k,rfl⟩ ⟨u,v,g,l,rfl⟩
    exact ⟨_,_,P.mul h g,Q.mul k l,by ring⟩

def ofJet {K : IntermediateField ℚ ℝ} (D : Differential K) : Rule where
  relate := Jet D
  unique := Jet.unique
  zero := ⟨0,rfl,by simp⟩
  add := by
    rintro _ _ _ _ ⟨s,rfl,rfl⟩ ⟨t,rfl,rfl⟩
    exact ⟨s+t,rfl,by rw [map_add]; rfl⟩
  sub := Jet.sub
  mul := Jet.mul

theorem direction {ι κ : Type} [Fintype ι] [Finite κ] {x : ι → ℝ}
    (ind : AlgebraicIndependent ℚ x) (w : ι → ℝ) (z : κ → ℝ) :
    ∃ R : Rule, (∀ i, R.relate (x i) (w i)) ∧ ∀ j, ∃ d, R.relate (z j) d := by
  suffices h : ∀ S : Finset ι, ∃ R : Rule,
      (∀ i, R.relate (x i) (if i ∈ S then w i else 0)) ∧ ∀ j, ∃ d, R.relate (z j) d by
    simpa using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨nil,fun i => by simp [nil],fun j => ⟨0,rfl⟩⟩
  | @insert i S out ih =>
    obtain ⟨P,h,g⟩ := ih
    obtain ⟨K,D,a,b⟩ := extend_derivation ind (fun k => if k = i then 1 else 0) z
    refine ⟨combine (ofJet D) P (w i),fun k => ?_,fun j => ?_⟩
    · exact ⟨_,_,show Jet D (x k) _ from a k,h k,by
        by_cases e : k = i
        · subst k; simp [out]
        by_cases m : k ∈ S <;> simp [e,m]⟩
    obtain ⟨y,e⟩ := b j
    obtain ⟨d,f⟩ := g j
    exact ⟨_,_,_,show Jet D (z j) (D.deriv y).val from ⟨y,e,rfl⟩,f,rfl⟩

def vec (R : Rule) (x dx : Point 4) := ∀ i, R.relate (x i) (dx i)
def mat (R : Rule) (A dA : Mat4) := ∀ i, R.vec (A i) (dA i)

lemma dot {x dx y dy : Point 4} (h : R.vec x dx) (g : R.vec y dy) :
    R.relate (x ⬝ᵥ y) (x ⬝ᵥ dy + dx ⬝ᵥ y) := by
  unfold dotProduct
  rw [← sum_add_distrib]
  suffices aux : ∀ s : Finset (Fin 4), R.relate (∑ i ∈ s, x i * y i)
      (∑ i ∈ s, (x i * dy i + dx i * y i)) from aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using R.zero
  | insert i s out ih =>
    rw [sum_insert out,sum_insert out]
    exact R.add (R.mul (h i) (g i)) ih

lemma mv {A dA : Mat4} {x dx : Point 4} (h : R.mat A dA) (g : R.vec x dx) :
    R.vec (A *ᵥ x) (A *ᵥ dx + dA *ᵥ x) := fun i => dot (h i) g

lemma eqZero (h : R.relate a da) (z : a = 0) : da = 0 := R.unique (z ▸ h) R.zero

lemma vecEq {x dx y dy : Point 4} (h : R.vec x dx) (g : R.vec y dy) (e : x = y) :
    dx = dy := by
  subst y
  exact funext fun i => R.unique (h i) (g i)

end Rule
end Rigidity.E3.FiveProof
