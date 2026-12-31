module

public import Rigidity.Euclidean3.Stress.StressImage

@[expose] public section

/-! Remove translations and inactive coordinates in the stress kernel. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n}

def pinnedSpace (M : StressMatrix n) (V : Finset (Fin n)) (o : Fin n) :
    Submodule ℝ (Config n 3) where
  carrier := {u | u ∈ kernelSpace M ∧ u o = 0 ∧ ∀ i ∉ V, u i = 0}
  zero_mem' := ⟨Submodule.zero_mem _,rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨a,b,c⟩ ⟨d,e,f⟩
    exact ⟨Submodule.add_mem _ a d,by simp [b,e],fun i h => by simp [c i h,f i h]⟩
  smul_mem' := by
    rintro t x ⟨a,b,c⟩
    exact ⟨Submodule.smul_mem _ t a,by simp [b],fun i h => by simp [c i h]⟩

def pinAt (V : Finset (Fin n)) (o : Fin n) (p : Config n 3) : Config n 3 :=
  fun i => if i ∈ V then p i - p o else 0

lemma pin_mem (s : Stress G V p M) (o : Fin n) (h : q ∈ kernelSpace M) :
    pinAt V o q ∈ pinnedSpace M V o := by
  refine ⟨?_,by simp [pinAt],fun i hi => by simp [pinAt,hi]⟩
  intro k
  funext i
  have c : ∑ j, M i j = 0 := by simpa [mulVec,dotProduct] using congrFun s.constant i
  have z : ∑ j, M i j * q j k = 0 := congrFun (h k) i
  change (∑ j, M i j * pinAt V o q j k) = 0
  have e (j) : M i j * pinAt V o q j k = M i j * q j k - M i j * q o k := by
    by_cases m : j ∈ V
    · simp [pinAt,m,mul_sub]
    have a : M i j = 0 := by_contra fun nz => m (s.support _ _ nz).2.1
    simp [a]
  simp_rw [e,sum_sub_distrib,← sum_mul,z,c,zero_mul,sub_zero]

lemma pin_diff (o : Fin n) {i j} (hi : i ∈ V) (hj : j ∈ V) :
    pinAt V o p i - pinAt V o p j = p i - p j := by
  simp [pinAt,hi,hj]

lemma pin_rates (p u : Config n 3) (G : Graph n) (V : Finset (Fin n)) (o : Fin n) :
    rowMap (restrict G V) 2 (pinAt V o p) (pinAt V o u) = rowMap (restrict G V) 2 p u := by
  funext e
  rw [eval_row,eval_row,vel,vel,pin_diff o e.property.2.1 e.property.2.2.1,
    pin_diff o e.property.2.1 e.property.2.2.1]

def derivative (G : Graph n) (V : Finset (Fin n)) (M : StressMatrix n) (o : Fin n)
    (x : Config n 3) := (rowMap (restrict G V) 2 x).comp (pinnedSpace M V o).subtype

end Rigidity.E3.GHT
