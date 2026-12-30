import Rigidity.StarMinor
open Module Submodule Set
noncomputable section
namespace Rigidity.Star

abbrev Index := Fin 6 × Fin 3 × Fin 3
def retain (i : Index) : Prop := i.1 ≠ 0 ∨ i.2.2 ≤ i.2.1
instance (i : Index) : Decidable (retain i) := by unfold retain; infer_instance
abbrev Kept := {i : Index // retain i}
lemma kept_card : Fintype.card Kept = 51 := by decide +kernel

def left : Fin 6 → Fin 5 := ![1,1,1,2,2,3]
def right : Fin 6 → Fin 5 := ![2,3,4,3,4,4]

variable {R : Type} [Field R]
def vector (g : Direction R) (i : Index) :=
  minor g (left i.1) (right i.1) i.2.1 i.2.2

def space (R : Type) [Field R] := Submodule.span R (Set.range (vector (R := R)))

def skew (v : Index → R) (k l : Fin 3) :=
  ∑ i : Fin 6, (v (i,k,l) - v (i,l,k))

lemma relation {v : Index → R} (hv : v ∈ space R) (k l : Fin 3) : skew v k l = 0 := by
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g,rfl⟩ := h
    unfold skew
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    simpa only [add_assoc] using diagonal_relation g k l
  | zero => simp [skew]
  | add a b _ _ ha hb =>
    unfold skew at *
    simp only [Pi.add_apply,add_sub_add_comm,Finset.sum_add_distrib,ha,hb,add_zero]
  | smul a b _ hb =>
    unfold skew at *
    simp only [Pi.smul_apply,← smul_sub,← Finset.smul_sum,hb,smul_zero]

def compress (R : Type) [Field R] : space R →ₗ[R] (Kept → R) where
  toFun v i := v.val i.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem compress_injective : Function.Injective (compress R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hz
  have zero (i : Index) (h : retain i) : v.val i = 0 := congrFun hz ⟨i,h⟩
  apply Subtype.ext
  funext i
  rcases i with ⟨b,k,l⟩
  by_cases h : retain (b,k,l)
  · exact zero _ h
  simp only [retain,not_or,not_not,not_le] at h
  obtain ⟨rfl,lt⟩ := h
  have e := relation v.property k l
  unfold skew at e
  rw [Fin.sum_univ_succ,Finset.sum_eq_zero] at e
  · rw [zero (0,l,k) (.inr lt.le),sub_zero,add_zero] at e
    exact e
  · intro j _
    rw [zero (j.succ,k,l) (.inl (Fin.succ_ne_zero j)),
        zero (j.succ,l,k) (.inl (Fin.succ_ne_zero j)),sub_zero]

theorem upper_bound (R : Type) [Field R] : finrank R (space R) ≤ 51 := by
  have h := LinearMap.finrank_le_finrank_of_injective (compress_injective (R := R))
  rwa [finrank_pi,kept_card] at h
end Rigidity.Star
