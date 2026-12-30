import Rigidity.StarMixed
open Function Finset
noncomputable section
namespace Rigidity.Star

/-- Edge labels can repeat endpoint pairs. -/
structure Network (n : ℕ) (E : Type) where
  left : E → Fin n
  right : E → Fin n
  distinct : ∀ e, left e ≠ right e

namespace Network
variable {n : ℕ} {E : Type} (N : Network n E)

def equation (g : E → Point 3) : Config n 3 →ₗ[ℝ] (E → ℝ) where
  toFun u e := edgeRate (g e) (u (N.left e) - u (N.right e))
  map_add' := by
    intro u v
    funext e
    simp only [Pi.add_apply,add_sub_add_comm,edgeRate,Pi.sub_apply,add_mul,sum_add_distrib]
  map_smul' := by
    intro c u
    funext e
    simp [edgeRate,← smul_sub,Finset.mul_sum,mul_assoc,← mul_sub]

def incident (v : Fin n) (e : E) := N.left e = v ∨ N.right e = v
abbrev Fan (v : Fin n) := {e // N.incident v e}
abbrev Rest (v : Fin n) := {e // ¬ N.incident v e}

def other (v : Fin n) (j : N.Fan v) :=
  if N.left j.val = v then N.right j.val else N.left j.val

lemma other_ne (v : Fin n) (j : N.Fan v) : N.other v j ≠ v := by
  unfold other
  split
  · rename_i h
    exact fun he => N.distinct _ (h.trans he.symm)
  · assumption

def erase (v : Fin n) : Network n (N.Rest v) :=
  ⟨fun e => N.left e.val,fun e => N.right e.val,fun e => N.distinct e.val⟩

def spoke (v : Fin n) : Config n 3 →ₗ[ℝ] (N.Fan v → Point 3) where
  toFun u j := u v - u (N.other v j)
  map_add' := by intro u w; funext j; simp [add_sub_add_comm]
  map_smul' := by intro c u; funext j; simp [smul_sub]

def orient (v : Fin n) (j : N.Fan v) (r : ℝ) := if N.left j.val = v then r else -r

lemma twice (v : Fin n) (j : N.Fan v) (r : ℝ) :
    N.orient v j (N.orient v j r) = r := by unfold orient; split <;> simp

lemma spoke_rate (v : Fin n) (g : E → Point 3) (u : Config n 3) (j : N.Fan v) :
    edgeRate (g j.val) (N.spoke v u j) = N.orient v j (N.equation g u j.val) := by
  change edgeRate _ (u v - u (N.other v j)) =
    N.orient v j (edgeRate _ (u (N.left j.val) - u (N.right j.val)))
  by_cases h : N.left j.val = v
  · simp [other,orient,h]
  · have hr := Or.resolve_left j.property h
    simp only [other,orient,if_neg h,hr,edgeRate,Pi.sub_apply,← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    ring

lemma split_iff (v : Fin n) (g : E → Point 3) :
    Surjective (N.equation g) ↔ Joint ((N.erase v).equation (fun e => g e.val))
      (N.spoke v) (fun e => g e.val) := by
  classical
  constructor
  · intro h w r
    let t := fun e => if he : N.incident v e then N.orient v ⟨e,he⟩ (r ⟨e,he⟩) else w ⟨e,he⟩
    obtain ⟨u,hu⟩ := h t
    refine ⟨u,?_,?_⟩
    · funext e
      change N.equation g u e.val = _
      rw [hu]
      simp [t,e.property]
    · intro j
      rw [spoke_rate,hu]
      simp [t,j.property,twice]
  · intro h r
    obtain ⟨u,hu,he⟩ := h (fun e => r e.val) (fun j => N.orient v j (r j.val))
    refine ⟨u,?_⟩
    funext e
    by_cases hj : N.incident v e
    · let j : N.Fan v := ⟨e,hj⟩
      have eq := he j
      rw [spoke_rate] at eq
      simpa only [twice] using congrArg (N.orient v j) eq
    · exact congrFun hu ⟨e,hj⟩

lemma center_free (v : Fin n) (g : N.Rest v → Point 3) (w : Point 3) :
    ∃ u, (N.erase v).equation g u = 0 ∧ ∀ j, N.spoke v u j = w := by
  let u : Config n 3 := Pi.single v w
  refine ⟨u,?_,?_⟩
  · funext e
    have ne := not_or.mp e.property
    change edgeRate _ (u (N.left e.val) - u (N.right e.val)) = 0
    simp [u,Pi.single_apply,ne.1,ne.2,edgeRate]
  · intro j
    change u v - u (N.other v j) = _
    simp [u,Pi.single_apply,other_ne]

theorem local_replace {m : ℕ} (hn : 5 ≤ n) (lo : 2 ≤ m) (hi : m ≤ 15)
    (v : Fin n) [Fintype (N.Fan v)] (hj : Fintype.card (N.Fan v) ≤ 5)
    (ordinary : E → Prop) (hb : Set.InjOn (N.other v) {j | ordinary j.val})
    {g : E → Point 3} (h : Surjective (N.equation g))
    {x : Config n 3} (hx : AlgebraicGeneric x) :
    Dense {y : Point 3 | ∀ s : E → Fin 3 → Bool, ∃ q : E → Point 3,
      Surjective (N.equation q) ∧ (∀ e, ¬ N.incident v e → q e = g e) ∧
      ∀ j : N.Fan v, ordinary j.val → ∀ k,
        q j.val k = (if s j.val k then (-1:ℝ) else 1) * (y k - x (N.other v j) k)^m} := by
  classical
  have t := mixed_joint hn lo hi hj (fun j : N.Fan v => ordinary j.val)
    (N.other v) hb (N.center_free v _) ((N.split_iff v g).mp h) hx
  refine Dense.mono ?_ t
  intro y hy s
  obtain ⟨a,ha,ea⟩ := hy (fun j => s j.val)
  let q := fun e => if he : N.incident v e then a ⟨e,he⟩ else g e
  have rest : (fun e : N.Rest v => q e.val) = fun e => g e.val := by
    funext e; simp [q,e.property]
  have fan : (fun j : N.Fan v => q j.val) = a := by
    funext j; simp [q,j.property]
  refine ⟨q,?_,fun e he => by simp [q,he],?_⟩
  · rw [N.split_iff v,rest,fan]
    exact ha
  · intro j hj k
    exact (congrFun (congrFun fan j) k).trans (ea j hj k)
end Network
end Rigidity.Star
