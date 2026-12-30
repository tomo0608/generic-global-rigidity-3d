import Rigidity.StarContract
open Function Finset Matrix
open scoped Classical
noncomputable section
namespace Rigidity.Star.Network
variable {n : ℕ} {E : Type} {N : Network n E} {v : Fin n} {c : E → Fin 3}

lemma rate_sub (g a b : Point 3) : edgeRate g (a - b) = edgeRate g a - edgeRate g b := by
  simp [edgeRate,sub_mul,sum_sub_distrib]

lemma factor {I : Type} (f : I → Fin 3) (a : I → ℝ)
    (h : ∀ i j, f i = f j → a i = a j) :
    ∃ r : Point 3, ∀ i, r (f i) = a i := by
  refine ⟨fun k => if hk : ∃ i, f i = k then a hk.choose else 0,?_⟩
  intro i
  have hi : ∃ j, f j = f i := ⟨i,rfl⟩
  simp only [dif_pos hi]
  exact h _ _ hi.choose_spec

lemma expand_joint (hc : N.Colors c) (bal : N.Balanced v c)
    (a : N.Rest v → Point 3) (w : Fin 3 → Point 3)
    (hw : (Matrix.of w).det ≠ 0)
    (hs : Surjective ((contract hc v).equation (Sum.elim a (fun k => w k.val)))) :
    Joint ((N.erase v).equation a) (N.spoke v) (fun j => w (c j.val)) := by
  intro r t
  let goals := Sum.elim r (fun k : Double N v c => t (pair k).b - t (pair k).a)
  obtain ⟨u,hu⟩ := hs goals
  let target := fun j : N.Fan v => t j + edgeRate (w (c j.val)) (u (N.other v j))
  have eq (k : Double N v c) : target (pair k).a = target (pair k).b := by
    have h := congrFun hu (.inr k)
    change edgeRate (w k.val) (u (N.other v (pair k).a) - u (N.other v (pair k).b)) =
      t (pair k).b - t (pair k).a at h
    rw [rate_sub] at h
    unfold target
    rw [(pair k).ca,(pair k).cb]
    linarith
  have consistent (i j : N.Fan v) (e : c i.val = c j.val) : target i = target j := by
    by_cases same : i = j
    · rw [same]
    let k : Double N v c := ⟨c j.val,⟨⟨i,j,same,e,rfl⟩⟩⟩
    have aux (l : N.Fan v) (hl : c l.val = k.val) : target l = target (pair k).b := by
      rcases bal k l hl with h|h
      · rw [h,eq]
      · rw [h]
    exact (aux i e).trans (aux j rfl).symm
  obtain ⟨b,hb⟩ := factor (fun i : N.Fan v => c i.val) target consistent
  obtain ⟨p,hp⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.of w).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hw)) b
  have ep (k) : edgeRate (w k) p = b k := by
    simpa [edgeRate,Matrix.mulVec,dotProduct,mul_comm] using congrFun hp k
  refine ⟨update u v p,?_,?_⟩
  · funext e
    have ne := not_or.mp e.property
    change edgeRate (a e) (update u v p (N.left e.val) - update u v p (N.right e.val)) = _
    rw [update_of_ne ne.1,update_of_ne ne.2]
    exact congrFun hu (.inl e)
  · intro j
    change edgeRate _ (update u v p v - update u v p (N.other v j)) = _
    rw [update_self,update_of_ne (N.other_ne v j),rate_sub,ep,hb]
    exact add_sub_cancel_right _ _

theorem expand (hc : N.Colors c) (bal : N.Balanced v c)
    (a : N.Rest v → Point 3) (w : Fin 3 → Point 3)
    (hw : (Matrix.of w).det ≠ 0)
    (hs : Surjective ((contract hc v).equation (Sum.elim a (fun k => w k.val)))) :
    ∃ g, Surjective (N.equation g) ∧ ∀ e : N.Rest v, g e.val = a e := by
  let g := fun e => if h : N.incident v e then w (c e) else a ⟨e,h⟩
  have rest : (fun e : N.Rest v => g e.val) = a := by funext e; simp [g,e.property]
  have fan : (fun j : N.Fan v => g j.val) = fun j => w (c j.val) := by
    funext j; simp [g,j.property]
  refine ⟨g,?_,fun e => congrFun rest e⟩
  rw [N.split_iff v,rest,fan]
  exact expand_joint hc bal a w hw hs
end Rigidity.Star.Network
