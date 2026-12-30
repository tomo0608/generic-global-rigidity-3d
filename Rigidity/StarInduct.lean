import Rigidity.StarRestore
open Function Finset
open scoped Classical
noncomputable section
namespace Rigidity.Star.Network
variable {n m : ℕ} {E : Type} {N : Network n E} {v : Fin n} {c : E → Fin 3}

def SimpleOn (N : Network n E) (P : E → Prop) :=
  ∀ e f, P e → P f → s(N.left e,N.right e) = s(N.left f,N.right f) → e = f

def prescribed (N : Network n E) (m : ℕ) (s : E → Fin 3 → Bool) (x : Config n 3)
    (e : E) (k : Fin 3) :=
  (if s e k then (-1:ℝ) else 1) * (x (N.left e) k - x (N.right e) k)^m

def Realized (N : Network n E) (P : E → Prop) (m : ℕ) (s : E → Fin 3 → Bool) :=
  ∃ (x : Config n 3) (g : E → Point 3), AlgebraicGeneric x ∧ Surjective (N.equation g) ∧
    ∀ e, P e → g e = N.prescribed m s x e

lemma realize [Fintype E] {P : E → Prop} {s : E → Fin 3 → Bool}
    {x : Config n 3} {g : E → Point 3} (h : Surjective (N.equation g))
    (e : ∀ i, P i → g i = N.prescribed m s x i) : N.Realized P m s := by
  let F := fun (y : Config n 3) i => if P i then N.prescribed m s y i else g i
  have ct : Continuous F := by
    apply continuous_pi
    intro i
    unfold F
    split
    · unfold prescribed
      fun_prop
    · exact continuous_const
  have eq : F x = g := by
    funext i
    by_cases hi : P i <;> simp [F,hi,e i]
  have op := (open_surj N).preimage ct
  obtain ⟨y,hy,gen⟩ := (dense_iff_inter_open.mp (Four.dense_algebraic n 3)) _ op
    ⟨x,by rw [Set.mem_preimage,eq]; exact h⟩
  exact ⟨y,F y,gen,hy,fun i hi => if_pos hi⟩

lemma SimpleOn.inj {P : E → Prop} (hp : N.SimpleOn P) (v : Fin n) :
    Set.InjOn (N.other v) {j | P j.val} := by
  have sym (j : N.Fan v) : s(N.left j.val,N.right j.val) = s(v,N.other v j) := by
    by_cases h : N.left j.val = v
    · simp [other,h]
    · have hr := Or.resolve_left j.property h
      simp only [other,if_neg h,hr]
      exact Sym2.eq_swap
  intro i hi j hj he
  exact Subtype.ext (hp _ _ hi hj (by rw [sym i,sym j,he]))

def turn (N : Network n E) (m : ℕ) (s : E → Fin 3 → Bool) (v : Fin n) (e : E) (k : Fin 3) :=
  if N.left e = v ∨ Even m then s e k else !(s e k)

lemma prescribed_update (s : E → Fin 3 → Bool) (x : Config n 3) (y : Point 3)
    (j : N.Fan v) (k : Fin 3) :
    N.prescribed m s (update x v y) j.val k =
    (if N.turn m s v j.val k then (-1:ℝ) else 1) * (y k - x (N.other v j) k)^m := by
  by_cases h : N.left j.val = v
  · have ne : N.right j.val ≠ v := fun e => N.distinct _ (h.trans e.symm)
    simp [prescribed,turn,other,h,ne]
  · have hr := Or.resolve_left j.property h
    simp only [prescribed,turn,other,if_neg h,hr,update_self,update_of_ne h,
      show x (N.left j.val) k - y k = -(y k - x (N.left j.val) k) by ring]
    rcases Nat.even_or_odd m with hm|hm
    · rw [hm.neg_pow]
      simp only [if_pos (Or.inr hm : N.left j.val = v ∨ Even m)]
    · rw [hm.neg_pow]
      simp only [if_neg (not_or.mpr ⟨h,Nat.not_even_iff_odd.mpr hm⟩)]
      by_cases hs : s j.val k = true <;> simp [hs]

theorem step [Fintype E] (hn : 5 ≤ n) (lo : 2 ≤ m) (hi : m ≤ 15)
    {P : E → Prop} (hp : N.SimpleOn P) (s : E → Fin 3 → Bool)
    (hc : N.Colors c) (bal : N.Balanced v c) (hd : Fintype.card (N.Fan v) ≤ 5)
    (ih : (contract hc v).Realized (Sum.elim (fun i => P i.val) (fun _ => False)) m
      (Sum.elim (fun i => s i.val) (fun _ _ => false))) : N.Realized P m s := by
  obtain ⟨x,g,hx,hg,eg⟩ := ih
  obtain ⟨w,hw,ew⟩ := restore hc bal hg
  obtain ⟨y,hy⟩ := (N.local_replace hn lo hi v hd P (hp.inj v) hw hx).nonempty
  obtain ⟨q,hq,off,on'⟩ := hy (N.turn m s v)
  apply realize (x := update x v y) hq
  intro i pi
  by_cases ii : N.incident v i
  · funext k
    exact (on' ⟨i,ii⟩ pi k).trans (prescribed_update (m := m) s x y ⟨i,ii⟩ k).symm
  · let e : N.Rest v := ⟨i,ii⟩
    have he : w i = N.prescribed m s x i := (ew e).trans (eg (.inl e) pi)
    rw [off i ii,he]
    have ne := not_or.mp ii
    funext k
    simp [prescribed,ne.1,ne.2]

lemma contract_simple {P : E → Prop} (hp : N.SimpleOn P) (hc : N.Colors c) (v : Fin n) :
    (contract hc v).SimpleOn (Sum.elim (fun i => P i.val) (fun _ => False)) := by
  rintro (i|i) (j|j) hi hj eq
  · exact congrArg Sum.inl (Subtype.ext (hp i.val j.val hi hj eq))
  · exact False.elim hj
  · exact False.elim hi
  · exact False.elim hi

theorem mixed_induction (hn : 5 ≤ n) (lo : 2 ≤ m) (hi : m ≤ 15) (S : Finset (Fin n)) :
    ∀ {I : Type} [Fintype I] (M : Network n I) (P : I → Prop) (d : I → Fin 3),
      M.Supported S → M.SimpleOn P → M.Colors d →
        ∀ s, M.Realized P m s := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro I inst M P d hs hp hd s
    by_cases h : S.Nonempty
    · obtain ⟨v,hv,low⟩ := M.low hs h hd.surj
      obtain ⟨c,hc,bal⟩ := balanced_exists hd low
      apply step hn lo hi hp s hc bal low
      exact ih (S.erase v) (erase_ssubset hv) (contract hc v) _ (M.reduced v c)
        (contract_supported hc hs v) (contract_simple hp hc v) (contract_colors hc v) _
    · apply realize (x := 0) hd.surj
      intro i _
      exact (h ⟨_,(hs i).1⟩).elim
end Rigidity.Star.Network
