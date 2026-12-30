import Rigidity.StarBalance
open Function Finset
open scoped Classical
noncomputable section
namespace Rigidity.Star.Network
variable {n : ℕ} {E : Type} {N : Network n E} {v : Fin n} {c : E → Fin 3}

structure Pairing (N : Network n E) (v : Fin n) (c : E → Fin 3) (k : Fin 3) where
  a : N.Fan v
  b : N.Fan v
  ne : a ≠ b
  ca : c a.val = k
  cb : c b.val = k

abbrev Double (N : Network n E) (v : Fin n) (c : E → Fin 3) :=
  {k : Fin 3 // Nonempty (Pairing N v c k)}

def pair (k : Double N v c) : Pairing N v c k.val := Classical.choice k.property

lemma spoke_jump (j : N.Fan v) (u : Fin n → ℝ) :
    u v - u (N.other v j) = N.orient v j (N.jump j.val u) := by
  change _ = N.orient v j (u (N.left j.val) - u (N.right j.val))
  by_cases h : N.left j.val = v
  · simp [orient,other,h]
  · have r := Or.resolve_left j.property h
    simp [orient,other,h,r]

lemma pair_ne (hc : N.Colors c) (k : Double N v c) :
    N.other v (pair k).a ≠ N.other v (pair k).b := by
  obtain ⟨u,ne,off⟩ := (hc k.val).cut (pair k).ca
  have zero := off (pair k).b.val ⟨(pair k).cb,
    fun h => (pair k).ne (Subtype.ext h.symm)⟩
  intro eq
  have h := spoke_jump (pair k).a u
  rw [eq,spoke_jump,zero] at h
  unfold orient at h
  split_ifs at h <;> simp_all

def contract (hc : N.Colors c) (v : Fin n) :
    Network n (N.Rest v ⊕ Double N v c) where
  left := Sum.elim (fun e => N.left e.val) (fun k => N.other v (pair k).a)
  right := Sum.elim (fun e => N.right e.val) (fun k => N.other v (pair k).b)
  distinct := by
    rintro (e|k)
    · exact N.distinct _
    · exact pair_ne hc k

def reduced (N : Network n E) (v : Fin n) (c : E → Fin 3) :
    N.Rest v ⊕ Double N v c → Fin 3 := Sum.elim (fun e => c e.val) Subtype.val

lemma contract_supported (hc : N.Colors c) {S : Finset (Fin n)} (hs : N.Supported S)
    (v : Fin n) : (contract hc v).Supported (S.erase v) := by
  have other (j : N.Fan v) : N.other v j ∈ S.erase v := by
    refine mem_erase.mpr ⟨N.other_ne v j,?_⟩
    unfold Network.other
    split
    · exact (hs _).2
    · exact (hs _).1
  rintro (e|k)
  · have h := not_or.mp e.property
    exact ⟨mem_erase.mpr ⟨h.1,(hs _).1⟩,mem_erase.mpr ⟨h.2,(hs _).2⟩⟩
  · exact ⟨other _,other _⟩

lemma contract_colors (hc : N.Colors c) (v : Fin n) :
    (contract hc v).Colors (reduced N v c) := by
  intro k r
  let t (i : E) := if h : N.incident v i then
      if d : Nonempty (Pairing N v c k) then
        let l : Double N v c := ⟨k,d⟩
        if i = (pair l).b.val then N.orient v (pair l).b (r (.inr l)) else 0
      else 0
    else r (.inl ⟨i,h⟩)
  obtain ⟨u,hu⟩ := hc k t
  refine ⟨u,?_⟩
  rintro (e|l) he
  · change N.jump e.val u = _
    rw [hu e.val he]
    simp [t,e.property]
  · change l.val = k at he
    subst k
    change u (N.other v (pair l).a) - u (N.other v (pair l).b) = _
    have ab : (pair l).a.val ≠ (pair l).b.val := fun h => (pair l).ne (Subtype.ext h)
    have ha := spoke_jump (pair l).a u
    have hb := spoke_jump (pair l).b u
    rw [hu _ (pair l).ca] at ha
    rw [hu _ (pair l).cb] at hb
    simp only [t,dif_pos (pair l).a.property,dif_pos (pair l).b.property,
      dif_pos l.property,if_neg ab,if_pos rfl,twice] at ha hb
    have zero : N.orient v (pair l).a 0 = 0 := by simp [orient]
    rw [zero] at ha
    rw [if_pos trivial] at hb
    change u v - u (N.other v (pair l).b) = N.orient v (pair l).b (N.orient v (pair l).b (r (.inr l))) at hb
    rw [twice] at hb
    linarith

theorem Colors.surj (hc : N.Colors c) :
    Surjective (N.equation (fun e => Pi.single (c e) 1)) := by
  intro r
  choose u hu using fun k => hc k r
  refine ⟨fun i k => u k i,?_⟩
  funext e
  have eq := hu (c e) e rfl
  simpa [equation,edgeRate,Pi.single_apply,jump] using eq

def Balanced (N : Network n E) (v : Fin n) (c : E → Fin 3) :=
  ∀ (l : Double N v c) (j : N.Fan v), c j.val = l.val → j = (pair l).a ∨ j = (pair l).b

theorem balanced_exists [Fintype E] [Fintype (N.Fan v)] (hc : N.Colors c)
    (hd : Fintype.card (N.Fan v) ≤ 5) :
    ∃ d, N.Colors d ∧ N.Balanced v d := by
  let T := univ.filter (N.incident v)
  have ht : T.card ≤ 5 := by rwa [show T.card = Fintype.card (N.Fan v) from
    (Fintype.card_subtype _).symm]
  obtain ⟨d,hd',h⟩ := hc.balance (T := T) (v := v) (fun _ he => (mem_filter.mp he).2) ht
  refine ⟨d,hd',?_⟩
  intro l j hj
  let A := bucket T d l.val
  have mem (i : N.Fan v) (hi : d i.val = l.val) : i.val ∈ A :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i.property⟩,hi⟩
  by_cases e : j = (pair l).a
  · exact .inl e
  right
  have ca : (A.erase (pair l).a.val).card ≤ 1 := by
    rw [card_erase_of_mem (mem _ (pair l).ca)]
    have : A.card ≤ 2 := h _
    omega
  exact Subtype.ext (card_le_one.mp ca j.val
    (mem_erase.mpr ⟨fun he => e (Subtype.ext he),mem j hj⟩) (pair l).b.val
    (mem_erase.mpr ⟨fun he => (pair l).ne (Subtype.ext he.symm),mem _ (pair l).cb⟩))
end Rigidity.Star.Network
