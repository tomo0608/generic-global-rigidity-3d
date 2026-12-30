import Rigidity.StarExchange
open Function Finset
open scoped Classical
noncomputable section
namespace Rigidity.Star.Network
variable {n : ℕ} {E : Type} {N : Network n E} {v : Fin n}

def Colors (N : Network n E) (c : E → Fin 3) :=
  ∀ k, N.Fits (fun i => c i = k)

def bucket (T : Finset E) (c : E → Fin 3) (k : Fin 3) := T.filter fun i => c i = k

variable {T : Finset E} {c : E → Fin 3} {k l : Fin 3}

lemma bucket_sum (T : Finset E) (c : E → Fin 3) :
    ∑ k, (bucket T c k).card = T.card := by
  simp only [bucket,card_filter]
  rw [sum_comm]
  simp

lemma Colors.move [Fintype E] (hc : N.Colors c) (ht : ∀ i ∈ T, N.incident v i)
    (hk : 2 < (bucket T c k).card) (hl : (bucket T c l).card ≤ 1) :
    ∃ d, N.Colors d ∧ (bucket T d k).card < (bucket T c k).card ∧
      (bucket T d l).card ≤ 2 ∧
      ∀ j, j ≠ k → j ≠ l → bucket T d j = bucket T c j := by
  have kl : k ≠ l := by rintro rfl; omega
  have small : ∃ b, ∀ u : Fin n → ℝ, u b = u v →
      ∀ j ∈ bucket T c l, N.jump j u = 0 := by
    by_cases empty : (bucket T c l).Nonempty
    · obtain ⟨j,hj⟩ := empty
      refine ⟨N.other v ⟨j,ht j (mem_filter.mp hj).1⟩,?_⟩
      intro u hu i hi'
      have eq := card_le_one.mp hl i hi' j hj
      subst i
      change u (N.left j) - u (N.right j) = 0
      have hjv := ht j (mem_filter.mp hj).1
      by_cases a : N.left j = v
      · simp [other,a] at hu
        rw [a,hu,sub_self]
      · have b := Or.resolve_left hjv a
        simp [other,a] at hu
        rw [b,hu,sub_self]
    · exact ⟨v,fun _ _ j hj => (empty ⟨j,hj⟩).elim⟩
  obtain ⟨b,hb⟩ := small
  obtain ⟨i,j,hi,hj,ne⟩ := one_lt_card_iff.mp (show 1 < (bucket T c k).card by omega)
  obtain ⟨ti,ci⟩ := mem_filter.mp hi
  obtain ⟨tj,cj⟩ := mem_filter.mp hj
  obtain ⟨e,he,u,hu,ub,off⟩ := two_cuts (ht i ti) (ht j tj) ne ci cj (hc k) b
  have mem : e ∈ bucket T c k := by rcases he with rfl|rfl <;> assumption
  obtain ⟨te,ce⟩ := mem_filter.mp mem
  have step : ∃ R : E → Prop, (∀ f, R f → c f = l ∧ f ∉ T) ∧
      N.Fits (fun f => (c f = k ∧ f ≠ e) ∨ R f) ∧
      N.Fits (fun f => (c f = l ∧ ¬ R f) ∨ f = e) := by
    rcases (hc l).exchange hu with direct|⟨f,cf,nf,cross⟩
    · refine ⟨fun _ => False,fun _ h => h.elim,(hc k).mono ?_,((hc l).insert direct).mono ?_⟩
      · exact fun _ h => h.elim And.left False.elim
      · exact fun _ h => h.imp And.left id
    · have outside : f ∉ T := fun tf => nf (hb u ub f (mem_filter.mpr ⟨tf,cf⟩))
      refine ⟨fun a => a = f,by rintro _ rfl; exact ⟨cf,outside⟩,?_,?_⟩
      · exact ((hc k).mono (B := fun i => c i = k ∧ i ≠ e) (fun _ h => h.1)).insert
          ⟨u,nf,fun a h => off a h.1 h.2⟩
      · exact ((hc l).mono (B := fun i => c i = l ∧ i ≠ f) (fun _ h => h.1)).insert cross
  obtain ⟨R,hR,fk,fl⟩ := step
  let d := fun i => if i = e then l else if R i then k else c i
  have fd : N.Colors d := by
    intro a
    by_cases ak : a = k
    · subst a
      apply fk.mono
      intro i hd
      unfold d at hd
      split_ifs at hd <;> tauto
    by_cases al : a = l
    · subst a
      apply fl.mono
      intro i hd
      unfold d at hd
      split_ifs at hd <;> tauto
    apply (hc a).mono
    intro i hd
    unfold d at hd
    split_ifs at hd <;> tauto
  have val (i) (hi : i ∈ T) : d i = if i = e then l else c i := by
    simp [d,show ¬ R i from fun h => (hR i h).2 hi]
  have ek : bucket T d k = (bucket T c k).erase e := by
    ext i
    by_cases t : i ∈ T
    · by_cases a : i = e <;> simp [bucket,t,val i t,a,Ne.symm kl,val e te]
    · simp [bucket,t]
  have sub : bucket T d l ⊆ insert e (bucket T c l) := by
    intro i h
    obtain ⟨t,r⟩ := mem_filter.mp h
    by_cases a : i = e
    · exact mem_insert.mpr (.inl a)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨t,by simpa [val i t,a] using r⟩))
  refine ⟨d,fd,by rw [ek,card_erase_of_mem mem]; omega,
    (card_le_card sub).trans ((card_insert_le _ _).trans (by omega)),?_⟩
  intro a ak al
  ext i
  by_cases t : i ∈ T
  · by_cases ie : i = e
    · subst i
      simp [bucket,te,val e te,ce,Ne.symm ak,Ne.symm al]
    simp [bucket,t,val i t,ie]
  simp [bucket,t]

lemma Colors.balance [Fintype E] (hc : N.Colors c) (ht : ∀ i ∈ T, N.incident v i)
    (hs : T.card ≤ 5) : ∃ d, N.Colors d ∧ ∀ k, (bucket T d k).card ≤ 2 := by
  have bound (b : ℕ) (a : E → Fin 3) (ha : N.Colors a)
      (hb : ∀ i, (bucket T a i).card ≤ b+2) :
      ∃ d, N.Colors d ∧ ∀ k, (bucket T d k).card ≤ 2 := by
    induction b generalizing a with
    | zero => exact ⟨a,ha,hb⟩
    | succ b ih =>
      by_cases ok : ∀ i, (bucket T a i).card ≤ 2
      · exact ⟨a,ha,ok⟩
      push_neg at ok
      obtain ⟨k,hk⟩ := ok
      have sum := bucket_sum T a
      have light : ∃ l, (bucket T a l).card ≤ 1 := by
        by_contra! no
        have bad : ∑ _ : Fin 3, (2 : ℕ) ≤ T.card :=
          sum ▸ sum_le_sum (s := univ) (f := fun _ => 2)
            (g := fun i => (bucket T a i).card) (fun i _ => no i)
        simp at bad
        omega
      obtain ⟨l,hl⟩ := light
      obtain ⟨d,hd,dk,dl,rest⟩ := ha.move ht hk hl
      apply ih d hd
      intro j
      by_cases jk : j = k
      · subst j; specialize hb k; omega
      by_cases jl : j = l
      · subst j; omega
      rw [rest j jk jl]
      have le : (bucket T a j).card + (bucket T a k).card ≤ T.card := by
        rw [← sum]
        have sub : ({j,k} : Finset (Fin 3)) ⊆ univ := subset_univ _
        have := sum_le_sum_of_subset sub (f := fun i => (bucket T a i).card)
        simpa [jk] using this
      omega
  apply bound 3 c hc
  exact fun i => (card_filter_le _ _).trans hs
end Rigidity.Star.Network
