module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorMatroid

@[expose] public section

/-! The pattern on five marked vertices. A vertex with two independent
incident functionals sees both ends of any active edge opposite to it.
This propagates independence to every active vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {Z : Type} {S : Finset (Fin n)}
  {h : Fin n → Fin n → Z → ℝ} {i j k a b c : Fin n}

def Apart (h : Fin n → Fin n → Z → ℝ) (a b c d : Fin n) :=
  (∃ z, h a b z = 0 ∧ h c d z ≠ 0) ∧ ∃ z, h a b z ≠ 0 ∧ h c d z = 0

namespace Pattern

def Live (h : Fin n → Fin n → Z → ℝ) (i j : Fin n) := ∃ z, h i j z ≠ 0
def Active (S : Finset (Fin n)) (h : Fin n → Fin n → Z → ℝ) (i : Fin n) :=
  ∃ j ∈ S, Live h i j
def Hub (S : Finset (Fin n)) (h : Fin n → Fin n → Z → ℝ) (i : Fin n) :=
  ∃ j ∈ S, ∃ k ∈ S, Apart h i j i k

structure Rules (S : Finset (Fin n)) (h : Fin n → Fin n → Z → ℝ) : Prop where
  sym : ∀ i j z, h i j z = 0 ↔ h j i z = 0
  diag : ∀ i z, h i i z = 0
  mon : ∀ i j a b, Live h i j → Live h a b → ¬ Apart h i j a b →
    ∀ z, h i j z = 0 ↔ h a b z = 0
  dis : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
    Disjoint ({i,j} : Finset (Fin n)) {k,l} → ¬ Apart h i j k l
  act : ∀ i ∈ S, ∃ j ∈ S.erase i, ∃ k ∈ S.erase i, Live h j k
  corr : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, Apart h i j i k →
    ∀ a ∈ S, ∀ z, (∀ b ∈ S.erase a, h i b z = 0) → h i a z = 0

namespace Rules
variable (r : Rules S h)
include r

lemma flip (m : Live h i j) : Live h j i := by
  obtain ⟨z,nz⟩ := m
  exact ⟨z,mt (r.sym i j z).mpr nz⟩

lemma distinct (m : Live h i j) : i ≠ j := by
  rintro rfl
  obtain ⟨z,nz⟩ := m
  exact nz (r.diag _ z)

lemma witness (v : Hub S h i) (m : Live h a b) :
    ∃ z, h a b z = 0 ∧ ∃ j ∈ S, h i j z ≠ 0 := by
  obtain ⟨j,hj,k,hk,d⟩ := v
  by_contra! bad
  have same (l) (hl : l ∈ S) (u : Live h i l) :=
    r.mon i l a b u m (by
      rintro ⟨_,z,nz,e⟩
      exact nz (bad z e l hl))
  obtain ⟨x,u,w⟩ := d.1
  obtain ⟨y,q,_⟩ := d.2
  exact w (bad x ((same j hj ⟨y,q⟩ x).mp u) k hk)

lemma link (hi : i ∈ S) (v : Hub S h i) (ha : a ∈ S) (hb : b ∈ S)
    (ia : i ≠ a) (ib : i ≠ b) (m : Live h a b) : Apart h a i a b := by
  obtain ⟨z,ab,j,hj,nz⟩ := r.witness v m
  have rest (l) (hl : l ∈ S) (na : l ≠ a) (nb : l ≠ b) : h i l z = 0 := by
    apply by_contra
    intro e
    have no := r.dis i hi l hl a ha b hb (by simp [disjoint_left,ia,ib,na,nb])
    exact e ((r.mon _ _ _ _ ⟨z,e⟩ m no z).mpr ab)
  have atA : h a i z ≠ 0 := by
    intro h0
    have all (l) (hl : l ∈ S.erase b) : h i l z = 0 := by
      by_cases eq : l = a
      · subst l; exact (r.sym _ _ _).mpr h0
      exact rest _ (mem_erase.mp hl).2 eq (mem_erase.mp hl).1
    by_cases eq : j = b
    · subst j
      obtain ⟨u,hu,w,hw,d⟩ := v
      exact nz (r.corr i hi u hu w hw d b hb z all)
    exact nz (all _ (mem_erase.mpr ⟨eq,hj⟩))
  exact by_contra fun no => atA ((r.mon _ _ _ _ ⟨z,atA⟩ m no z).mpr ab)


lemma spread (hi : i ∈ S) (v : Hub S h i) (ha : a ∈ S) (m : Active S h a) :
    Hub S h a := by
  by_cases ia : i = a
  · exact ia ▸ v
  obtain ⟨b,hb,e⟩ := m
  by_cases ib : i = b
  · subst b
    obtain ⟨j,hj,k,hk,f⟩ := r.act i hi
    obtain ⟨ji,js⟩ := mem_erase.mp hj
    obtain ⟨ki,ks⟩ := mem_erase.mp hk
    have u : Hub S h j := ⟨i,hi,k,ks,r.link hi v js ks ji.symm ki.symm f⟩
    by_cases ja : j = a
    · exact ja ▸ u
    exact ⟨j,js,i,hi,r.link js u ha hi ja ji e⟩
  exact ⟨i,hi,b,hb,r.link hi v ha hb ia ib e⟩

lemma adjacent (hi : i ∈ S) (v : Hub S h i) (ha : a ∈ S) (m : Active S h a)
    (ia : i ≠ a) : Live h a i := by
  obtain ⟨b,hb,e⟩ := m
  by_cases ib : i = b
  · exact ib.symm ▸ e
  obtain ⟨z,nz,_⟩ := (r.link hi v ha hb ia ib e).2
  exact ⟨z,nz⟩

lemma apart_at (hi : i ∈ S) (v : Hub S h i)
    (ha : a ∈ S) (ma : Active S h a) (hb : b ∈ S) (mb : Active S h b)
    (hc : c ∈ S) (mc : Active S h c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Apart h a b a c :=
  r.link hb (r.spread hi v hb mb) ha hc ab.symm bc
    (r.adjacent hc (r.spread hi v hc mc) ha ma ac.symm)

lemma isolated (sz : S.card = 5) (hi : i ∈ S) (v : Hub S h i) :
    ∃ o ∈ S, ¬ Active S h o := by
  obtain ⟨j,hj,k,hk,d⟩ := v
  obtain ⟨x,hx,nx⟩ := d.1
  obtain ⟨y,ny,_⟩ := d.2
  have ij := r.distinct (i := i) (j := j) ⟨y,ny⟩
  have ik := r.distinct (i := i) (j := k) ⟨x,nx⟩
  have jk : j ≠ k := by rintro rfl; exact nx hx
  let T := ((S.erase i).erase j).erase k
  have two : T.card = 2 := by
    rw [show T = _ from rfl,card_erase_of_mem
      (mem_erase.mpr ⟨jk.symm,mem_erase.mpr ⟨ik.symm,hk⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨ij.symm,hj⟩),card_erase_of_mem hi,sz]
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < T.card by omega)
  simp only [T,mem_erase] at ha hb
  obtain ⟨ak,aj,ai,as⟩ := ha
  obtain ⟨bk,bj,bi,bs⟩ := hb
  apply by_contra
  intro no
  have all (l) (hl : l ∈ S) : Active S h l := by_contra fun m => no ⟨l,hl,m⟩
  have u := r.spread hi ⟨j,hj,k,hk,d⟩ bs (all b bs)
  have g := r.adjacent bs u as (all a as) ab.symm
  have p := r.mon _ _ _ _ g (show Live h i j from ⟨y,ny⟩)
    (r.dis a as b bs i hi j hj (by simp [disjoint_left,ai,aj,bi,bj]))
  have q := r.mon _ _ _ _ g (show Live h i k from ⟨x,nx⟩)
    (r.dis a as b bs i hi k hk (by simp [disjoint_left,ai,ak,bi,bk]))
  exact nx ((q x).mp ((p x).mpr hx))

lemma others (sz : S.card = 5) (hi : i ∈ S) (v : Hub S h i)
    {o} (ho : o ∈ S) (no : ¬ Active S h o) : ∀ a ∈ S.erase o, Active S h a := by
  obtain ⟨j,hj,k,hk,d⟩ := v
  obtain ⟨x,hx,nx⟩ := d.1
  obtain ⟨y,ny,_⟩ := d.2
  have ij := r.distinct (i := i) (j := j) ⟨y,ny⟩
  have ik := r.distinct (i := i) (j := k) ⟨x,nx⟩
  have jk : j ≠ k := by rintro rfl; exact nx hx
  have more : ∃ a ∈ S.erase k, h i a x ≠ 0 := by
    by_contra! bad
    exact nx (r.corr i hi j hj k hk d k hk x bad)
  obtain ⟨a,ha,nz⟩ := more
  obtain ⟨ak,as⟩ := mem_erase.mp ha
  have ia := r.distinct (i := i) (j := a) ⟨x,nz⟩
  have ja : j ≠ a := by rintro rfl; exact nz hx
  let A : Finset (Fin n) := {i,j,k,a}
  have act : ∀ t ∈ A, Active S h t := by
    intro t ht
    simp only [A,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨j,hj,y,ny⟩
    · exact ⟨i,hi,r.flip ⟨y,ny⟩⟩
    · exact ⟨i,hi,r.flip ⟨x,nx⟩⟩
    exact ⟨i,hi,r.flip ⟨x,nz⟩⟩
  have sub : A ⊆ S.erase o := by
    have s : A ⊆ S := insert_subset hi (insert_subset hj (insert_subset hk (singleton_subset_iff.mpr as)))
    exact fun t m => mem_erase.mpr ⟨fun e => no (e ▸ act t m),s m⟩
  have eq : A = S.erase o := by
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem ho,sz]
    simp [A,ij,ik,ia,jk,ja,ak.symm]
  exact eq ▸ act

end Rules
end Pattern


theorem pattern (sz : S.card = 5) (h : Fin n → Fin n → Z → ℝ)
    (sym : ∀ i j z, h i j z = 0 ↔ h j i z = 0)
    (diag : ∀ i z, h i i z = 0)
    (mon : ∀ i j a b, (∃ z, h i j z ≠ 0) → (∃ z, h a b z ≠ 0) →
      ¬ Apart h i j a b → ∀ z, h i j z = 0 ↔ h a b z = 0)
    (dis : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      Disjoint ({i,j} : Finset (Fin n)) {k,l} → ¬ Apart h i j k l)
    (act : ∀ i ∈ S, ∃ j ∈ S.erase i, ∃ k ∈ S.erase i, ∃ z, h j k z ≠ 0)
    (corr : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, Apart h i j i k →
      ∀ a ∈ S, ∀ z, (∀ b ∈ S.erase a, h i b z = 0) → h i a z = 0)
    (ind : ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, Apart h i j i k) :
    ∃ o ∈ S, (∀ i ∈ S, ∀ z, h o i z = 0) ∧ ∀ i ∈ S.erase o, ∀ j ∈ (S.erase o).erase i,
      ∀ k ∈ (S.erase o).erase i, j ≠ k → Apart h i j i k := by
  have r : Pattern.Rules S h := ⟨sym,diag,mon,dis,act,corr⟩
  obtain ⟨i,hi,v⟩ := ind
  obtain ⟨o,ho,no⟩ := r.isolated sz hi v
  have all := r.others sz hi v ho no
  refine ⟨o,ho,fun j hj z => by_contra fun nz => no ⟨j,hj,z,nz⟩,?_⟩
  intro a ha b hb c hc bc
  obtain ⟨ba,m⟩ := mem_erase.mp hb
  obtain ⟨ca,l⟩ := mem_erase.mp hc
  exact r.apart_at hi v (mem_erase.mp ha).2 (all a ha) (mem_erase.mp m).2 (all b m)
    (mem_erase.mp l).2 (all c l) ba.symm ca.symm bc

end Rigidity.E3.Cofactor
