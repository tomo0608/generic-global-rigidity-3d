module

public import Rigidity.Euclidean3.Mirror.MirrorRatio

@[expose] public section

/-! The two aligned flexes span the same plane. We use commuting
identities for evaluations, with no commutation assumption on the
derivations themselves. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A L : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r : Config n 4} {D E : Diff}

def dr (D : Diff) (r : Config n 4) : Config n 4 := fun i => diff D (r i)

lemma diff_add (D : Diff) (x y : Point 4) : diff D (x+y) = diff D x + diff D y := by
  ext; simp [diff]

lemma diff_mem (D : Diff) {U : Submodule ℝ (Point 4)} {x y t : Point 4}
    (a : x ∈ U) (b : y ∈ U) (da : diff D x ∈ U) (db : diff D y ∈ U)
    (h : t ∈ Submodule.span ℝ ({x,y} : Set (Point 4))) : diff D t ∈ U := by
  obtain ⟨s,k,rfl⟩ := Submodule.mem_span_pair.mp h
  rw [diff_add,diff_smul,diff_smul]
  exact U.add_mem (U.add_mem (U.smul_mem _ da) (U.smul_mem _ a))
    (U.add_mem (U.smul_mem _ db) (U.smul_mem _ b))

lemma point_diff (D : Diff) (p : Config n 3) (i) (zero : diff D (p i) = 0) :
    diff D (point p i) = 0 := by
  funext k
  cases k using Fin.cases with
  | zero => exact Derivation.map_one_eq_zero D
  | succ k => exact congrFun zero k

lemma fixed_deriv (D : Diff) (m : Motion (restrict G W) (point p) r)
    (fix : ∀ i ∈ W, diff D (p i) = 0) (off : ∀ i ∉ W, r i = 0 ∨ diff D (p i) = 0) :
    Motion (restrict G W) (point p) (dr D r) := by
  constructor
  · intro i
    by_cases hi : i ∈ W
    · have e := congrArg D (m.1 i)
      rw [diff_dot,point_diff D p i (fix i hi),dotProduct_zero,add_zero,map_zero] at e
      exact e
    rcases off _ hi with z|z
    · simp [dr,z]
    have e := congrArg D (m.1 i)
    rw [diff_dot,point_diff D p i z,dotProduct_zero,add_zero,map_zero] at e
    exact e
  rintro i j ⟨hi,hj,e⟩
  have t := congrArg D (m.2 i j ⟨hi,hj,e⟩)
  simp only [sigma,map_add,diff_dot,point_diff D p i (fix i hi),point_diff D p j (fix j hj),
    dotProduct_zero,add_zero,map_zero] at t
  exact t

lemma fixed_multiple (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (he : Equivalent (restrict G V) 2 p q)
    (sub : A ⊆ V.erase v)
    (span : ∀ x, (∀ i ∈ nbr G V v, z (q i) ⬝ᵥ x = 0) → x = 0)
    (basis : ∀ x, (∀ i ∈ insert v A, z (q i) ⬝ᵥ x = 0) → x = 0)
    (m : Motion (restrict G (V.erase v)) (point q) r) (pin : Pinned A r)
    (ha : a ∈ V.erase v) (nz : r a ≠ 0)
    (fix : ∀ i ∈ V.erase v, diff E (q i) = 0) :
    ∃ c : ℝ, ∀ i ∈ V.erase v, diff E (r i) = c • r i := by
  let t : Config n 4 := fun i => if i ∈ V.erase v then r i else 0
  have mt : Motion (restrict G (V.erase v)) (point q) t := by
    refine ⟨fun i => ?_,fun i j e => ?_⟩
    · by_cases hi : i ∈ V.erase v <;> simp only [t,if_true,if_false,hi,m.1 i,dotProduct_zero]
    simpa only [sigma,t,if_pos e.1,if_pos e.2.1] using m.2 i j e
  have dt := fixed_deriv E mt fix (fun i hi => Or.inl (by simp only [t,if_neg hi]))
  obtain ⟨c,hc⟩ := one_motion s hp he sub span basis m pin ha nz _ dt
    (fun i hi => by simp only [dr,t,if_pos (sub hi),pin i hi,diff_zero])
  exact ⟨c,fun i hi => by simpa only [dr,t,if_pos hi] using hc i hi⟩

namespace Aligned
variable (h : Aligned G V v p q L A a)
include h

lemma no_orth (hi : b ∈ L) : z (p b) ⬝ᵥ gap p q b ≠ 0 := by
  intro eq
  have e := gap_eval (p := p) (q := q) (p b) b
  rw [eq,mul_zero,sq_zero,sub_zero] at e
  exact sq_ne (h.moved b hi).symm e.symm

lemma normal_nonzero (hi : b ∈ L) : gap p q b ≠ 0 := fun e =>
  h.no_orth hi (by rw [e,dotProduct_zero])

lemma at_anchor (hi : b ∈ L) : z (p b) ⬝ᵥ gap p q a ≠ 0 := by
  obtain ⟨t,e⟩ := h.normal b hi
  intro z
  exact h.no_orth hi (by rw [e,dotProduct_smul,z,smul_zero])

variable (d : Directions V A v a p q D E)
include d

lemma pmotion : Motion (restrict G (V.erase v)) (point p) (speed D p) := by
  apply speed_motion
  intro i hi j hj e
  rw [show sq (p i) (p j) = sq (q i) (q j) from h.witness.2.1 _ _
    ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,e⟩,diff_sq,d.qfix i hi,d.qfix j hj,sub_self,
    dotProduct_zero,mul_zero]

lemma qmotion : Motion (restrict G (V.erase v)) (point q) (speed E q) :=
  h.move_q E (by intro i hi j hj _; rw [diff_sq,d.pfix i hi,d.pfix j hj,sub_self,
    dotProduct_zero,mul_zero])

lemma deriv_gap (hi : b ∈ L) : diff D (gap p q b) = -speed D p b := by
  rw [gap,diff_sub,show diff D (u (q b)) = 0 from
    (speed_zero _ _ _).mpr (d.qfix b (nbr_subset (h.lsub hi))),zero_sub]
  rfl

lemma deriv_gap' (hi : b ∈ L) : diff E (gap p q b) = speed E q b := by
  rw [gap,diff_sub,show diff E (u (p b)) = 0 from
    (speed_zero _ _ _).mpr (d.pfix b (nbr_subset (h.lsub hi))),sub_zero]
  rfl

lemma relation (hi : b ∈ L) {t : ℝ} (e : gap p q b = t • gap p q a) :
    speed D p b = t • speed D p a - D t • gap p q a := by
  have k := congrArg (diff D) e
  rw [diff_smul,h.deriv_gap d hi,h.deriv_gap d h.left,smul_neg] at k
  exact neg_injective (by rw [k]; abel)

lemma deriv_ne (jt : Source.jt44) (s : OneStep G V v) (hi : b ∈ L) (ne : a ≠ b)
    {t : ℝ} (e : gap p q b = t • gap p q a) : D t ≠ 0 := by
  intro zero
  have nz : t ≠ 0 := fun et => h.normal_nonzero hi (by rw [e,et,zero_smul])
  exact h.no_ratio jt s hi ne (h.pmotion d) d.pin d.pnon t nz
    (by rw [h.relation d hi e,zero,zero_smul,sub_zero])

lemma pencil (jt : Source.jt44) (s : OneStep G V v) (hb : b ∈ L) (ne : a ≠ b) :
    Pencil G (V.erase v) (nbr G V v) (point p) (speed D p) a b ∧
    gap p q a ∈ plane (speed D p) a b := by
  let U := plane (speed D p) a b
  have ra : speed D p a ∈ U := Submodule.subset_span (by simp)
  have rb : speed D p b ∈ U := Submodule.subset_span (by simp)
  obtain ⟨t,e⟩ := h.normal b hb
  have nz := h.deriv_ne d jt s hb ne e
  have eq := h.relation d hb e
  have normal : gap p q a ∈ U := by
    have mem : D t • gap p q a ∈ U := by
      rw [← sub_sub_cancel (t • speed D p a) (D t • gap p q a),← eq]
      exact U.sub_mem (U.smul_mem t ra) rb
    simpa [smul_smul,nz] using U.smul_mem (D t)⁻¹ mem
  have ab : point p a ⬝ᵥ speed D p b ≠ 0 := by
    rw [eq,dotProduct_sub,dotProduct_smul,(h.pmotion d).1 a,smul_zero,zero_sub,
      dotProduct_smul,smul_eq_mul]
    exact neg_ne_zero.mpr (mul_ne_zero nz (h.at_anchor h.left))
  have pair := congrArg D (h.flat a h.left b hb)
  rw [speed_rate,diff_sq,d.qfix a (nbr_subset (h.lsub h.left)),d.qfix b (nbr_subset (h.lsub hb)),
    sub_self,dotProduct_zero,mul_zero,sigma] at pair
  refine ⟨⟨h.pmotion d,h.lsub h.left,h.lsub hb,ab,fun z => ab (by linarith),
    h.large.trans (card_le_card ?_),?_⟩,normal⟩
  · exact fun i hi => mem_filter.mpr ⟨h.asub hi,d.pin i hi⟩
  intro i hi
  rw [h.split] at hi
  rcases mem_union.mp hi with mi|mi
  · obtain ⟨c,f⟩ := h.normal _ mi
    rw [h.relation d mi f]
    exact U.sub_mem (U.smul_mem _ ra) (U.smul_mem _ normal)
  rw [d.pin _ mi]
  exact U.zero_mem

end Aligned
end Rigidity.E3.Mirror
