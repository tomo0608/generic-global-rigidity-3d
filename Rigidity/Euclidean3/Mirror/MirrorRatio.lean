module

public import Rigidity.Euclidean3.Mirror.MirrorDirections

@[expose] public section

/-! The use of the five-point type B obstruction in the pencil lemma.
After pinning a triangle the ratio of any two nonzero proportional
velocities would hold for every pinned motion. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A L : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r : Config n 4}

lemma change_scale {c : Fin n → ℝ} (m : Motion (restrict G V) (homogenize p c) r)
    (nc : ∀ i, c i ≠ 0) :
    ∃ t, Motion (restrict G V) (point p) t ∧ ∀ i, r i = c i • t i := by
  obtain ⟨x,hx,rfl⟩ := motion_lift nc m
  exact ⟨liftVel p x 1,by rw [point_eq]; exact lift_motion 1 hx,fun i => by simp [liftVel]⟩

lemma rescale (m : Motion (restrict G V) (point p) r) (c : Fin n → ℝ) :
    Motion (restrict G V) (homogenize p c) (fun i => c i • r i) := by
  rw [point_eq] at m
  obtain ⟨x,hx,rfl⟩ := motion_lift (a := 1) (fun _ => one_ne_zero) m
  simpa [liftVel] using! lift_motion c hx

namespace Aligned
variable (h : Aligned G V v p q L A a)
include h

lemma no_ratio (jt : Source.jt44) (s : OneStep G V v) (hb : b ∈ L) (ab : a ≠ b)
    (mr : Motion (restrict G (V.erase v)) (point p) r) (pin : Pinned A r)
    (nz : r a ≠ 0) (t : ℝ) (nt : t ≠ 0) : r b ≠ t • r a := by
  intro ratio
  obtain ⟨B,sub,sz⟩ := exists_subset_card_eq h.large
  have bs := sub.trans h.asub
  have bv : v ∉ B := fun m => h.vout (sub m)
  have an : a ∉ B := fun m => disjoint_left.mp h.dis h.left (sub m)
  have bn : b ∉ B := fun m => disjoint_left.mp h.dis hb (sub m)
  let S := insert a (insert b B)
  have size : S.card = 5 := by simp [S,ab,an,bn,sz]
  have eq : S \ {a,b} = B := by
    ext i
    by_cases ia : i = a
    · simp [ia,S,an]
    by_cases ib : i = b
    · simp [ib,S,bn]
    simp [S,ia,ib]
  have hp := h.witness.1
  obtain ⟨c,hy,nc⟩ := generic_scale hp
  let F := restrict G (V.erase v)
  let x := homogenize p c
  have fix : ∀ i ∈ S \ {a,b}, ∀ j ∈ S \ {a,b}, i ≠ j →
      FixedPair {w | Motion F x w} x i j := by
    rw [eq]
    intro i hi j hj _ w mw
    obtain ⟨u,m,rfl⟩ := motion_lift nc (G := G) (V := V.erase v) (p := p) (r := w) mw
    have e := preserved s.1 h.witness (bs hi) (bs hj)
      (by rw [h.fix i (mem_insert_of_mem (sub hi)),h.fix j (mem_insert_of_mem (sub hj))]) u m
    rw [show x = homogenize p c from rfl,hom_sigma,e,mul_zero]
  let ρ := c b * t / c a
  have non : ρ ≠ 0 := div_ne_zero (mul_ne_zero (nc _) nt) (nc _)
  have rel (w) (mw : Motion F x w) (pw : Pinned (S \ {a,b}) w) : w b = ρ • w a := by
    rw [eq] at pw
    obtain ⟨u,mu,eu⟩ := change_scale (G := G) (V := V.erase v) (p := p) mw nc
    have pu : Pinned B u := by
      intro i hi
      exact (smul_eq_zero.mp ((eu i).symm.trans (pw i hi))).resolve_left (nc i)
    obtain ⟨k,hk⟩ := one_motion (A := B) s hp (q := p) (fun _ _ _ => rfl)
      (bs.trans nbr_subset) (fun _ => z_span hp (s.1.2.1.degree s.1.1))
      (fun _ => z_span hp (by rw [card_insert_of_notMem bv,sz]))
      mr (fun _ hi => pin _ (sub hi)) (nbr_subset (h.lsub h.left)) nz _ mu pu
    rw [eu,eu,hk a (nbr_subset (h.lsub h.left)),hk b (nbr_subset (h.lsub hb)),ratio]
    simp only [smul_smul]
    congr 1
    unfold ρ
    field_simp [nc a]
  have pz : Pinned (S \ {a,b}) (fun i => c i • r i) := by
    rw [eq]
    exact fun i hi => by simp [pin i (sub hi)]
  have bad := pinned_zero jt hy size (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    ab fix non rel (rescale mr c) pz
  exact smul_ne_zero (nc a) nz bad.1

end Aligned
end Rigidity.E3.Mirror
