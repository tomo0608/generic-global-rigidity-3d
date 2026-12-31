module

public import Rigidity.Euclidean3.Geometry.Projection

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n} {S A : Slots G V}


def measure (S : Slots G V) (x : Config n 3) := pick S (measurements (restrict G V) 2 x)

def fiber (A : Slots G V) (M : StressMatrix n) (o : Fin n) (p : Config n 3) :=
  {q : Config n 3 | q ∈ pinnedSpace M V o ∧ measure A q = measure A p}

def projected (A : Slots G V) (M : StressMatrix n) (o : Fin n) (q : Config n 3) :=
  (pick A).comp (derivative G V M o q)

lemma rates {R : FiveProof.Rule} {u : Config n 3} (r : ∀ i k, R.relate (q i k) (u i k))
    (A : Slots G V) (e : A) :
    R.relate (measure A q e) (2 * pick A (rowMap (restrict G V) 2 q u) e) := by
  have rate (i : Edge (restrict G V)) :
      R.relate (measurements (restrict G V) 2 q i) (2 * rowMap (restrict G V) 2 q u i) := by
    have a : ∀ k, R.relate ((q (src i) - q (dst i)) k) ((u (src i) - u (dst i)) k) :=
      fun k => R.sub (r _ k) (r _ k)
    have h := rule_dot a a
    rw [dotProduct_comm (u (src i) - u (dst i)),← two_mul] at h
    rw [eval_row]
    simpa [vel,measurements,measure_sq,dotProduct,pow_two] using! h
  obtain ⟨_|i,h⟩ := e
  · have t := rule_sum rate
    rw [← mul_sum] at t
    exact t
  exact rate i

theorem Parameterized.regular (g : Parameterized G V p M)
    (c : Chart (tangent G V p M) S) (sub : A ⊆ S) (h : q ∈ fiber A M o p) :
    Function.Surjective (projected A M o q) := by
  intro y
  obtain ⟨_,⟨v,rfl⟩,e⟩ := c.onto_sub sub y
  have b : Stress G V 0 0 := ⟨rfl,by simp,by simp,by simp⟩
  obtain ⟨R,hp,m,z⟩ := g.vary (v := v.val) b
    (fun k => by rw [zero_mulVec,add_zero]; exact v.property k) (flat q)
  choose u hu using fun i k => z (i,k)
  have r : ∀ i k, R.relate (q i k) (u i k) := hu
  have a : u ∈ kernelSpace M := by
    intro k
    simpa using rule_product m (fun i => r i k) (h.1.1 k)
  refine ⟨⟨_,pin_mem g.2.1 o a⟩,?_⟩
  have t : rowMap (restrict G V) 2 q (pinAt V o u) = rowMap (restrict G V) 2 q u := by
    funext i
    rw [eval_row,eval_row,vel,vel,pin_diff o i.property.2.1 i.property.2.2.1]
  change pick A (rowMap (restrict G V) 2 q (pinAt V o u)) = y
  rw [t,← e]
  funext i
  have j := rates r A i
  rw [h.2] at j
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (R.unique j (rates hp A i))

end Rigidity.E3.GHT
