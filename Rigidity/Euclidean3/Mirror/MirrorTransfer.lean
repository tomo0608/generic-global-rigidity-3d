module

public import Rigidity.Euclidean3.Mirror.MirrorFrame
public import Rigidity.Euclidean3.Stress.GenericStress

@[expose] public section

/-! Rational transport of the stationary plane. The generator is
first projected to the coordinate field. Its derivative need not be
chosen in that field, since it occurs only linearly. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r d : Config n 4}

abbrev KField := IntermediateField ℚ ℝ

structure MapOver (K J : KField) (T S : ℝ →+ ℝ) : Prop where
  mul : ∀ x ∈ K, ∀ u, T (x * u) = T x * T u
  mem : ∀ x ∈ K, T x ∈ J
  inv : ∀ x ∈ K, S (T x) = x

def Rationals (K : KField) (x : Point 4) := ∀ j, x j ∈ K
def Rational (K : KField) (y : Config n 4) := ∀ i, Rationals K (y i)
def push (T : ℝ →+ ℝ) (y : Config n 4) : Config n 4 := fun i j => T (y i j)

lemma rational_point (p : Config n 3) : Rational (Coords p) (point p) := by
  intro i j
  cases j using Fin.cases with
  | zero => exact (Coords p).one_mem
  | succ k => exact coord_mem p i k

lemma coordinate_maps (hp : AlgebraicGeneric p) (hq : AlgebraicGeneric q) :
    ∃ T S, MapOver (Coords p) (Coords q) T S ∧ MapOver (Coords q) (Coords p) S T ∧
      push T (point p) = point q := by
  obtain ⟨e,eq⟩ := coord_equiv hp hq
  obtain ⟨l,hl⟩ := separate (Coords p) (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨k,hk⟩ := separate (Coords q) (one_ne_zero : (1 : ℝ) ≠ 0)
  have ev {p q : Config n 3} (e : Coords p ≃+* Coords q) (l : ℝ →ₗ[Coords p] Coords p)
      (hl : l 1 = 1) (x : Coords p) : transport e l x.val = (e x).val := by
    have one : transport e l 1 = 1 := by
      change (e (l 1)).val = 1
      rw [hl,map_one]; rfl
    simpa only [one,one_mul] using transport_mul e l 1 x
  have map {p q : Config n 3} (e : Coords p ≃+* Coords q) (l : ℝ →ₗ[Coords p] Coords p)
      (hl : l 1 = 1) (k : ℝ →ₗ[Coords q] Coords q) (hk : k 1 = 1) :
      MapOver (Coords p) (Coords q) (transport e l) (transport e.symm k) := by
    constructor
    · intro x hx u
      rw [mul_comm,transport_mul e l u ⟨x,hx⟩,mul_comm,ev e l hl ⟨x,hx⟩]
    · intro x hx
      exact (e (l x)).property
    intro x hx
    rw [ev e l hl ⟨x,hx⟩,ev e.symm k hk, RingEquiv.symm_apply_apply]
  refine ⟨_,_,map e l hl k hk,map e.symm k hk l hl,?_⟩
  funext i j
  cases j using Fin.cases with
  | zero =>
    change (e (l 1)).val = 1
    rw [hl,map_one]; rfl
  | succ j =>
    change transport e l (coord p i j).val = (coord q i j).val
    rw [ev e l hl,eq]

namespace MapOver
variable {K J : KField} {T S : ℝ →+ ℝ} (m : MapOver K J T S)
include m

lemma dot {x : Point 4} (h : Rationals K x) (z : Point 4) :
    T (x ⬝ᵥ z) = (fun i => T (x i)) ⬝ᵥ (fun i => T (z i)) := by
  simp only [dotProduct,map_sum,m.mul _ (h _)]

lemma push_mem (hr : Rational K r) : Rational J (push T r) := fun i j => m.mem _ (hr i j)

lemma push_inv (hr : Rational K r) : push S (push T r) = r := by
  funext i j
  exact m.inv _ (hr i j)

lemma push_zero (hr : Rational K r) (i) : push T r i = 0 ↔ r i = 0 := by
  constructor
  · intro h
    funext j
    have e : T (r i j) = 0 := congrFun h j
    rw [← m.inv _ (hr i j),e,map_zero]; rfl
  intro h
  funext k; simp [push,h]

lemma push_dot (hy : Rational K y) (r : Config n 4) (i j : Fin n) :
    T (y i ⬝ᵥ r j) = push T y i ⬝ᵥ push T r j := m.dot (hy i) (r j)

lemma push_sigma (hy : Rational K y) (r : Config n 4) (i j : Fin n) :
    T (sigma y r i j) = sigma (push T y) (push T r) i j := by
  rw [sigma,map_add,m.push_dot hy,m.push_dot hy]; rfl

lemma push_motion (hy : Rational K y) (h : Motion G y r) : Motion G (push T y) (push T r) :=
  ⟨fun i => by rw [← m.push_dot hy,h.1 i,map_zero],
    fun i j e => by rw [← m.push_sigma hy,h.2 i j e,map_zero]⟩

lemma push_plane (hr : Rational K r) {i : Fin n} (h : d i ∈ plane r a b) :
    push T d i ∈ plane (push T r) a b := by
  obtain ⟨c,k,h⟩ := Submodule.mem_span_pair.mp h
  refine Submodule.mem_span_pair.mpr ⟨T c,T k,?_⟩
  funext j
  have eq := congrArg T (congrFun h j)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,mul_comm c,mul_comm k,
    m.mul _ (hr a j),m.mul _ (hr b j)] at eq
  simp only [push,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm (T c),mul_comm (T k)]
  exact eq

lemma push_frame (hy : Rational K y) (hr : Rational K r) (f : Frame G V W A y r a b) :
    Frame G V W A (push T y) (push T r) a b := by
  have nz (i j) (ne : y i ⬝ᵥ r j ≠ 0) : push T y i ⬝ᵥ push T r j ≠ 0 := by
    intro zero
    have e : y i ⬝ᵥ r j ∈ K := K.sum_mem (fun k _ => K.mul_mem (hy i k) (hr j k))
    exact ne (by rw [← m.inv _ e,m.push_dot hy,zero,map_zero])
  refine ⟨⟨m.push_motion hy f.motion,f.left,f.right,nz a b f.ab,nz b a f.ba,
    f.large.trans (card_le_card ?_),fun i hi => m.push_plane hr (f.inside i hi)⟩,
    f.sub,f.subset,f.large,fun i hi => (m.push_zero hr _).mpr (f.fixed i hi),?_⟩
  · exact fun i hi => mem_filter.mpr ⟨f.subset hi,(m.push_zero hr _).mpr (f.fixed i hi)⟩
  intro i hi n j hj
  rw [← m.push_sigma hy,f.closed i hi (mt (m.push_zero hr _).mpr n) j hj,map_zero]

lemma push_jet (back : MapOver J K S T) (hy : Rational K y) (hr : Rational K r)
    (jet : MetricJet G V W y r a b metric d) :
    MetricJet G V W (push T y) (push T r) a b metric (push T d) := by
  have me (i j) : T (metric (r i) (r j)) = metric (push T r i) (push T r j) := by
    simp only [metric,map_sum,m.mul _ (hr i _),push]
  have pair (i j) (e : sigma y d i j + 2 * metric (r i) (r j) = 0) :
      sigma (push T y) (push T d) i j + 2 * metric (push T r i) (push T r j) = 0 := by
    rw [two_mul] at e ⊢
    simpa only [map_add,m.push_sigma hy,me,map_zero] using congrArg T e
  refine ⟨fun i => ?_,fun i hi j hj a => pair i j (jet.edge _ hi _ hj a),
    fun i hi n j hj => pair i j (jet.closed i hi (mt (m.push_zero hr _).mpr n) _ hj),
    fun i z => ?_,fun i h => ?_⟩
  · simpa only [map_add,m.push_dot hy,me,map_zero] using congrArg T (jet.vertex i)
  · funext k; simp [push,jet.zero i ((m.push_zero hr _).mp z)]
  apply m.push_plane hr
  apply jet.inside
  have z := back.push_plane (m.push_mem hr) h
  rwa [m.push_inv hr] at z

end MapOver
end Rigidity.E3.Mirror
