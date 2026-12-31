module

public import Rigidity.Euclidean3.Stress.OrbitReflect

@[expose] public section

/-! A triangular gauge. Strict pivots characterize the open patch.
The weak inequalities give a closed set meeting every orbit, including
orbits where this particular choice of pivots degenerates. -/
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace Rigidity.E3.Orbit
variable {n : ℕ} {V : Finset (Fin n)} {p q : Config n 3} {X : Set (Config n 3)}
  {a b c : Fin n}

def gauge (a b : Fin n) : Config n 3 →ₗ[ℝ] Point 3 where
  toFun x := ![x a 1,x a 2,x b 2]
  map_add' := by intro x y; ext i; fin_cases i <;> rfl
  map_smul' := by intro t x; ext i; fin_cases i <;> rfl

lemma gauge_zero : gauge a b p = 0 ↔ p a 1 = 0 ∧ p a 2 = 0 ∧ p b 2 = 0 := by
  constructor
  · exact fun h => ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
  rintro ⟨h,k,l⟩
  ext i
  fin_cases i <;> simp [gauge,h,k,l]

def positive (a b c : Fin n) (p : Config n 3) := 0 < p a 0 ∧ 0 < p b 1 ∧ 0 < p c 2
def weak (a b c : Fin n) (p : Config n 3) := 0 ≤ p a 0 ∧ 0 ≤ p b 1 ∧ 0 ≤ p c 2

lemma positive.weak (h : positive a b c p) : weak a b c p := ⟨h.1.le,h.2.1.le,h.2.2.le⟩

lemma Stable.representative (rot : Stable X) (m : p ∈ X) (a b c : Fin n) :
    ∃ y ∈ X, gram y = gram p ∧ gauge a b y = 0 ∧ weak a b c y := by
  obtain ⟨u,mu,gu,u1,u2,u0,_⟩ := rot.first m a
  obtain ⟨w,mw,gw,wa,w2,w1,_⟩ := rot.second mu a b u1 u2
  obtain ⟨y,my,gy,ya,yb,y2,_⟩ := rot.third mw a b c (wa ▸ u2) w2
  refine ⟨y,my,gy.trans (gw.trans gu),gauge_zero.mpr ?_,?_,?_,y2⟩
  · rw [ya,yb,wa]; exact ⟨u1,u2,w2⟩
  · rw [ya,wa]; exact u0
  rw [yb]; exact w1

lemma row_nonzero (h : FullSpan V p) (k : Fin 3) : ∃ i, p i k ≠ 0 := by
  by_contra! all
  have e := h (Pi.single k 1) 0 (by intro i _; simp [all])
  simpa using congrFun e k

lemma Stable.positive_rep (rot : Stable X) (span : ∀ x ∈ X, FullSpan V x) (m : p ∈ X) :
    ∃ y ∈ X, gram y = gram p ∧ ∃ a b c, gauge a b y = 0 ∧ positive a b c y := by
  obtain ⟨a,na⟩ := row_nonzero (span p m) 0
  obtain ⟨u,mu,gu,u1,u2,_,u0⟩ := rot.first m a
  obtain ⟨b,nb⟩ := row_nonzero (span u mu) 1
  obtain ⟨w,mw,gw,wa,w2,_,w1⟩ := rot.second mu a b u1 u2
  obtain ⟨c,nc⟩ := row_nonzero (span w mw) 2
  obtain ⟨y,my,gy,ya,yb,_,y2⟩ := rot.third mw a b c (by rw [wa,u2]) w2
  refine ⟨y,my,gy.trans (gw.trans gu),a,b,c,gauge_zero.mpr ?_,?_,?_,y2 nc⟩
  · rw [ya,yb,wa]; exact ⟨u1,u2,w2⟩
  · rw [ya,wa]; exact u0 na
  rw [yb]; exact w1 nb

lemma unique (gp : gauge a b p = 0) (gq : gauge a b q = 0)
    (pos : positive a b c p) (nonneg : weak a b c q) (gram_eq : gram p = gram q) : p = q := by
  obtain ⟨pa1,pa2,pb2⟩ := gauge_zero.mp gp
  obtain ⟨qa1,qa2,qb2⟩ := gauge_zero.mp gq
  have e (i j) : p i 0 * p j 0 + p i 1 * p j 1 + p i 2 * p j 2 =
      q i 0 * q j 0 + q i 1 * q j 1 + q i 2 * q j 2 := by
    simpa [gram,dotProduct,Fin.sum_univ_three] using congrFun (congrFun gram_eq i) j
  have a0 : p a 0 = q a 0 := by
    have t := e a a
    rw [pa1,pa2,qa1,qa2] at t
    nlinarith [pos.1,nonneg.1]
  have first (i) : p i 0 = q i 0 := by
    apply mul_left_cancel₀ pos.1.ne'
    simpa only [pa1,pa2,qa1,qa2,← a0,zero_mul,add_zero] using e a i
  have b1 : p b 1 = q b 1 := by
    have t := e b b
    rw [first,pb2,qb2] at t
    nlinarith [pos.2.1,nonneg.2.1]
  have second (i) : p i 1 = q i 1 := by
    apply mul_left_cancel₀ pos.2.1.ne'
    have t := e b i
    rw [first,first,pb2,qb2,← b1] at t
    linarith
  have c2 : p c 2 = q c 2 := by
    have t := e c c
    rw [first,second] at t
    nlinarith [pos.2.2,nonneg.2.2]
  have third (i) : p i 2 = q i 2 := by
    apply mul_left_cancel₀ pos.2.2.ne'
    have t := e c i
    rw [first,first,second,second,← c2] at t
    linarith
  funext i j
  fin_cases j
  · exact first i
  · exact second i
  exact third i

theorem transverse (g : gauge a b p = 0) (pos : positive a b c p)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (sk : Qᵀ = -Q)
    (h : gauge a b (fun i => Q *ᵥ p i) = 0) : Q = 0 := by
  obtain ⟨pa1,pa2,pb2⟩ := gauge_zero.mp g
  obtain ⟨x,y,z⟩ := gauge_zero.mp h
  simp only [mulVec,dotProduct,Fin.sum_univ_three,pa1,pa2,pb2,mul_zero,add_zero] at x y z
  have a10 := (mul_eq_zero.mp x).resolve_right pos.1.ne'
  have a20 := (mul_eq_zero.mp y).resolve_right pos.1.ne'
  rw [a20,zero_mul,zero_add] at z
  have a21 := (mul_eq_zero.mp z).resolve_right pos.2.1.ne'
  have e (i j) : Q j i = -Q i j := congrFun (congrFun sk i) j
  have diag (i) : Q i i = 0 := by linarith only [e i i]
  ext i j
  change Q i j = 0
  fin_cases i <;> fin_cases j <;> first
    | exact diag _
    | exact a10
    | exact a20
    | exact a21
    | exact (e 1 0).trans (by rw [a10,neg_zero])
    | exact (e 2 0).trans (by rw [a20,neg_zero])
    | exact (e 2 1).trans (by rw [a21,neg_zero])

end Rigidity.E3.Orbit
