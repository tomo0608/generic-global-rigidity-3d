module

public import Rigidity.FourPair

@[expose] public section

noncomputable section
open Function Finset
open scoped Classical
namespace Rigidity.Four
variable {n d m : ℕ}

lemma normalized {r t : ℝ} (hr : r ≠ 0) {f g v : Point d}
    (h : r*t + (∑ k, f k * g k * v k) = 0) :
    t + (∑ k, f k / r * g k * v k) = 0 := by
  apply mul_left_cancel₀ hr
  rw [mul_zero,mul_add,Finset.mul_sum,← h]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hr]

lemma eliminate {a b c v w : Point d} {r s t : ℝ}
    (ha : r - t + (∑ k, a k * v k) = 0)
    (hb : s - t + (∑ k, b k * w k) = 0)
    (hc : r - s + (∑ k, c k * (v k - w k)) = 0) :
    (∑ k, (a k - c k) * v k) + (∑ k, (-b k + c k) * w k) = 0 := by
  simp only [mul_sub,sum_sub_distrib] at hc
  simp only [sub_mul,add_mul,neg_mul,sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  linarith

def twoMore (x : Config n d) : Config (n+2) (d+1) :=
  Fin.cons (Fin.cons (-1:ℝ) (0 : Point d))
    (Fin.cons (Fin.cons (-2:ℝ) (fun _ : Fin d => (1:ℝ)))
      (fun i : Fin n => Fin.cons (0:ℝ) (x i)))

def restrictPattern (s : Pattern (n+2) (d+1)) : Pattern n d :=
  fun i j k => s i.succ.succ j.succ.succ k.succ

def rA (s : Pattern (n+2) (d+1)) (i : Fin n) := epsilon (s 0 i.succ.succ 0)
def rB (m : ℕ) (s : Pattern (n+2) (d+1)) (i : Fin n) :=
  epsilon (s (Fin.succ 0) i.succ.succ 0) * 2^m
def rC (m : ℕ) (s : Pattern (n+2) (d+1)) :=
  epsilon (s 0 (Fin.succ 0) 0) * (-1)^m
def alpha (s : Pattern (n+2) (d+1)) : Config n d :=
  fun i k => epsilon (s 0 i.succ.succ k.succ) / rA s i
def beta (m : ℕ) (s : Pattern (n+2) (d+1)) : Config n d :=
  fun i k => -(epsilon (s (Fin.succ 0) i.succ.succ k.succ) / rB m s i)
def gamma (m : ℕ) (s : Pattern (n+2) (d+1)) : Point d :=
  fun k => epsilon (s 0 (Fin.succ 0) k.succ) / rC m s

lemma rB_ne (m : ℕ) (s : Pattern (n+2) (d+1)) (i : Fin n) : rB m s i ≠ 0 :=
  mul_ne_zero (eps_ne _) (by positivity)

lemma rC_ne (m : ℕ) (s : Pattern (n+2) (d+1)) : rC m s ≠ 0 :=
  mul_ne_zero (eps_ne _) (by simp)

lemma constant_tail (v : Config n d) (h : ∀ i j, v i = v j) :
    ∃ t : Point d, ∀ i, v i = t := by
  cases n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n => exact ⟨v 0,fun i => h i 0⟩

set_option maxHeartbeats 600000 in
theorem twoMore_clique (hm : 2 ≤ m) (s : Pattern (n+2) (d+1)) (x : Config n d)
    (hold : clique m (restrictPattern s) x)
    (he : ∀ v w : Point d, (∀ i,
      (∑ k, (alpha s i k * x i k ^ m - gamma m s k) * v k) +
       ∑ k, (beta m s i k * (x i k - 1)^m + gamma m s k) * w k = 0) →
      v = 0 ∧ w = 0) : clique m s (twoMore x) := by
  intro u hu
  let tail : Config n d := fun i k => u i.succ.succ k.succ
  have ht : ∀ i j, tail i = tail j := by
    apply hold
    intro i j lt
    have h := hu i.succ.succ j.succ.succ (by simpa)
    rw [Fin.sum_univ_succ] at h
    simpa [twoMore,zero_pow (by omega : m ≠ 0),restrictPattern,tail] using h
  obtain ⟨t,ht'⟩ := constant_tail tail ht
  let v : Point d := fun k => u 0 k.succ - t k
  let w : Point d := fun k => u (Fin.succ 0) k.succ - t k
  have old (i : Fin n) (k : Fin d) : u i.succ.succ k.succ = t k := congrFun (ht' i) k
  have A (i : Fin n) : u 0 0 - u i.succ.succ 0 +
      (∑ k, alpha s i k * x i k ^ m * v k) = 0 := by
    apply normalized (r := rA s i) (f := fun k => epsilon (s 0 i.succ.succ k.succ))
      (g := fun k => x i k ^ m) (eps_ne _)
    have h := hu 0 i.succ.succ (Fin.succ_pos _)
    rw [Fin.sum_univ_succ] at h
    simpa [twoMore,rA,old,v] using h
  have B (i : Fin n) : u (Fin.succ 0) 0 - u i.succ.succ 0 +
      (∑ k, (epsilon (s (Fin.succ 0) i.succ.succ k.succ) / rB m s i) *
        (x i k - 1)^m * w k) = 0 := by
    apply normalized (rB_ne m s i)
    have h := hu (Fin.succ 0) i.succ.succ (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _))
    rw [Fin.sum_univ_succ] at h
    simpa [twoMore,rB,old,w] using h
  have C : u 0 0 - u (Fin.succ 0) 0 +
      (∑ k, gamma m s k * (v k - w k)) = 0 := by
    have c := hu 0 (Fin.succ 0) (Fin.succ_pos _)
    rw [Fin.sum_univ_succ] at c
    have e := normalized (rC_ne m s)
      (f := fun k : Fin d => epsilon (s 0 (Fin.succ 0) k.succ)) (g := fun _ => 1)
      (v := fun k => v k - w k) (t := u 0 0 - u (Fin.succ 0) 0) (by
        norm_num [twoMore,rC,v,w] at c ⊢
        exact c)
    simpa [gamma] using e
  obtain ⟨hv,hw⟩ := he v w (fun i => by simpa [beta] using eliminate (A i) (B i) C)
  have h0 (i : Fin n) : u 0 0 = u i.succ.succ 0 := by simpa [hv,sub_eq_zero] using A i
  have h1 : u 0 0 = u (Fin.succ 0) 0 := by simpa [hv,hw,sub_eq_zero] using C
  have va (k : Fin d) : u 0 k.succ = t k := sub_eq_zero.mp (congrFun hv k)
  have vb (k : Fin d) : u (Fin.succ 0) k.succ = t k := sub_eq_zero.mp (congrFun hw k)
  have all (i : Fin (n+2)) : u 0 = u i := by
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases ?_ (fun l => ?_) j
    · funext k
      exact Fin.cases h1 (fun l => (va l).trans (vb l).symm) k
    · funext k
      exact Fin.cases (h0 l) (fun r => (va r).trans (old l r).symm) k
  exact fun i j => (all i).symm.trans (all j)


/-- The signed complete graph on 2d vertices, with no realizability condition on the signs. -/
theorem clique_all (hm : 2 ≤ m) (hn : n = 2*d) (s : Pattern n d)
    {x : Config n d} (hx : AlgebraicGeneric x) : clique m s x := by
  induction d generalizing n with
  | zero =>
    intro u _ i j
    funext k
    exact Fin.elim0 k
  | succ d ih =>
    rw [Nat.mul_succ] at hn
    subst n
    have ha : ∀ i k, alpha s i k ≠ 0 := fun _ _ => div_ne_zero (eps_ne _) (eps_ne _)
    have hb : ∀ i k, beta m s i k ≠ 0 :=
      fun _ _ => neg_ne_zero.mpr (div_ne_zero (eps_ne _) (rB_ne _ _ _))
    obtain ⟨y,hy,he⟩ := simultaneous_pair hm rfl (alpha s) (beta m s) (gamma m s) ha hb
    exact clique_transfer m s hx
      (twoMore_clique hm s y (ih rfl (restrictPattern s) hy) he)

theorem complete_signed (hm : 2 ≤ m) (hn : n = 2*d)
    (σ : Slot (⊤ : Graph n) d → Bool) {x : Config n d} (hx : AlgebraicGeneric x) :
    Rigid (signedPower m σ x) := by
  let s : Pattern n d := fun i j k => if h : i < j then σ (⟨(i,j),h,h.ne⟩,k) else false
  have he : toSigns s = σ := by
    funext i
    have lt : src i.1 < dst i.1 := i.1.property.1
    simp only [toSigns,s,dif_pos lt]
    rfl
  rw [← he]
  exact (clique_iff m s x).mp (clique_all hm hn s hx)

theorem complete_integer (hm : 2 ≤ m) (hn : n = 2*d)
    {x : Config n d} (hx : AlgebraicGeneric x) : InfRigid ⊤ ((m:ℝ)+1) x := by
  change Rigid (weights ⊤ ((m:ℝ)+1) x)
  rw [weights_integer]
  exact complete_signed hm hn _ hx

theorem complete_packs [NeZero n] (hn : n = 2*d) : Packs (⊤ : Graph n) d := by
  obtain ⟨x,hx⟩ := (dense_algebraic n d).nonempty
  exact (complete_integer (m := 2) le_rfl hn (x := x) hx).packs

theorem complete_rigid [NeZero n] {p : ℝ} (hp : 1 < p) (hne : p ≠ 2) (hn : n = 2*d)
    {x : Config n d} (hx : PGeneric p x) : InfRigid ⊤ p x := by
  rcases regular_generic hp hx with ⟨_,hs⟩|⟨ha,m,rfl⟩
  · exact (generic_infRigid_nonint hp hs hx).mpr (complete_packs hn)
  · apply complete_integer _ hn ha
    by_contra! lt
    interval_cases m <;> (first | (norm_num at hp; done) | norm_num at hne)

theorem complete_local [NeZero n] {p : ℝ} (hp : 1 < p) (hne : p ≠ 2) (hn : n = 2*d)
    {x : Config n d} (hx : PGeneric p x) : Local ⊤ p x :=
  (complete_rigid hp hne hn hx).localRigidity hp hx.strict 0

theorem K8 {p : ℝ} (hp : 1 < p) (hne : p ≠ 2)
    {x : Config 8 4} (hx : PGeneric p x) : Local ⊤ p x :=
  complete_local hp hne rfl hx

end Rigidity.Four
