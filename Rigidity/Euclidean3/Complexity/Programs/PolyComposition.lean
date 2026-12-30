import Rigidity.Euclidean3.Complexity.Programs.PolyPrimitive

/-! Compile a composition by reserving one stack per intermediate result.
All calls reuse the same remaining scratch region. Each intermediate
stack is drained as soon as its enclosing call returns. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

def discard (k : K) : Block K :=
  ⟨(drain k).start,(drain k).code⟩

lemma run_discard [DecidableEq K] (s : Stacks K) (k : K) :
    Run (discard k) ((s k).length + 2) s (Function.update s k []) :=
  ⟨_,le_rfl,drain_exec k s⟩

variable {f : Args n → Word} {g : Fin n → Args m → Word}

def args (g : Fin n → Args m → Word) (x : Args m) : Args n := fun i => g i x

noncomputable def compTime (p : Polynomial ℕ) (b : Fin n → Polynomial ℕ) (I : Finset (Fin n)) :=
  p.comp (∑ i, b i) + ∑ i ∈ I, (b i + b i + C 2)

lemma wrap [Fintype K] [DecidableEq K] {a : Fin m → K} {o : K} {R : Finset K} {slot : Fin n → K}
    {p : Polynomial ℕ} {b : Fin n → Polynomial ℕ} {k : ℕ} {l : Fin n → ℕ}
    (hf : Costed f k p) (hg : ∀ i, Costed (g i) (l i) (b i))
    (lay : Layout slot o R) (other : ∀ i, Layout a (slot i) R) (inj : Function.Injective slot)
    (cap : k ≤ R.card) (enough : ∀ i, l i ≤ R.card) (I : Finset (Fin n)) :
    ∃ A : Block K, ∀ (s : Stacks K) (x : Args m), read a s = x → Ready o R s →
      (∀ i ∈ I, s (slot i) = []) → (∀ i ∉ I, s (slot i) = g i x) →
      Run A ((compTime p b I).eval (size x)) s (Function.update s o (f (args g x))) := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨B,r⟩ := hf slot o R lay cap
    refine ⟨B,fun s x _ ready _ loaded => ?_⟩
    have eq : read slot s = args g x := funext fun i => loaded i (by simp)
    have h := r s ready
    rw [eq] at h
    apply h.mono
    rw [compTime,sum_empty,add_zero,eval_comp,eval_finset_sum]
    exact mono _ (sum_le_sum fun i _ => Costed.length_at (hg i) x)
  | @insert i I hi ih =>
    obtain ⟨A,h⟩ := ih
    obtain ⟨B,r⟩ := hg i a (slot i) R (other i) (enough i)
    refine ⟨(B.seq A).seq (discard (slot i)),fun s x ax ready empty loaded => ?_⟩
    have si := empty i (mem_insert_self _ _)
    have call := r s ⟨si,ready.2⟩
    rw [ax] at call
    let y := Function.update s (slot i) (g i x)
    have same (c) (ne : c ≠ slot i) : y c = s c := Function.update_of_ne ne _ _
    have ey : read a y = x := funext fun j =>
      (same _ ((other i).out j)).trans (congrFun ax j)
    have ready' : Ready o R y :=
      ⟨(same _ (lay.out i).symm).trans ready.1,fun k hk =>
        (same _ (fun e => lay.input i (e ▸ hk))).trans (ready.2 _ hk)⟩
    have emp (j) (hj : j ∈ I) : y (slot j) = [] :=
      (same _ (fun e => hi (inj e ▸ hj))).trans (empty _ (mem_insert_of_mem hj))
    have load (j) (hj : j ∉ I) : y (slot j) = g j x := by
      by_cases ji : j = i
      · subst j; exact Function.update_self _ _ _
      exact (same _ (mt (@inj _ _) ji)).trans (loaded j (by simp [ji,hj]))
    let z := Function.update y o (f (args g x))
    have top : z (slot i) = g i x := by simp [z,y,lay.out i]
    have restore : Function.update z (slot i) [] = Function.update s o (f (args g x)) := by
      unfold z y
      rw [Function.update_comm (lay.out i).symm,Function.update_idem,← si,Function.update_eq_self]
    have d := run_discard z (slot i)
    rw [top,restore] at d
    apply ((call.seq (h y x ey ready' emp load)).seq d).mono
    have bnd := Costed.length_at (hg i) x
    rw [compTime,compTime,sum_insert hi]
    simp only [eval_add,eval_C]
    omega

theorem Computes.comp (hf : Computes f) (hg : ∀ i, Computes (g i)) :
    Computes (fun x => f (fun i => g i x)) := by
  obtain ⟨k,p,hf⟩ := hf
  choose l b c using hg
  refine ⟨n + k + ∑ i, l i,compTime p b univ,?_⟩
  intro K _ _ a o R lay cap
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (show n ≤ R.card by omega)
  let e := (equivFinOfCardEq sz).symm
  let slot : Fin n → K := fun i => (e i).val
  let T := R \ U
  have mem (i : Fin n) : slot i ∈ U := (e i).property
  have inj : Function.Injective slot := fun _ _ h => e.injective (Subtype.ext h)
  have fresh (i) : slot i ∉ T := fun h => (mem_sdiff.mp h).2 (mem i)
  have lo : Layout slot o T := ⟨fun i h => lay.fresh (h ▸ sub (mem i)),fresh,
    fun h => lay.fresh (sdiff_subset h)⟩
  have li (i) : Layout a (slot i) T := ⟨fun j h => lay.input j (h.symm ▸ sub (mem i)),
    fun j h => lay.input j (sdiff_subset h),fresh i⟩
  have sz' : T.card + U.card = R.card := card_sdiff_add_card_eq_card sub
  have le (i) : l i ≤ T.card := by
    have x : l i ≤ ∑ i, l i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  obtain ⟨A,r⟩ := wrap hf c lo li inj (by omega) le univ
  exact ⟨A,fun s ready => r s _ rfl ⟨ready.1,fun _ h => ready.2 _ (sdiff_subset h)⟩
    (fun i _ => ready.2 _ (sub (mem i))) (by simp)⟩

end Rigidity.E3.Poly
