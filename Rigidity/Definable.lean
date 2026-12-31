module

public import Rigidity.FourInteger
public import Rigidity.Local

@[expose] public section

noncomputable section
open Function Set Matrix Finset
open scoped Classical
namespace Rigidity

def Term.lift {ι : Type} : Term ι → Term (Option ι)
  | .var i => .var (some i)
  | .rat r => .rat r
  | .exponent => .exponent
  | .add s t => .add s.lift t.lift
  | .neg s => .neg s.lift
  | .mul s t => .mul s.lift t.lift
  | .exp s => .exp s.lift

@[simp] theorem Term.eval_lift {ι : Type} (t : Term ι) (p : ℝ) (u : ι → ℝ) (r : ℝ) :
    t.lift.eval p (fun i => Option.elim i r u) = t.eval p u := by
  induction t <;> simp [Term.lift,Term.eval, *]

variable {n d : ℕ} {p : ℝ} {G : Graph n} {x : Config n d}

/-- A first-order graph, uniformly in extra free variables and in the output term. -/
def DefFn (p : ℝ) (f : Config n d → ℝ) : Prop :=
  ∀ (ι : Type) (ρ : Fin n → Fin d → ι) (t : Term ι), ∃ φ : Formula ι,
    ∀ u : ι → ℝ, φ.holds p u ↔ f (fun a k => u (ρ a k)) = t.eval p u

namespace DefFn
variable {f g : Config n d → ℝ}

theorem binary (hf : DefFn p f) (hg : DefFn p g)
    (op : ℝ → ℝ → ℝ)
    (term : ∀ {ι : Type}, Term ι → Term ι → Term ι)
    (hc : ∀ {ι : Type} (a b : Term ι) (u : ι → ℝ),
      (term a b).eval p u = op (a.eval p u) (b.eval p u)) :
    DefFn p (fun x => op (f x) (g x)) := by
  intro ι ρ t
  let ρ' := fun i k => some (some (ρ i k))
  obtain ⟨A,hA⟩ := hf (Option (Option ι)) ρ' (.var (some none))
  obtain ⟨B,hB⟩ := hg (Option (Option ι)) ρ' (.var none)
  refine ⟨.ex (.ex (.conj A (.conj B (.eq (term (.var (some none)) (.var none))
    t.lift.lift)))), ?_⟩
  intro u
  simp only [Formula.holds,hA,hB,hc,Term.eval_lift,Term.eval,ρ',Option.elim_some,Option.elim_none]
  constructor
  · rintro ⟨a,b,ea,eb,h⟩
    rw [ea,eb,h]
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem add (hf : DefFn p f) (hg : DefFn p g) : DefFn p (fun x => f x + g x) :=
  hf.binary hg (· + ·) Term.add (by intros; rfl)

theorem sub (hf : DefFn p f) (hg : DefFn p g) : DefFn p (fun x => f x - g x) :=
  hf.binary hg (· - ·) (fun a b => .add a (.neg b)) (by intros; simp [Term.eval,sub_eq_add_neg])

theorem mul (hf : DefFn p f) (hg : DefFn p g) : DefFn p (fun x => f x * g x) :=
  hf.binary hg (· * ·) Term.mul (by intros; rfl)

theorem int (z : ℤ) : DefFn p (fun _ : Config n d => (z : ℝ)) := by
  intro ι ρ t
  exact ⟨.eq (.rat z) t, by simp [Formula.holds, Term.eval]⟩

theorem zero : DefFn p (fun _ : Config n d => 0) := by simpa using int (p:=p) (n:=n) (d:=d) 0
theorem one : DefFn p (fun _ : Config n d => 1) := by simpa using int (p:=p) (n:=n) (d:=d) 1

theorem sum {α : Type} (S : Finset α) {f : α → Config n d → ℝ} (h : ∀ i, DefFn p (f i)) :
    DefFn p (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (zero (n:=n) (d:=d) (p:=p))
  | @insert a S ha ih => simpa only [sum_insert ha] using (h a).add ih

theorem prod {α : Type} (S : Finset α) {f : α → Config n d → ℝ} (h : ∀ i, DefFn p (f i)) :
    DefFn p (fun x => ∏ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (one (n:=n) (d:=d) (p:=p))
  | @insert a S ha ih => simpa only [prod_insert ha] using (h a).mul ih

theorem det {α : Type} [Fintype α] [DecidableEq α] {A : Config n d → Matrix α α ℝ}
    (h : ∀ i j, DefFn p (fun x => A x i j)) : DefFn p (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  exact sum _ fun σ => (int _).mul (prod _ fun i => h (σ i) i)

theorem gram {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    {A : Config n d → Matrix α β ℝ} (h : ∀ i j, DefFn p (fun x => A x i j)) :
    DefFn p (fun x => (A x * (A x)ᵀ).det) := by
  apply det
  intro i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact sum _ fun k => (h i k).mul (h j k)

theorem nonzero (hf : DefFn p f) (hx : PGeneric p x)
    (hd : Dense {y | f y ≠ 0}) : f x ≠ 0 := by
  intro hz
  obtain ⟨φ,hφ⟩ := hf (Fin n × Fin d) Prod.mk (.rat 0)
  have e : φ.holds p (flat x) := (hφ _).mpr (by simpa [flat,Term.eval] using hz)
  obtain ⟨u,hu⟩ := hx φ e
  let U := interior {v | φ.holds p v}
  have cf : Continuous (flat (n:=n) (d:=d)) := by unfold flat; fun_prop
  have nu : (flat ⁻¹' U : Set (Config n d)).Nonempty := ⟨fun a k => u (a,k),hu⟩
  obtain ⟨y,hy,hy'⟩ := hd.exists_mem_open (isOpen_interior.preimage cf) nu
  have holds : φ.holds p (flat y) := (interior_subset (s := {v | φ.holds p v})) hy'
  exact hy (by simpa [Term.eval,flat] using (hφ _).mp holds)

end DefFn
end Rigidity
