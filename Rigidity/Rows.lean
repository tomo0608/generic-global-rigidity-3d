module

public import Rigidity.Geometry
public import Rigidity.Line
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section
open Function Matrix Finset SimpleGraph
open scoped Classical
namespace Rigidity
variable {n d : ℕ} {G : Graph n}

abbrev Edge (G : Graph n) := {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

def src (e : Edge G) := e.val.1
def dst (e : Edge G) := e.val.2

theorem edge_inj {e f : Edge G} (h : s(src e, dst e) = s(src f, dst f)) : e = f := by
  rcases Sym2.eq_iff.mp h with he | he
  · exact Subtype.ext (Prod.ext he.1 he.2)
  · have hlt : src e < dst e := e.property.1
    rw [he.1, he.2] at hlt
    exact (not_lt_of_ge f.property.1.le hlt).elim

abbrev Slot (G : Graph n) (d : ℕ) := Edge G × Fin d

def diff (x : Config n d) (i : Slot G d) := x (src i.1) i.2 - x (dst i.1) i.2

def weights (G : Graph n) (p : ℝ) (x : Config n d) (i : Slot G d) : ℝ :=
  (if diff x i < 0 then -1 else 1) * |diff x i| ^ (p-1)

def rate (g : Slot G d → ℝ) (u : Config n d) (e : Edge G) :=
  ∑ k : Fin d, g (e,k) * diff u (e,k)

/-- Evaluation of all edge rows on one test velocity per edge. -/
def test (W : Edge G → Config n d) (g : Slot G d → ℝ) : Matrix (Edge G) (Edge G) ℝ :=
  Matrix.of fun e f => rate g (W f) e

def FullRows (g : Slot G d → ℝ) := ∃ W, (test W g).det ≠ 0

def IndependentAt (G : Graph n) (p : ℝ) (x : Config n d) := FullRows (weights G p x)

def InfRigid (G : Graph n) (p : ℝ) (x : Config n d) : Prop :=
  ∀ u, (∀ e, rate (weights G p x) u e = 0) → ∀ a b, u a = u b

theorem fullRows_iff_surjective {g : Slot G d → ℝ} :
    FullRows g ↔ Surjective (rate g) := by
  constructor
  · rintro ⟨W,hw⟩ y
    obtain ⟨v,hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
      ((test W g).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hw))) y
    refine ⟨fun i k => ∑ f, W f i k * v f, ?_⟩
    rw [← hv]
    funext e
    simp only [Matrix.mulVec, dotProduct, test, Matrix.of_apply, rate, diff,
      ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · intro h
    choose W hW using fun f => h ((1 : Matrix (Edge G) (Edge G) ℝ) f)
    have eq : test W g = 1 := by
      ext e f
      change rate g (W f) e = _
      simp only [hW, Matrix.one_apply, eq_comm (a := f)]
    exact ⟨W, by rw [eq, det_one]; exact one_ne_zero⟩

theorem test_multi (W : Edge G → Config n d) :
    MultiAffine fun g => (test W g).det := by
  intro g i
  let M := test W g
  let v := fun f => diff (W f) i
  have upd (a : ℝ) : test W (update g i a) =
      M.updateRow i.1 (M i.1 + (a-g i) • v) := by
    ext e f
    by_cases he : e = i.1
    · subst e
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M,
        test, Matrix.of_apply, rate, v]
      rw [← add_sum_erase _ _ (mem_univ i.2),
        ← add_sum_erase _ (fun k => g (i.1,k) * diff (W f) (i.1,k)) (mem_univ i.2)]
      have hrest : ∀ k ∈ univ.erase i.2, update g i a (i.1,k) = g (i.1,k) := by
        intro k hk
        exact update_of_ne (fun he => (mem_erase.mp hk).1 (congrArg Prod.snd he)) _ _
      rw [sum_congr (s₁ := univ.erase i.2) rfl
        (fun k hk => congrArg (fun b => b * diff (W f) (i.1,k)) (hrest k hk))]
      simp only [Prod.mk.eta, update_self]
      ring
    · rw [Matrix.updateRow_ne he]
      simp only [M, test, Matrix.of_apply, rate]
      apply Finset.sum_congr rfl
      intro k _
      rw [update_of_ne (show (e,k) ≠ i from fun eq => he (congrArg Prod.fst eq))]
  dsimp only
  rw [upd, upd, det_updateRow_add, det_updateRow_add, det_updateRow_smul,
    det_updateRow_smul, updateRow_eq_self]
  change M.det = _
  ring

theorem forest_formal (h : Forests G d) : ∃ g : Slot G d → ℝ, FullRows g := by
  obtain ⟨T, ac, cov, disj⟩ := h
  choose c hc using fun e : Edge G => (cov (src e) (dst e)).mp e.property.2
  let D (e : Edge G) := (T (c e)).deleteEdges {s(src e, dst e)}
  let u (e : Edge G) (i : Fin n) : ℝ := if (D e).Reachable (src e) i then 1 else 0
  let W : Edge G → Config n d := fun e i k => if k = c e then u e i else 0
  let g : Slot G d → ℝ := fun i => if i.2 = c i.1 then 1 else 0
  have mat : test W g = 1 := by
    ext e f
    simp only [test, Matrix.of_apply, rate, g, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', mem_univ, if_true, diff, W, Matrix.one_apply]
    by_cases he : e = f
    · subst f
      have hd : ¬ (D e).Reachable (src e) (dst e) :=
        (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (ac _) (hc e)))
      simp [u,hd,Reachable.refl]
    · by_cases eq : c e = c f
      · have adj : (D f).Adj (src e) (dst e) :=
          deleteEdges_adj.mpr ⟨eq ▸ hc e, fun hh => he (edge_inj hh)⟩
        have iff : (D f).Reachable (src f) (src e) ↔ (D f).Reachable (src f) (dst e) :=
          ⟨fun a => a.trans adj.reachable, fun a => a.trans adj.symm.reachable⟩
        simp [he,eq,u,iff]
      · simp [he,eq]
  exact ⟨g,W,by rw [mat,det_one]; exact one_ne_zero⟩

end Rigidity
