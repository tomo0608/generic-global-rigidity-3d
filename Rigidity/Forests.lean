module

public import Rigidity.Rows

@[expose] public section

noncomputable section
open Function Matrix Finset SimpleGraph
open scoped Classical
namespace Rigidity
variable {n d : ℕ} {G : Graph n}

theorem constant_of_reachable {a b : Fin n} {f : Fin n → ℝ}
    (h : G.Reachable a b) (hf : ∀ i j, G.Adj i j → f i = f j) : f a = f b := by
  apply h.elim
  intro w
  clear h
  induction w with
  | nil => rfl
  | cons he _ ih => exact (hf _ _ he).trans ih

def piece (c : Edge G → Fin d) (k : Fin d) : Graph n where
  Adj a b := ∃ e, c e = k ∧ s(src e, dst e) = s(a,b)
  symm := by
    constructor
    rintro a b ⟨e,hc,he⟩
    exact ⟨e,hc,he.trans (Sym2.eq_swap)⟩
  loopless := by
    constructor
    rintro a ⟨e,_,h⟩
    have ne : src e ≠ dst e := e.property.1.ne
    rcases Sym2.eq_iff.mp h with he|he <;> exact ne (he.1.trans he.2.symm)

theorem partition_of_potentials (c : Edge G → Fin d)
    (h : ∀ e : Edge G, ∃ u : Fin n → ℝ, u (src e) ≠ u (dst e) ∧
      ∀ f : Edge G, f ≠ e → c f = c e → u (src f) = u (dst f)) :
    Forests G d := by
  refine ⟨piece c, ?_, ?_, ?_⟩
  · intro k
    apply isAcyclic_iff_forall_adj_isBridge.mpr
    intro a b hab
    obtain ⟨e,he,eq⟩ := hab
    rw [← eq]
    apply isBridge_iff.mpr
    intro path
    obtain ⟨u,ne,hu⟩ := h e
    apply ne
    apply constant_of_reachable (G := (piece c k).deleteEdges {s(src e,dst e)}) path
    intro i j hij
    obtain ⟨⟨f,hf,ef⟩, hn⟩ := deleteEdges_adj.mp hij
    have neq : f ≠ e := by
      rintro rfl
      exact hn ef.symm
    have same := hu f neq (hf.trans he.symm)
    rcases Sym2.eq_iff.mp ef with h'|h' <;> rw [h'.1,h'.2] at same
    · exact same
    · exact same.symm
  · intro a b
    constructor
    · intro hab
      rcases lt_or_gt_of_ne hab.ne with hlt|hgt
      · let e : Edge G := ⟨(a,b), hlt, hab⟩
        exact ⟨c e, e, rfl, rfl⟩
      · let e : Edge G := ⟨(b,a), hgt, hab.symm⟩
        exact ⟨c e, e, rfl, Sym2.eq_swap⟩
    · rintro ⟨_,e,_,he⟩
      have adj : G.Adj (src e) (dst e) := e.property.2
      rcases Sym2.eq_iff.mp he with h'|h' <;> rw [h'.1,h'.2] at adj
      · exact adj
      · exact adj.symm
  · rintro i j ne a b ⟨e,hi,ei⟩ ⟨f,hj,fj⟩
    exact ne (hi.symm.trans ((congrArg c (edge_inj (ei.trans fj.symm))).trans hj))

theorem necessary_forests {g : Slot G d → ℝ} (h : FullRows g) : Forests G d := by
  obtain ⟨W,hw⟩ := h
  let B := fun (e : Edge G) (k : Fin d) (f : Edge G) => g (e,k) * diff (W f) (e,k)
  let L := (Matrix.detRowAlternating (n := Edge G) (R := ℝ)).toMultilinearMap
  have eq : test W g = Matrix.of (fun e => ∑ k, B e k) := by
    ext e f
    simp only [Matrix.of_apply, Finset.sum_apply, B, test, rate]
  rw [eq] at hw
  change L (fun e => ∑ k, B e k) ≠ 0 at hw
  rw [L.map_sum (α := fun _ => Fin d) B] at hw
  obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  let A : Matrix (Edge G) (Edge G) ℝ := Matrix.of (fun e => B e (c e))
  have hd : A.det ≠ 0 := hc
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  apply partition_of_potentials c
  intro e
  obtain ⟨v,hv⟩ := surj (fun f => if f = e then 1 else 0)
  let u := fun i => ∑ a, W a i (c e) * v a
  have huv (f : Edge G) (hf : c f = c e) :
      g (f,c e) * (u (src f) - u (dst f)) = if f = e then 1 else 0 := by
    have ev := congrFun hv f
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, B, hf, diff,
      mul_assoc, sub_mul] at ev
    simpa only [u, ← Finset.sum_sub_distrib, Finset.mul_sum] using ev
  refine ⟨u, ?_, ?_⟩
  · intro he
    have hh := huv e rfl
    simp [he] at hh
  · intro f hn hf
    have nz : g (f,c e) ≠ 0 := by
      intro hz
      apply hd
      apply Matrix.det_eq_zero_of_row_eq_zero f
      intro j
      simp [A,B,hf,hz]
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((huv f hf).trans (if_neg hn))).resolve_left nz)

theorem free_iff_forests : (∃ g : Slot G d → ℝ, FullRows g) ↔ Forests G d :=
  ⟨fun ⟨_,h⟩ => necessary_forests h, forest_formal⟩

end Rigidity
