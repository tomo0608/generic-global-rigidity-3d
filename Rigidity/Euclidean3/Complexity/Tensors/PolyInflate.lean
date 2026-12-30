import Rigidity.Euclidean3.Complexity.Tensors.PolyInflateIndex
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCRankLoop

/-! The affine expansion and joint tensor substitution on rational tables.
The constant part of the expansion is the original tensor table. Fresh
variables use the three consecutive segments indexed by varCode. -/
open Finset Matrix
namespace Rigidity.E3.Poly

def inflateCoeff (d : TensorDims) (a : ℕ) (A : Triple) : Triple :=
  fun k p i j =>
    let u := tensorDigit d (i % tensorSize d)
    let v := tensorDigit d (j % tensorSize d)
    if ∀ l ∈ univ.erase k, u l = v l then
      ∑ h ∈ range a, if p = varCode a d k h (u k) (v k) then
        A k h (i / tensorSize d) (j / tensorSize d) else 0
    else 0

def joinTriple (d e : TensorDims) (a : ℕ) (M N : Triple) : Triple :=
  fun k l i j =>
    (if i % e k = j % e k then M k l (i / e k) (j / e k) else 0) +
    N k (varCode a d k l (i / e k) (j / e k)) (i % e k) (j % e k)

section Complexity
variable {m : ℕ} {D E : Args m → TensorDims} {A M N : Args m → Triple}
  {a i j p : Args m → ℕ}

theorem computes_inflateEntry (k : Fin 3) (hd : ComputesDims D) (ha : ComputesNat a)
    (hA : ComputesTriple A) (hp : ComputesNat p) (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => inflateCoeff (D x) (a x) (A x) k (p x) (i x) (j x)) := by
  have u := hd.digit (hi.mod hd.size)
  have v := hd.digit (hj.mod hd.size)
  unfold inflateCoeff
  apply u.iteOn v (univ.erase k) _ (.const 0)
  apply ComputesRat.sumNat ha
  exact hp.weaken.iteRat
    (computes_varCode k ha.weaken hd.weaken (proj 0).natLength (u k).weaken (v k).weaken)
    (ComputesTable.get (hA k) (hi.div hd.size).weaken (hj.div hd.size).weaken) (.const 0)

theorem computes_inflateCoeff (hd : ComputesDims D) (ha : ComputesNat a)
    (hA : ComputesTriple A) :
    ComputesTriple (fun x => inflateCoeff (D x) (a x) (A x)) :=
  fun k => computes_inflateEntry k hd.weaken.weaken.weaken ha.weaken.weaken.weaken
    hA.weaken.weaken.weaken (proj _).natLength (proj _).natLength (proj _).natLength

theorem computes_joinEntry (k : Fin 3) (hd : ComputesDims D) (he : ComputesDims E)
    (ha : ComputesNat a) (hM : ComputesTriple M) (hN : ComputesTriple N)
    (hp : ComputesNat p) (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => joinTriple (D x) (E x) (a x) (M x) (N x) k (p x) (i x) (j x)) :=
  ((hi.mod (he k)).iteRat (hj.mod (he k))
    (((hM k).atIndex hp).get (hi.div (he k)) (hj.div (he k))) (.const 0)).add
    (((hN k).atIndex (computes_varCode k ha hd hp (hi.div (he k)) (hj.div (he k)))).get
      (hi.mod (he k)) (hj.mod (he k)))

theorem computes_joinTriple (hd : ComputesDims D) (he : ComputesDims E) (ha : ComputesNat a)
    (hM : ComputesTriple M) (hN : ComputesTriple N) :
    ComputesTriple (fun x => joinTriple (D x) (E x) (a x) (M x) (N x)) :=
  fun k => computes_joinEntry k hd.weaken.weaken.weaken he.weaken.weaken.weaken
    ha.weaken.weaken.weaken hM.weaken.weaken.weaken hN.weaken.weaken.weaken
    (proj _).natLength (proj _).natLength (proj _).natLength

end Complexity

noncomputable section
variable (r c a : ℕ) (d e : TensorDims) (B : Table) (A M N : Triple)

/-- Rename a substitution on the contiguous variable range by its
corresponding class, original variable, row and column. -/
def expandPoint (a : ℕ) (d : TensorDims) {e : TensorDims}
    (P : PC.Point (Fin (varSize a d)) e) : PC.Point (PC.ExpandedVar (Fin a) d) e :=
  fun k p => P k ((varEquiv a d).symm p)

theorem tablePoint_join :
    tablePoint a (d * e) (joinTriple d e a M N) =
      PC.joinPoint (tablePoint a d M) (expandPoint a d (tablePoint (varSize a d) e N)) := by
  funext k l
  ext i j
  simp only [tablePoint,joinTriple,toMatrix,Matrix.of_apply,PC.joinPoint,expandPoint,
    varEquiv_tag,← Fin.val_inj]
  rfl

def inflatedSystem : PC.System (Fin (r*tensorSize d)) (Fin (c*tensorSize d))
    (Fin (varSize a d)) :=
  tableSystem _ _ _ (tensorTable d a B A M) (inflateCoeff d a A)

theorem inflatedSystem_base :
    (inflatedSystem r c a d B A M).base =
      ((tableSystem r c a B A).inflate (tablePoint a d M)).base.submatrix
        (tensorRows r d) (tensorRows c d) :=
  tensorTable_eq _ _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem inflateCoeff_eq (k : Fin 3) (p : Fin (varSize a d))
    (i : Fin (r*tensorSize d)) (j : Fin (c*tensorSize d)) :
    inflateCoeff d a A k p i j =
      ((tableSystem r c a B A).inflate (tablePoint a d M)).coeff k (varEquiv a d p)
        (tensorRows r d i) (tensorRows c d j) := by
  change (if ∀ l ∈ univ.erase k, tensorDigit d i.modNat.val l = tensorDigit d j.modNat.val l then
      ∑ h ∈ range a, if p.val = varCode a d k h (tensorDigit d i.modNat.val k)
        (tensorDigit d j.modNat.val k) then A k h i.divNat.val j.divNat.val else 0 else 0) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [tensorDigit_eq,Fin.val_inj,mem_erase,mem_univ,and_true,PC.System.inflate,
    Matrix.of_apply,tensorRows_apply,varEquiv_eq_tag,tableSystem,toMatrix]

theorem inflatedSystem_coeff (k : Fin 3) (p : Fin (varSize a d)) :
    (inflatedSystem r c a d B A M).coeff k p =
      (((tableSystem r c a B A).inflate (tablePoint a d M)).coeff k (varEquiv a d p)).submatrix
        (tensorRows r d) (tensorRows c d) := by
  ext i j
  exact inflateCoeff_eq r c a d B A M k p i j

theorem inflatedSystem_eval (P : PC.Point (Fin (varSize a d)) e) :
    (inflatedSystem r c a d B A M).eval P =
      (((tableSystem r c a B A).inflate (tablePoint a d M)).eval (expandPoint a d P)).submatrix
        ((tensorRows r d).prodCongr (Equiv.refl (Block.TensorIndex e)))
        ((tensorRows c d).prodCongr (Equiv.refl (Block.TensorIndex e))) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [PC.System.eval,of_apply,submatrix_apply,Equiv.prodCongr_apply,Equiv.refl_apply,
    inflatedSystem_base,inflatedSystem_coeff]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← Equiv.sum_comp (varEquiv a d)]
  simp only [expandPoint,Equiv.symm_apply_apply,Prod.map,Equiv.refl_apply]

theorem inflatedSystem_rank (P : PC.Point (Fin (varSize a d)) e) :
    ((inflatedSystem r c a d B A M).eval P).rank =
      ((tableSystem r c a B A).eval (PC.joinPoint (tablePoint a d M) (expandPoint a d P))).rank := by
  rw [inflatedSystem_eval,Matrix.rank_submatrix,PC.System.inflate_rank]

theorem tensorScore_inflate :
    tensorScore (r*tensorSize d) (c*tensorSize d) (varSize a d) e
        (tensorTable d a B A M) (inflateCoeff d a A) N =
      tensorScore r c a (d * e) B A (joinTriple d e a M N) := by
  rw [tensorScore_tablePoint,tensorScore_tablePoint,tablePoint_join]
  exact inflatedSystem_rank r c a d e B A M _

theorem inflatedSystem_pcRank :
    (inflatedSystem r c a d B A M).pcRank =
      (tableSystem r c a B A).pcRank * tensorSize d := by
  conv_rhs => rw [show tensorSize d = Block.volume d from tensorSize_card d,
    ← (tableSystem r c a B A).pcRank_inflate (tablePoint a d M)]
  let S := inflatedSystem r c a d B A M
  let T := (tableSystem r c a B A).inflate (tablePoint a d M)
  have eq (e : TensorDims) (P : PC.Point (Fin (varSize a d)) e) :
      (S.eval P).rank = (T.eval (expandPoint a d P)).rank := by
    unfold S T
    rw [inflatedSystem_eval,Matrix.rank_submatrix]
  apply le_antisymm
  · apply S.pcRank_le.mpr
    intro e P
    rw [eq]
    exact ((T.pcRank_le (r := T.pcRank)).mp le_rfl) _ _
  apply T.pcRank_le.mpr
  intro e Q
  let P : PC.Point (Fin (varSize a d)) e := fun k p => Q k (varEquiv a d p)
  have h : expandPoint a d P = Q := by
    funext k p
    simp only [expandPoint,P,Equiv.apply_symm_apply]
  rw [← h,← eq]
  exact ((S.pcRank_le (r := S.pcRank)).mp le_rfl) _ _

theorem inflatedSystem_base_rank :
    (inflatedSystem r c a d B A M).base.rank = tensorScore r c a d B A M := by
  rw [inflatedSystem_base,Matrix.rank_submatrix,tensorScore_tablePoint]
  rfl

theorem inflatedSystem_supported {J : Finset (Fin 3)} (h : (tableSystem r c a B A).Supported J) :
    (inflatedSystem r c a d B A M).Supported J := by
  intro k hk p
  rw [inflatedSystem_coeff]
  ext i j
  simp [PC.System.inflate,h k hk]

theorem inflatedSystem_gain_iff {n : ℕ} (pos : ∀ k, 0 < d k)
    (rk : tensorScore r c a d B A M = n * tensorSize d) :
    n < (tableSystem r c a B A).pcRank ↔
      (inflatedSystem r c a d B A M).base.rank < (inflatedSystem r c a d B A M).pcRank := by
  rw [inflatedSystem_base_rank,inflatedSystem_pcRank,rk]
  have hp : 0 < tensorSize d := by
    rw [tensorSize_eq]
    exact Finset.prod_pos (fun k _ => pos k)
  exact (Nat.mul_lt_mul_right hp).symm

theorem tensorSize_mul : tensorSize (d * e) = tensorSize d * tensorSize e := by
  simp only [tensorSize_eq,Pi.mul_apply,Finset.prod_mul_distrib]

theorem ComputesDims.mul {m : ℕ} {D E : Args m → TensorDims}
    (hd : ComputesDims D) (he : ComputesDims E) :
    ComputesDims (fun x => D x * E x) :=
  fun k => (hd k).mul (he k)

end
end Rigidity.E3.Poly
