import Rigidity.Euclidean3.Complexity.Pencils.PolyPowerBase
import Rigidity.Euclidean3.Complexity.Matrices.PolyWordMatrix
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


open Finset Matrix

def powerBlock (q a : ℕ) (B : Table) (A : Triple) (t u v : ℕ) (x : State) : Table :=
  let d := tensorSize x.dims
  let C := matrixPower (q*d) t (tensorTable x.dims a B A x.data)
  fun i j => C (i+d*u) (j+d*v)

def blockSum (d : ℕ) (P : Table) : ℚ :=
  ∑ i ∈ range d, ∑ j ∈ range d, P i j * P i j

def hitScore (q a : ℕ) (B : Table) (A : Triple) (t u v : ℕ) (x : State) : ℕ :=
  if blockSum (tensorSize x.dims) (powerBlock q a B A t u v x) = 0 then 0 else 1

theorem powerBlock_eq (q a : ℕ) (B : Table) (A : Triple) (t : ℕ) (u v : Fin q)
    (x : State) (i j : Fin (tensorSize x.dims)) :
    powerBlock q a B A t u v x i j =
      (((tableSystem q q a B A).eval (tablePoint a x.dims x.data))^t)
        (u,tensorEquiv x.dims i) (v,tensorEquiv x.dims j) := by
  let S := tableSystem q q a B A
  let M := tablePoint a x.dims x.data
  let E := tensorRows q x.dims
  let U := toMatrix (q*tensorSize x.dims) (q*tensorSize x.dims) (tensorTable x.dims a B A x.data)
  have base : U = (S.eval M).submatrix E E :=
    tensorTable_eq S M (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have eq : U^t = ((S.eval M)^t).submatrix E E := by
    induction t with
    | zero => rw [pow_zero,pow_zero,submatrix_one_equiv]
    | succ n ih => rw [pow_succ,pow_succ,ih,base,submatrix_mul_equiv]
  have f (w : Fin q) (l : Fin (tensorSize x.dims)) :
      E (finProdFinEquiv (w,l)) = (w,tensorEquiv x.dims l) := by simp [E,tensorRows]
  change matrixPower (q*tensorSize x.dims) t (tensorTable x.dims a B A x.data)
    (finProdFinEquiv (u,i)).val (finProdFinEquiv (v,j)).val = _
  rw [matrixPower_apply]
  change (U^t) _ _ = _
  rw [eq,submatrix_apply,f,f]

theorem blockSum_zero (d : ℕ) (P : Table) :
    blockSum d P = 0 ↔ ∀ i j : Fin d, P i j = 0 := by
  unfold blockSum
  simp only [← Fin.sum_univ_eq_sum_range]
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => mul_self_nonneg _))]
  simp only [mem_univ,forall_const,sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _),
    mul_eq_zero,or_self]

theorem hitScore_pos (q a : ℕ) (B : Table) (A : Triple) (t : ℕ) (u v : Fin q) (x : State) :
    0 < hitScore q a B A t u v x ↔ TableHit q a B A t u v x := by
  have iff : 0 < hitScore q a B A t u v x ↔
      ∃ i j : Fin (tensorSize x.dims), powerBlock q a B A t u v x i j ≠ 0 := by
    simp only [hitScore,blockSum_zero]
    split
    · next h => simp [h]
    next h =>
      push_neg at h
      exact iff_of_true (by decide) h
  rw [iff]
  simp only [powerBlock_eq]
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨u,v,rfl,rfl,_,_,h⟩
  rintro ⟨i,j,hi,hj,s,z,h⟩
  have ei := Fin.ext hi
  have ej := Fin.ext hj
  subst i j
  exact ⟨(tensorEquiv x.dims).symm s,(tensorEquiv x.dims).symm z,by simpa using h⟩


variable {q a t i j d : Args m → ℕ} {B : Args m → Table} {A : Args m → Triple} {X : Args m → State}

theorem computes_powerBlock (hq : ComputesNat q) (ha : ComputesNat a)
    (hb : ComputesTable B) (hA : ComputesTriple A) (ht : ComputesNat t)
    (hi : ComputesNat i) (hj : ComputesNat j) (hx : ComputesState X) :
    ComputesTable (fun z => powerBlock (q z) (a z) (B z) (A z) (t z) (i z) (j z) (X z)) := by
  have hd := hx.dims.size
  have h := computes_matrixPower (hq.mul hd) ht (computes_tensor ha hx.dims hb hA hx.data)
  exact h.weaken.weaken.get ((proj (Fin.succ 0)).natLength.add (hd.mul hi).weaken.weaken)
    ((proj 0).natLength.add (hd.mul hj).weaken.weaken)

theorem computes_blockSum (hd : ComputesNat d) (hb : ComputesTable B) :
    ComputesRat (fun z => blockSum (d z) (B z)) := by
  unfold blockSum
  apply ComputesRat.sumNat hd
  apply ComputesRat.sumNat hd.weaken
  exact ComputesRat.mul hb hb

theorem computes_hitScore (hq : ComputesNat q) (ha : ComputesNat a)
    (hb : ComputesTable B) (hA : ComputesTriple A) (ht : ComputesNat t)
    (hi : ComputesNat i) (hj : ComputesNat j) (hx : ComputesState X) :
    ComputesNat (fun z => hitScore (q z) (a z) (B z) (A z) (t z) (i z) (j z) (X z)) := by
  have h := computes_blockSum hx.dims.size (computes_powerBlock hq ha hb hA ht hi hj hx)
  apply (h.ifEq (.const 0) (const (unary 0)) (const (unary 1))).congr
  intro z
  simp only [hitScore,apply_ite unary]

end Rigidity.E3.Poly
