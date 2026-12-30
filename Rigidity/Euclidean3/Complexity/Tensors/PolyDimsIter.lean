import Rigidity.Euclidean3.Complexity.Tensors.PolyDims

/-! Encoding and bounded iteration of the three dimensions. Their
evolution depends on the initial dimensions and the pencil dimensions
alone, and every intermediate encoding fits the initial length bound. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ} {D : Args m → TensorDims} {s n : Args m → ℕ} {w : Args m → Word}

def encodeDims (d : TensorDims) : Word :=
  joinWords (unary (d 0)) (joinWords (unary (d 1)) (unary (d 2)))

def decodeDims (u : Word) : TensorDims :=
  ![(leftWord u).length,(leftWord (rightWord u)).length,(rightWord (rightWord u)).length]

@[simp] theorem decode_encodeDims (d : TensorDims) : decodeDims (encodeDims d) = d := by
  funext k
  fin_cases k <;> simp [encodeDims,decodeDims]

theorem encodeDims_length (d : TensorDims) :
    (encodeDims d).length = d 0 + 1 + (d 0 + (d 1 + 1 + (d 1 + d 2))) := by
  simp only [encodeDims,join_length,unary_length]

theorem encodeDims_mono {d e : TensorDims} (h : d ≤ e) :
    (encodeDims d).length ≤ (encodeDims e).length := by
  rw [encodeDims_length,encodeDims_length]
  have h0 : d 0 ≤ e 0 := h 0
  have h1 : d 1 ≤ e 1 := h 1
  have h2 : d 2 ≤ e 2 := h 2
  omega

theorem ComputesDims.bits (hD : ComputesDims D) :
    Computes (fun x => encodeDims (D x)) :=
  (hD 0).bits.joinWords ((hD 1).bits.joinWords (hD 2).bits)

theorem Computes.decodeDims (hw : Computes w) :
    ComputesDims (fun x => Poly.decodeDims (w x)) := by
  intro k
  fin_cases k
  · exact hw.leftWord.natLength
  · exact hw.rightWord.leftWord.natLength
  · exact hw.rightWord.rightWord.natLength

theorem iter_stepSizes_le (s i : ℕ) (d : TensorDims) : (stepSizes s)^[i] d ≤ d := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (stepSizes_le _ _).trans ih

theorem iter_stepDown_sizes {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    (S : PC.System ι κ α) (x : PC.Input α) (i : ℕ) :
    ((PC.stepDown S)^[i] x).sizes =
      (stepSizes (Fintype.card ι + Fintype.card κ))^[i] x.sizes := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (stepSizes _),stepDown_sizes,ih]

theorem ComputesDims.iterStepSizes (hD : ComputesDims D) (hs : ComputesNat s) (hn : ComputesNat n) :
    ComputesDims (fun x => (Poly.stepSizes (s x))^[n x] (D x)) := by
  obtain ⟨p,hp⟩ := hD.bits.length
  let F (x : Args m) (i : ℕ) := encodeDims ((Poly.stepSizes (s x))^[i] (D x))
  have update := ((proj (Fin.succ (0 : Fin (m+1)))).decodeDims.stepSizes hs.weaken.weaken).bits
  have iter := hn.bits.recIndex F hD.bits update p
    (fun x i _ => (encodeDims_mono (iter_stepSizes_le (s x) i (D x))).trans (hp x))
    (by
      intro x i _
      simp only [F,Fin.tail_cons,Fin.cons_succ,Fin.cons_zero,decode_encodeDims,
        Function.iterate_succ_apply'])
  simpa only [F,unary_length,decode_encodeDims] using iter.decodeDims

end Rigidity.E3.Poly
