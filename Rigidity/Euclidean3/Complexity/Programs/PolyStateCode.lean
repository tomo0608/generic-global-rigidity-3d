import Rigidity.Euclidean3.Complexity.Tensors.PolyDimsIter
import Rigidity.Euclidean3.Complexity.Tensors.PolyTriple

/-! The rank loop carries a unary level, three independently varying
dimensions and a family of tables for each of them. Only the entries
inside the current dimensions are part of the serialization. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

@[ext] structure State where
  level : ℕ
  dims : TensorDims
  data : Triple

def encodeState (a : ℕ) (x : State) : Word :=
  joinWords (unary x.level) (joinWords (encodeDims x.dims) (encodeTriple a x.dims x.data))

def decodeState (w : Word) : State :=
  let d := decodeDims (leftWord (rightWord w))
  ⟨(leftWord w).length,d,decodeTriple d (rightWord (rightWord w))⟩

def cutState (a : ℕ) (x : State) : State :=
  ⟨x.level,x.dims,cutTriple a x.dims x.data⟩

@[simp] theorem cutState_level (a : ℕ) (x : State) : (cutState a x).level = x.level := rfl
@[simp] theorem cutState_dims (a : ℕ) (x : State) : (cutState a x).dims = x.dims := rfl

theorem decodeState_encode (a : ℕ) (x : State) :
    decodeState (encodeState a x) =
      ⟨x.level,x.dims,decodeTriple x.dims (encodeTriple a x.dims x.data)⟩ := by
  simp only [decodeState,encodeState,left_join,right_join,unary_length,decode_encodeDims]

@[simp] theorem cut_decodeState_encode (a : ℕ) (x : State) :
    cutState a (decodeState (encodeState a x)) = cutState a x := by
  rw [decodeState_encode]
  simp only [cutState,cut_decodeTriple_encode]

@[simp] theorem encodeState_cut (a : ℕ) (x : State) :
    encodeState a (cutState a x) = encodeState a x := by
  simp only [encodeState,cutState,encodeTriple_cut]

theorem encodeState_eq_iff (a : ℕ) (x y : State) :
    encodeState a x = encodeState a y ↔ cutState a x = cutState a y := by
  constructor
  · intro h
    simpa only [cut_decodeState_encode] using congrArg (fun w => cutState a (decodeState w)) h
  intro h
  simpa only [encodeState_cut] using congrArg (encodeState a) h

@[simp] theorem cutState_idem (a : ℕ) (x : State) : cutState a (cutState a x) = cutState a x :=
  (encodeState_eq_iff _ _ _).mp (encodeState_cut _ _)

theorem State.cut_data {x : State} {a l i j : ℕ} (k : Fin 3)
    (hl : l < a) (hi : i < x.dims k) (hj : j < x.dims k) :
    (cutState a x).data k l i j = x.data k l i j := if_pos ⟨hl,hi,hj⟩

def ComputesState (F : Args m → State) : Prop :=
  ComputesNat (fun x => (F x).level) ∧ ComputesDims (fun x => (F x).dims) ∧
    ComputesTriple (fun x => (F x).data)

variable {F G : Args m → State} {w : Args m → Word} {a : Args m → ℕ}

namespace ComputesState

theorem level (h : ComputesState F) : ComputesNat (fun x => (F x).level) := h.1
theorem dims (h : ComputesState F) : ComputesDims (fun x => (F x).dims) := h.2.1
theorem data (h : ComputesState F) : ComputesTriple (fun x => (F x).data) := h.2.2

theorem congr (h : ComputesState F) (eq : ∀ x, F x = G x) : ComputesState G := funext eq ▸ h

theorem bits (h : ComputesState F) (ha : ComputesNat a) :
    Computes (fun x => encodeState (a x) (F x)) :=
  h.level.bits.joinWords (h.dims.bits.joinWords (h.data.bits ha h.dims))

theorem cut (h : ComputesState F) (ha : ComputesNat a) :
    ComputesState (fun x => cutState (a x) (F x)) :=
  ⟨h.level,h.dims,h.data.cut ha h.dims⟩

theorem weaken (h : ComputesState F) :
    ComputesState (fun z : Args (m+1) => F (Fin.tail z)) :=
  ⟨h.level.weaken,h.dims.weaken,h.data.weaken⟩

end ComputesState

theorem Computes.decodeState (hw : Computes w) : ComputesState (fun x => Poly.decodeState (w x)) :=
  ⟨hw.leftWord.natLength,hw.rightWord.leftWord.decodeDims,
    hw.rightWord.rightWord.decodeTriple hw.rightWord.leftWord.decodeDims⟩

end Rigidity.E3.Poly
