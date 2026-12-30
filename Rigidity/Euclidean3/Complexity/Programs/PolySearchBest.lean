import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicGrid
import Rigidity.Euclidean3.Complexity.Pencils.PolyRank

/-! A unary score oracle gives a uniform exhaustive search up to and
including a unary bound. The accumulator retains both the winning index
and its score. Only a strict improvement changes either field. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

namespace ComputesNat
variable {f g : Args m → ℕ}

theorem bits (hf : ComputesNat f) : Computes (fun x => unary (f x)) := hf

theorem length (hf : ComputesNat f) :
    ∃ p : Polynomial ℕ, ∀ x, f x ≤ p.eval (size x) := by
  simpa only [unary_length] using hf.bits.length

theorem congr (hf : ComputesNat f) (h : ∀ x, f x = g x) : ComputesNat g := funext h ▸ hf

theorem comp {n : ℕ} {f : Args n → ℕ} {g : Fin n → Args m → Word}
    (hf : ComputesNat f) (hg : ∀ i, Computes (g i)) :
    ComputesNat (fun x => f (fun i => g i x)) := hf.bits.comp hg

theorem cons {n : ℕ} {F : Args (n+1) → ℕ} {x : Args m → Args n}
    (h : ComputesNat F) (hf : ComputesNat f) (hx : ∀ i, Computes (fun z => x z i)) :
    ComputesNat (fun z => F (Fin.cons (unary (f z)) (x z))) :=
  h.bits.cons hf.bits hx

theorem atIndex {p : Args m → ℕ → ℕ}
    (h : ComputesNat (fun z : Args (m+1) => p (Fin.tail z) (z 0).length))
    (hf : ComputesNat f) : ComputesNat (fun x => p x (f x)) := by
  apply (h.cons hf (x := fun x => x) (fun i => proj i)).congr
  intro x
  simp only [Fin.tail_cons,Fin.cons_zero,unary_length]

end ComputesNat

def scored (p : ℕ × ℕ) : Word := joinWords (unary p.1) (unary p.2)

lemma scored_length (p : ℕ × ℕ) : (scored p).length = p.1 + 1 + (p.1 + p.2) := by
  simp [scored]

namespace ComputesNat
variable {n : Args m → ℕ}

theorem bestThroughPair (hn : ComputesNat n) (score : Args m → ℕ → ℕ)
    (h : ComputesNat (fun z : Args (m+1) => score (Fin.tail z) (z 0).length)) :
    Computes (fun x => scored (PC.bestThrough (score x) (n x))) := by
  obtain ⟨p,hp⟩ := hn.length
  obtain ⟨q,hq⟩ := h.length
  let F := fun x i => scored (PC.bestThrough (score x) i)
  have base := h.atIndex (p := score) (ComputesNat.const 0)
  have init : Computes (fun x => F x 0) := (Poly.const []).joinWords base.bits
  let orig := fun z : Args (m+2) => Fin.tail (Fin.tail z)
  have idx := (proj (0 : Fin (m+2))).natLength.add (ComputesNat.const 1)
  have next := h.cons idx (x := orig) (fun i => proj i.succ.succ)
  have prev := proj (Fin.succ (0 : Fin (m+1)))
  have step := prev.rightWord.natLength.ifLt next (idx.bits.joinWords next.bits) prev
  let b := p+1+(p+q.comp (p+X))
  have iter := hn.bits.recIndex F init step b
  simp only [unary_length] at iter
  refine iter ?_ ?_
  · intro x i le
    let a := PC.bestThrough (score x) i
    have il : a.1 ≤ p.eval (size x) :=
      (PC.bestThrough_spec (score x) i).1.trans (le.trans (hp x))
    have sl : a.2 ≤ q.eval (p.eval (size x) + size x) := by
      have hk := hq (Fin.cons (unary a.1) x)
      simp only [Fin.tail_cons,Fin.cons_zero,unary_length,size_cons] at hk
      have e : a.2 = score x a.1 := (PC.bestThrough_spec (score x) i).2.1
      exact e.le.trans (hk.trans (mono q (Nat.add_le_add_right il _)))
    change (scored a).length ≤ _
    simp only [scored_length,b,eval_add,eval_one,eval_comp,eval_X]
    omega
  intro x i _
  simp only [Fin.tail_cons,Fin.cons_zero,Fin.cons_succ,orig,unary_length,List.length_replicate,
    F,scored,right_join,PC.bestThrough]
  split <;> rfl

theorem bestThrough (hn : ComputesNat n) (score : Args m → ℕ → ℕ)
    (h : ComputesNat (fun z : Args (m+1) => score (Fin.tail z) (z 0).length)) :
    ComputesNat (fun x => (PC.bestThrough (score x) (n x)).1) :=
  (hn.bestThroughPair score h).leftWord.congr (fun _ => left_join _ _)

theorem bestThroughScore (hn : ComputesNat n) (score : Args m → ℕ → ℕ)
    (h : ComputesNat (fun z : Args (m+1) => score (Fin.tail z) (z 0).length)) :
    ComputesNat (fun x => (PC.bestThrough (score x) (n x)).2) :=
  (hn.bestThroughPair score h).rightWord.congr (fun _ => right_join _ _)

end ComputesNat

end Rigidity.E3.Poly
