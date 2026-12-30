import Rigidity.Euclidean3.Complexity.Programs.PolyTables
import Rigidity.Euclidean3.Complexity.Programs.PolyParam
import Rigidity.Euclidean3.Complexity.Programs.PolySearch
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


def trial (d : ℕ) (M : Tables) (x : Bool → ℕ) (z : ℕ) : Tables :=
  fun l => paramEntry (M l) d (x true) (x false) (z : ℚ)

def trialScore (r c a d : ℕ) (B : Table) (A M : Tables) (x : Bool → ℕ) (z : ℕ) : ℕ :=
  tableScore r c a d B A (trial d M x z)

def selectTables (r c a d : ℕ) (B : Table) (A M : Tables) : Tables :=
  let q := PC.search3 (trialScore r c a d B A M) (d*(c*d)) (PC.thirdBound d c)
  trial d M q.1 q.2

section
variable {a d : ℕ} {B : Table} {A M : Tables}
    (B₀ : Matrix (Fin r) (Fin c) ℚ) (A₀ : Fin a → Matrix (Fin r) (Fin c) ℚ)
    (M₀ : Fin a → Matrix (Fin d) (Fin d) ℚ)

theorem selectTables_eq
    (b : ∀ (i : Fin r) (j : Fin c), B i j = B₀ i j)
    (hA : ∀ (l : Fin a) (i : Fin r) (j : Fin c), A l i j = A₀ l i j)
    (hM : ∀ (l : Fin a) (i j : Fin d), M l i j = M₀ l i j)
    (l : Fin a) (i j : Fin d) :
    selectTables r c a d B A M l i j = PC.rationalSelect B₀ A₀ M₀ l i j := by
  have eq : trialScore r c a d B A M = PC.rankScore B₀ A₀ M₀ := by
    funext x z
    exact tableScore_eq B₀ A₀ (PC.paramCandidate M₀ x (z : ℚ)) b hA
      (fun s => paramEntry_eq (M s) M₀ x _ s (hM s))
  unfold selectTables PC.rationalSelect
  rw [eq,Fintype.card_fin]
  exact paramEntry_eq _ _ _ _ _ (hM l) i j

end

variable {B : Args m → Table} {A M : Args m → Tables}
  {r' c' d a : Args m → ℕ}

theorem ComputesTables.trial {t f z : Args m → ℕ}
    (hm : ComputesTables M) (hd : ComputesNat d) (ht : ComputesNat t)
    (hf : ComputesNat f) (hz : ComputesNat z) :
    ComputesTables (fun x l => paramEntry (M x l) (d x) (t x) (f x) (z x : ℚ)) :=
  ComputesTable.paramTable hm hd.weaken ht.weaken hf.weaken hz.ratCast.weaken

theorem computes_selectTables (hr : ComputesNat r') (hw : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesNat d)
    (hb : ComputesTable B) (hc : ComputesTables A) (hm : ComputesTables M) :
    ComputesTables (fun x => selectTables (r' x) (c' x) (a x) (d x) (B x) (A x) (M x)) := by
  have m₁ := hd.mul (hw.mul hd)
  have m₂ : ComputesNat (fun x => PC.thirdBound (d x) (c' x)) :=
    (hd.mul (hd.add (hd.add (((ComputesNat.const 2).mul hd).mul hd)))).mul (hw.mul hd)
  obtain ⟨pair,last⟩ := m₁.search3 m₂
    (fun x => trialScore (r' x) (c' x) (a x) (d x) (B x) (A x) (M x))
    (computes_tableScore hr.weaken.weaken.weaken hw.weaken.weaken.weaken
      ha.weaken.weaken.weaken hd.weaken.weaken.weaken hb.weaken.weaken.weaken
      hc.weaken.weaken.weaken
      (hm.weaken.weaken.weaken.trial hd.weaken.weaken.weaken
        (proj (Fin.succ 0)).natLength (proj 0).natLength (proj (Fin.succ (Fin.succ 0))).natLength))
  exact hm.trial hd (pair true) (pair false) last

end Rigidity.E3.Poly
