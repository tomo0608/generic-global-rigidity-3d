import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPivot
import Mathlib.Data.List.NodupEquivFin

/-! The selection loop takes a rank oracle and records its queries and
answers. The two parts of the output permutation enumerate the chosen
indices and their complement in the order supplied by the lists. -/
open Finset
namespace Rigidity.E3.PC.PivotSearch
variable {ι : Type} [DecidableEq ι]

abbrev Trace (ι : Type) := List (Finset ι × ℕ)

/-- Compare the rank of one proposed extension to the size of the
independent set already accepted. No other rank test is needed. -/
def scan (score : Finset ι → ℕ) (T : Finset ι) : List ι → Finset ι × Trace ι
  | [] => (T,[])
  | i :: l =>
    let U := insert i T
    let s := score U
    let rest := scan score (if T.card < s then U else T) l
    (rest.1,(U,s) :: rest.2)

lemma scan_length (score : Finset ι → ℕ) (T : Finset ι) (l : List ι) :
    (scan score T l).2.length = l.length := by
  induction l generalizing T with
  | nil => rfl
  | cons i l ih => simp [scan,ih]

lemma scan_scores (score : Finset ι → ℕ) (T : Finset ι) (l : List ι) :
    ∀ q ∈ (scan score T l).2, q.2 = score q.1 := by
  induction l generalizing T with
  | nil => simp [scan]
  | cons i l ih =>
    intro q h
    rw [scan] at h
    rcases List.mem_cons.mp h with rfl|t
    · rfl
    exact ih _ _ t

/-- An explicit enumeration of a predicate by filtering the input
list. The inverse uses the index of an element in the filtered list. -/
def ordered (l : List ι) (all : ∀ i, i ∈ l) (p : ι → Prop) [DecidablePred p]
    [Fintype {i // p i}] {n : ℕ} (size : Fintype.card {i // p i} = n) :
    Fin n ≃ {i // p i} :=
  let a := l.dedup.filter (fun i => decide (p i))
  let nd : a.Nodup := (List.nodup_dedup _).filter _
  let e := (List.Nodup.getEquiv a nd).trans
    (Equiv.subtypeEquivRight (show ∀ i, i ∈ a ↔ p i from fun i => by simp [a,all]))
  let eq : a.length = n := by
    have h := Fintype.card_congr e
    rw [Fintype.card_fin,size] at h
    exact h
  (finCongr eq.symm).trans e

variable [Fintype ι]

def leadingOrder (l : List ι) (all : ∀ i, i ∈ l) (T : Finset ι)
    {n : ℕ} (size : T.card = n) : Fin n ≃ T :=
  ordered l all (fun i => i ∈ T) ((Fintype.card_coe T).trans size)

def complete (l : List ι) (all : ∀ i, i ∈ l) (T : Finset ι)
    {n : ℕ} (size : T.card = n) : Fin n ⊕ Fin (Fintype.card ι - n) ≃ ι :=
  let e := leadingOrder l all T size
  let f := ordered l all (fun i => i ∉ T)
    (show Fintype.card {i // i ∉ T} = Fintype.card ι - n by
      rw [Fintype.card_subtype_compl (fun i => i ∈ T),Fintype.card_coe,size])
  (Equiv.sumCongr e f).trans (Equiv.sumCompl (fun i => i ∈ T))

lemma complete_inl (l : List ι) (all : ∀ i, i ∈ l) (T : Finset ι)
    {n : ℕ} (size : T.card = n) (i : Fin n) :
    complete l all T size (.inl i) = (leadingOrder l all T size i).val := rfl

lemma dedup_length (l : List ι) (all : ∀ i, i ∈ l) : l.dedup.length = Fintype.card ι := by
  have h := Fintype.card_congr
    (List.Nodup.getEquivOfForallMemList l.dedup (List.nodup_dedup _)
      (fun i => List.mem_dedup.mpr (all i)))
  rwa [Fintype.card_fin] at h

end Rigidity.E3.PC.PivotSearch
