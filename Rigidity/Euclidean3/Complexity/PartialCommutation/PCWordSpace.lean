import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordHistory
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


variable [DecidableEq ι] (S : System ι ι α) (k : Fin 3) (M : Point α d) (t : ℕ) (a : ι)
  {U V : Finset (List α)}

def System.historyRows (W : Finset (List α)) :
    Matrix (W × Block.TensorIndex d) ((Fin (t+1) × ι) × Block.TensorIndex d) ℚ :=
  Matrix.of fun w => S.history k M t a w.1.val w.2

def System.wordSpace (W : Finset (List α)) :=
  Submodule.span ℚ (Set.range (S.historyRows k M t a W).row)

lemma System.history_mem {w : List α} (hw : w ∈ U) (u : Block.TensorIndex d) :
    S.history k M t a w u ∈ S.wordSpace k M t a U :=
  Submodule.subset_span ⟨(⟨w,hw⟩,u),rfl⟩

lemma System.space_le (h : ∀ w ∈ U, ∀ u, S.history k M t a w u ∈ S.wordSpace k M t a V) :
    S.wordSpace k M t a U ≤ S.wordSpace k M t a V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨w,m⟩,u⟩,rfl⟩
  exact h w m u

lemma System.wordSpace_mono (h : U ⊆ V) :
    S.wordSpace k M t a U ≤ S.wordSpace k M t a V :=
  S.space_le k M t a (fun _ m => S.history_mem k M t a (h m))

def extensions (W : Finset (List α)) : Finset (List α) :=
  insert [] ((univ ×ˢ W).image fun p : α × List α => p.1 :: p.2)

lemma extensions_cons (i : α) (w : List α) :
    i :: w ∈ extensions U ↔ w ∈ U := by simp [extensions]

lemma extensions_card (W : Finset (List α)) :
    (extensions W).card ≤ 1 + Fintype.card α * W.card := by
  apply (card_insert_le _ _).trans
  rw [add_comm]
  exact Nat.add_le_add_left ((card_image_le).trans_eq (by rw [card_product,card_univ])) 1

def shortWords (α : Type) [Fintype α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => extensions (shortWords α n)

lemma mem_shortWords (w : List α) (n : ℕ) : w ∈ shortWords α n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [shortWords]
  | succ n ih =>
    cases w with
    | nil => simp [shortWords,extensions]
    | cons i w => rw [shortWords,extensions_cons,ih]; simp

lemma System.cons_mem {w : List α} {u : Block.TensorIndex d}
    (m : S.history k M t a w u ∈ S.wordSpace k M t a U) (i : α) :
    S.history k M t a (i :: w) u ∈ S.wordSpace k M t a (extensions U) := by
  let f := extendVec (t := t) ((S.erase k).eval M) (S.letter k d i)
  have le : S.wordSpace k M t a U ≤ (S.wordSpace k M t a (extensions U)).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨v,hv⟩,x⟩,rfl⟩
    change f (S.history k M t a v x) ∈ S.wordSpace k M t a (extensions U)
    rw [show f = extendVec (t := t) _ _ from rfl,← S.history_cons]
    exact S.history_mem k M t a ((extensions_cons i v).mpr hv) x
  rw [S.history_cons]
  exact le m

end Rigidity.E3.PC
