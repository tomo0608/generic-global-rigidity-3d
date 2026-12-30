import Rigidity.Euclidean3.Complexity.PartialCommutation.PCGraph
import Rigidity.Euclidean3.Complexity.Programs.PolyWords

/-! Fixed-width representation for the ternary coefficients of a padded
pencil. Rows and columns use the two lexicographically ordered rectangles
of the index sum. The innermost loops run over the coordinate and vertex. -/
open Finset
namespace Rigidity.E3.Poly
variable {m n : ℕ}

def unary (n : ℕ) : Word := List.replicate n true

def header (n : ℕ) : Word := unary n ++ [false]

def pairOrder (n m : ℕ) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun i => (List.finRange m).map (fun j => (i,j))

def ixOrder (n : ℕ) : List (E3.Block.Ix n) :=
  (pairOrder n n).map Sum.inl ++ (pairOrder n 3).map Sum.inr

def encodeCoeff (z : ℤ) : Word := [decide (z = -1),decide (z = 1)]

def encodePencil (B : E3.Block.Pencil n) : Word :=
  header n ++ (ixOrder n).flatMap fun a => (ixOrder n).flatMap fun b =>
    (List.finRange 3).flatMap fun k => (List.finRange n).flatMap fun i =>
      encodeCoeff (B a b k i)

def Ternary (B : E3.Block.Pencil n) : Prop :=
  ∀ a b k i, B a b k i = -1 ∨ B a b k i = 0 ∨ B a b k i = 1

theorem pencil_ternary (F : Pairs n) : Ternary (E3.Block.pencil F) := E3.Block.coefficients F

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

@[simp] theorem header_length (n : ℕ) : (header n).length = n+1 := by simp [header]

theorem chunk_length {α β : Type} (l : List α) (f : α → List β) {s : ℕ}
    (h : ∀ a, (f a).length = s) : (l.flatMap f).length = l.length * s := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.length_append,h,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

@[simp] theorem pairOrder_length (n m : ℕ) : (pairOrder n m).length = n*m := by
  unfold pairOrder
  rw [chunk_length _ _ (s := m) (by simp),List.length_finRange]

@[simp] theorem ixOrder_length (n : ℕ) : (ixOrder n).length = n*n + 3*n := by
  simp [ixOrder,mul_comm]

theorem mem_ixOrder (a : E3.Block.Ix n) : a ∈ ixOrder n := by
  have mem {l : ℕ} (p : Fin n × Fin l) : p ∈ pairOrder n l := by
    exact List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr
      ⟨p.2,List.mem_finRange _,rfl⟩⟩
  cases a with
  | inl p => exact List.mem_append_left _ (List.mem_map.mpr ⟨p,mem p,rfl⟩)
  | inr p => exact List.mem_append_right _ (List.mem_map.mpr ⟨p,mem p,rfl⟩)

@[simp] theorem encodeCoeff_length (z : ℤ) : (encodeCoeff z).length = 2 := rfl

theorem encodePencil_length (B : E3.Block.Pencil n) :
    (encodePencil B).length = n+1 + (n*n+3*n)*(n*n+3*n)*3*n*2 := by
  unfold encodePencil
  simp only [List.length_append,header_length]
  rw [chunk_length (s := (n*n+3*n)*(3*(n*2))) _ _ (by
    intro a
    rw [chunk_length (s := 3*(n*2)) _ _ (by
      intro b
      rw [chunk_length (s := n*2) _ _ (by
        intro k
        rw [chunk_length (s := 2) _ _ (by simp),List.length_finRange]),List.length_finRange]),
      ixOrder_length]),ixOrder_length]
  ring

theorem chunks_inj {α : Type} {l : List α} {f g : α → Word}
    (eq : l.flatMap f = l.flatMap g) (same : ∀ a, (f a).length = (g a).length)
    {a : α} (ha : a ∈ l) : f a = g a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatMap_cons,List.flatMap_cons] at eq
    obtain ⟨e,q⟩ := List.append_inj eq (same b)
    rcases List.mem_cons.mp ha with rfl|h
    · exact e
    exact ih q h

lemma chunks_length_eq {α : Type} (l : List α) (f g : α → Word)
    (same : ∀ a, (f a).length = (g a).length) : (l.flatMap f).length = (l.flatMap g).length := by
  induction l <;> simp_all

theorem encodePencil_injective {B D : E3.Block.Pencil n} (hb : Ternary B) (hd : Ternary D)
    (h : encodePencil B = encodePencil D) : B = D := by
  funext a b k i
  have e := List.append_inj_right h rfl
  have ea := chunks_inj e (by
    intro a
    apply chunks_length_eq
    intro b
    apply chunks_length_eq
    intro k
    apply chunks_length_eq
    simp) (mem_ixOrder a)
  have eb := chunks_inj ea (by
    intro b
    apply chunks_length_eq
    intro k
    apply chunks_length_eq
    simp) (mem_ixOrder b)
  have ek := chunks_inj eb (by intro k; apply chunks_length_eq; simp) (List.mem_finRange k)
  have ei := chunks_inj ek (by simp) (List.mem_finRange i)
  rcases hb a b k i with u|u|u <;> rcases hd a b k i with v|v|v <;>
    simp [u,v,encodeCoeff] at ei ⊢

end Rigidity.E3.Poly
