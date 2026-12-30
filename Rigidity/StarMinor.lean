import Rigidity.Mixing
set_option maxRecDepth 4000
open Matrix
noncomputable section
namespace Rigidity.Star
variable {R : Type} [CommRing R]
abbrev Direction (R : Type) := Fin 5 → Fin 3 → R
abbrev Row (R : Type) := Fin 5 → R

def col (g : Direction R) (k : Fin 3) : Row R := fun i => g i k

def mat (g : Direction R) (a b : Row R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of ![a,b,col g 0,col g 1,col g 2]

def form (g : Direction R) (a b : Row R) := (mat g a b).det

omit [CommRing R] in
lemma upd (g : Direction R) (a b c : Row R) :
    (mat g a b).updateRow 0 c = mat g c b := by
  ext i j
  fin_cases i <;> simp [mat,Matrix.updateRow,Function.update]

lemma add (g : Direction R) (a b c : Row R) :
    form g (a+b) c = form g a c + form g b c := by
  simpa only [upd,form] using det_updateRow_add (mat g a c) 0 a b

lemma scale (g : Direction R) (a b : Row R) (r : R) :
    form g (r • a) b = r * form g a b := by
  simpa only [upd,form] using det_updateRow_smul (mat g a b) 0 r a

lemma alt (g : Direction R) (a : Row R) : form g a a = 0 :=
  det_zero_of_row_eq (M := mat g a a) (show (0 : Fin 5) ≠ 1 by decide) rfl

lemma swap (g : Direction R) (a b : Row R) : form g b a = -form g a b := by
  have eq : (mat g a b).submatrix (Equiv.swap 0 1) id = mat g b a := by
    ext i j
    fin_cases i <;> rfl
  unfold form
  rw [← eq,det_permute,Equiv.Perm.sign_swap (by decide)]
  simp

lemma addR (g : Direction R) (a b c : Row R) :
    form g c (a+b) = form g c a + form g c b := by
  rw [swap,add,swap g c a,swap g c b]
  abel

lemma scaleR (g : Direction R) (a b : Row R) (r : R) :
    form g a (r • b) = r * form g a b := by
  rw [swap,scale,swap g b a]; ring

lemma kernel (g : Direction R) (k : Fin 3) (b : Row R) : form g (col g k) b = 0 := by
  fin_cases k
  · exact det_zero_of_row_eq (M := mat g (col g 0) b) (show (0:Fin 5) ≠ 2 by decide) rfl
  · exact det_zero_of_row_eq (M := mat g (col g 1) b) (show (0:Fin 5) ≠ 3 by decide) rfl
  · exact det_zero_of_row_eq (M := mat g (col g 2) b) (show (0:Fin 5) ≠ 4 by decide) rfl

def block (g : Direction R) (i : Fin 5) (k : Fin 3) : Row R :=
  g i k • (Pi.single i 1 : Row R)

def minor (g : Direction R) (i j : Fin 5) (k l : Fin 3) := form g (block g i k) (block g j l)

lemma repeated (g : Direction R) (i : Fin 5) (k l : Fin 3) :
    minor g i i k l = 0 := by
  unfold minor block
  rw [scale,scaleR,alt,mul_zero,mul_zero]

def diagRow (g : Direction R) (k : Fin 3) :=
  block g 1 k + block g 2 k + block g 3 k + block g 4 k

lemma decomp (g : Direction R) (k : Fin 3) :
    col g k = block g 0 k + diagRow g k := by
  funext i
  fin_cases i <;> simp [col,diagRow,block,Pi.single_apply]

lemma diagonal_zero (g : Direction R) (k l : Fin 3) :
    form g (diagRow g k) (diagRow g l) = 0 := by
  have a := kernel g k (diagRow g l)
  have b := kernel g l (block g 0 k)
  rw [decomp,add] at a
  rw [decomp,add,swap g (block g 0 k) (diagRow g l),← minor,repeated,zero_add,neg_eq_zero] at b
  rwa [b,zero_add] at a

lemma reverse (g : Direction R) (i j : Fin 5) (k l : Fin 3) :
    minor g j i k l = -minor g i j l k := swap _ _ _

lemma diagonal_relation (g : Direction R) (k l : Fin 3) :
    minor g 1 2 k l - minor g 1 2 l k +
    (minor g 1 3 k l - minor g 1 3 l k) +
    (minor g 1 4 k l - minor g 1 4 l k) +
    (minor g 2 3 k l - minor g 2 3 l k) +
    (minor g 2 4 k l - minor g 2 4 l k) +
    (minor g 3 4 k l - minor g 3 4 l k) = 0 := by
  have h := diagonal_zero g k l
  have toMinor (i j : Fin 5) : form g (block g i k) (block g j l) = minor g i j k l := rfl
  simp only [diagRow,add,addR,toMinor,repeated] at h
  rw [reverse g 1 2 k l,reverse g 1 3 k l,reverse g 1 4 k l,
    reverse g 2 3 k l,reverse g 2 4 k l,reverse g 3 4 k l] at h
  linear_combination (norm := abel) h
end Rigidity.Star
