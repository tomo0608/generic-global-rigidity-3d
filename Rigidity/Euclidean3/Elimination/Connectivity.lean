module

public import Rigidity.Euclidean3.Geometry.Anchors

@[expose] public section

/-! Hendrickson connectivity in R³ by reflection across an augmented
separator. The argument allows extra inactive labels. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V S : Finset (Fin n)} {p : Config n 3} {x y : Fin n}

lemma reflect_triple (hp : AlgebraicGeneric p) (sz : S.card = 3) (out : x ∉ S) :
    ∃ b : Point 3, p x ≠ b ∧ ∀ i ∈ S, sq (p i) (p x) = sq (p i) b := by
  let e := (equivFinOfCardEq sz).symm
  let f : Fin 3 → Fin n := fun i => (e i).val
  have unit := frame_unit hp x f (fun _ _ h => e.injective (Subtype.ext h))
    (fun i eq => out (eq ▸ (e i).property : x ∈ S))
  obtain ⟨u,hu⟩ := mulVec_surjective_iff_isUnit.mpr unit (fun _ => 1)
  have un : u ≠ 0 := by
    rintro rfl
    rw [mulVec_zero] at hu
    exact zero_ne_one (congrFun hu 0)
  have h (i) (hi : i ∈ S) : (p i - p x) ⬝ᵥ u = 1 := by
    obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    have a : f k = i := congrArg Subtype.val hk
    rw [← a]
    exact congrFun hu k
  let t := 2 / (u ⬝ᵥ u)
  have nz : u ⬝ᵥ u ≠ 0 := fun z => un (Four.dot_self_zero z)
  have ht : t * (u ⬝ᵥ u) = 2 := div_mul_cancel₀ _ nz
  refine ⟨p x + t • u,?_,?_⟩
  · intro eq
    have z : t • u = 0 := add_left_cancel ((eq.symm).trans (add_zero _).symm)
    exact smul_ne_zero (div_ne_zero (by norm_num) nz) un z
  intro i hi
  have form : sq (p i) (p x + t • u) - sq (p i) (p x) =
      t * (t * (u ⬝ᵥ u) - 2 * ((p i - p x) ⬝ᵥ u)) := by
    simp only [sq,measure_sq,dotProduct,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [ht,h i hi] at form
  linarith

theorem GGR.connected (hg : GGR G V) (size : 5 ≤ V.card) : Conn G V 4 := by
  refine ⟨size,?_⟩
  intro S sub small x hx y hy
  by_contra no
  have ne : x ≠ y := by rintro rfl; exact no (.refl _)
  obtain ⟨xv,xs⟩ := mem_sdiff.mp hx
  obtain ⟨yv,ys⟩ := mem_sdiff.mp hy
  have ss : S ⊆ (V.erase x).erase y := by
    intro i hi
    exact mem_erase.mpr ⟨fun eq => ys (eq ▸ hi),mem_erase.mpr ⟨fun eq => xs (eq ▸ hi),sub hi⟩⟩
  have nn : 3 ≤ ((V.erase x).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,yv⟩),card_erase_of_mem xv]
    omega
  obtain ⟨T,st,ts,sz⟩ := exists_subsuperset_card_eq ss (by omega : S.card ≤ 3) nn
  have xt : x ∉ T := fun h => (mem_erase.mp (mem_erase.mp (ts h)).2).1 rfl
  have yt : y ∉ T := fun h => (mem_erase.mp (ts h)).1 rfl
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨b,bne,bis⟩ := reflect_triple hp sz xt
  let A (i) := i ∈ V \ S ∧ Via G (V \ S) x i
  let q : Config n 3 := fun i => if A i then mirror (p x) b (p i) else p i
  have fix (i) (hi : i ∈ V) (out : ¬ A i) (path : Via G (V \ S) x i) :
      mirror (p x) b (p i) = p i := by
    have mem : i ∈ S := by_contra fun ns => out ⟨mem_sdiff.mpr ⟨hi,ns⟩,path⟩
    exact mirror_fix _ _ _ (bis _ (st mem))
  have eqv : Equivalent (restrict G V) 2 p q := by
    rintro i j ⟨hi,hj,adj⟩
    change sq (p i) (p j) = sq (q i) (q j)
    by_cases ai : A i <;> by_cases aj : A j <;> simp only [q,ai,aj,↓reduceIte]
    · exact (mirror_sq _ _ _ _).symm
    · have h := fix j hj aj (.join ai.1 ai.2 (.edge adj))
      exact (mirror_sq _ _ _ _).symm.trans (congrArg (sq (mirror (p x) b (p i))) h)
    · have h := fix i hi ai (.join aj.1 aj.2 (.edge adj.symm))
      exact (mirror_sq _ _ _ _).symm.trans (congrArg (fun w => sq w (mirror (p x) b (p j))) h)
  have eq := hg p hp q eqv y yv x xv
  have ax : A x := ⟨hx,.refl _⟩
  have ay : ¬ A y := fun h => no h.2
  change sq (p y) (p x) = sq (q y) (q x) at eq
  simp only [q,ax,ay,↓reduceIte,mirror_hit] at eq
  apply bne
  apply anchors hp (show 4 ≤ (insert y T).card by rw [card_insert_of_notMem yt,sz])
  intro i hi
  rw [sq_symm,sq_symm b]
  rcases mem_insert.mp hi with rfl | mem
  · exact eq
  exact bis i mem

end Rigidity.E3
