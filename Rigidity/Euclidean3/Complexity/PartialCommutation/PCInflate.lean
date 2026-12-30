import Rigidity.Euclidean3.Complexity.PartialCommutation.PCCommon
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}

/-! Expand each variable at a matrix point and split its entries into
fresh variables of the same class. -/

abbrev ExpandedVar (α : Type) (d : Fin 3 → ℕ) :=
  Σ k : Fin 3, α × Fin (d k) × Fin (d k)

def tag (k : Fin 3) (i : α) (x y : Fin (d k)) : ExpandedVar α d := ⟨k,i,x,y⟩

variable {e : Fin 3 → ℕ}

def pack (u : Block.TensorIndex d) (x : Block.TensorIndex e) :
    Block.TensorIndex (d * e) := fun k => finProdFinEquiv (u k,x k)

def packEquiv (ι : Type) (d e : Fin 3 → ℕ) :
    (ι × Block.TensorIndex d) × Block.TensorIndex e ≃ ι × Block.TensorIndex (d * e) where
  toFun a := (a.1.1,pack a.1.2 a.2)
  invFun a := ((a.1,fun k => (finProdFinEquiv.symm (a.2 k : Fin (d k * e k))).1),
    fun k => (finProdFinEquiv.symm (a.2 k : Fin (d k * e k))).2)
  left_inv := by intro a; simp [pack]
  right_inv := by
    intro a
    refine Prod.ext rfl ?_
    funext k
    exact finProdFinEquiv.apply_symm_apply (a.2 k : Fin (d k * e k))

def joinPoint (M : Point α d) (N : Point (ExpandedVar α d) e) : Point α (d * e) :=
  fun k i => Matrix.of fun a b =>
    let x := finProdFinEquiv.symm (a : Fin (d k * e k))
    let y := finProdFinEquiv.symm (b : Fin (d k * e k))
    (if x.2 = y.2 then M k i x.1 y.1 else 0) + N k (tag k i x.1 y.1) x.2 y.2

def System.inflate (S : System ι κ α) (M : Point α d) :
    System (ι × Block.TensorIndex d) (κ × Block.TensorIndex d) (ExpandedVar α d) where
  base := S.eval M
  coeff k p := Matrix.of fun a b =>
    if ∀ l, l ≠ k → a.2 l = b.2 l then
      ∑ i, if p = tag k i (a.2 k) (b.2 k) then S.coeff k i a.1 b.1 else 0
    else 0

lemma volume_product (d e : Fin 3 → ℕ) :
    Block.volume (d * e) = Block.volume d * Block.volume e := by
  simp only [Block.volume_eq,Pi.mul_apply,prod_mul_distrib]


lemma pack_eq {u v : Block.TensorIndex d} {x y : Block.TensorIndex e} :
    pack u x = pack v y ↔ u = v ∧ x = y := by
  constructor
  · intro h
    have t (k : Fin 3) : (u k,x k) = (v k,y k) :=
      finProdFinEquiv.injective (congrFun h k)
    exact ⟨funext fun k => congrArg Prod.fst (t k),funext fun k => congrArg Prod.snd (t k)⟩
  rintro ⟨rfl,rfl⟩
  rfl

omit [Fintype α] in
lemma joinPoint_surjective (M : Point α d) :
    Surjective (joinPoint (e := e) M) := by
  intro P
  let f := fun (k : Fin 3) (i : α) (a b : Fin (d k)) =>
    Matrix.of fun (x y : Fin (e k)) => P k i (finProdFinEquiv (a,x)) (finProdFinEquiv (b,y)) -
      if x = y then M k i a b else 0
  let N : Point (ExpandedVar α d) e := fun k p =>
    if h : p.1 = k then h ▸ f p.1 p.2.1 p.2.2.1 p.2.2.2 else 0
  refine ⟨N,?_⟩
  funext k i
  ext a b
  obtain ⟨⟨a,x⟩,rfl⟩ := finProdFinEquiv.surjective (a : Fin (d k * e k))
  obtain ⟨⟨b,y⟩,rfl⟩ := finProdFinEquiv.surjective (b : Fin (d k * e k))
  simp only [joinPoint,of_apply,Equiv.symm_apply_apply]
  simp [N,tag,f]


lemma pack_off (k : Fin 3) (u v : Block.TensorIndex d) (x y : Block.TensorIndex e) :
    (∀ l, l ≠ k → pack u x l = pack v y l) ↔
      (∀ l, l ≠ k → u l = v l) ∧ (∀ l, l ≠ k → x l = y l) := by
  have h (l : Fin 3) : pack u x l = pack v y l ↔ u l = v l ∧ x l = y l :=
    finProdFinEquiv.injective.eq_iff.trans (iff_of_eq (Prod.mk.injEq _ _ _ _))
  simp only [h,forall_and]

omit [Fintype α] in
lemma embed_join (M : Point α d) (N : Point (ExpandedVar α d) e) (k : Fin 3) (i : α)
    (u v : Block.TensorIndex d) (x y : Block.TensorIndex e) :
    Block.embed (d := d * e) k (joinPoint M N k i) (pack u x) (pack v y) =
      (if x = y then Block.embed (d := d) k (M k i) u v else 0) +
      if ∀ l, l ≠ k → u l = v l then
        Block.embed (d := e) k (N k (tag k i (u k) (v k))) x y else 0 := by
  simp only [Block.embed,of_apply,pack_off]
  by_cases hu : ∀ l, l ≠ k → u l = v l
  · by_cases hx : ∀ l, l ≠ k → x l = y l
    · have eq : x = y ↔ x k = y k := by
        refine ⟨fun h => congrFun h k,fun h => funext fun l => ?_⟩
        by_cases t : l = k
        · rwa [t]
        exact hx l t
      simp only [if_pos (And.intro hu hx),if_pos hu,if_pos hx,pack,joinPoint,of_apply,Equiv.symm_apply_apply,eq]
    have ne : x ≠ y := fun eq => hx fun l _ => congrFun eq l
    simp [hx,ne]
  simp [hu]

omit [Fintype ι] [Fintype κ] in
lemma inflate_sum (S : System ι κ α) (M : Point α d) (N : Point (ExpandedVar α d) e)
    (k : Fin 3) (a : ι) (b : κ) (u v : Block.TensorIndex d) (x y : Block.TensorIndex e) :
    (∑ p, (S.inflate M).coeff k p (a,u) (b,v) * Block.embed (d := e) k (N k p) x y) =
      ∑ i, S.coeff k i a b * (if ∀ l, l ≠ k → u l = v l then
        Block.embed (d := e) k (N k (tag k i (u k) (v k))) x y else 0) := by
  by_cases hu : ∀ l, l ≠ k → u l = v l
  · simp only [System.inflate,of_apply,if_pos hu,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  simp [System.inflate,hu]


omit [Fintype ι] [Fintype κ] in
theorem System.inflate_eval (S : System ι κ α) (M : Point α d)
    (N : Point (ExpandedVar α d) e) :
    (S.inflate M).eval N =
      (S.eval (joinPoint M N)).submatrix (packEquiv ι d e) (packEquiv κ d e) := by
  ext ⟨⟨a,u⟩,x⟩ ⟨⟨b,v⟩,y⟩
  simp only [System.eval,of_apply,submatrix_apply,packEquiv,Equiv.coe_fn_mk,
    inflate_sum,pack_eq,embed_join,mul_add,sum_add_distrib]
  change (if x = y then S.eval M (a,u) (b,v) else 0) + _ = _
  by_cases h : x = y
  · simp [h,System.eval,add_assoc]
  simp [h]

omit [Fintype ι] in
theorem System.inflate_rank (S : System ι κ α) (M : Point α d)
    (N : Point (ExpandedVar α d) e) :
    ((S.inflate M).eval N).rank = (S.eval (joinPoint M N)).rank := by
  rw [S.inflate_eval,Matrix.rank_submatrix]


/-- An arbitrary shift of the new variables preserves the normalized
rank, up to the multiplicity of the expansion. -/
theorem System.pcRank_inflate (S : System ι κ α) (M : Point α d) :
    (S.inflate M).pcRank = S.pcRank * Block.volume d := by
  apply le_antisymm
  · rw [System.pcRank_le]
    intro e N
    rw [S.inflate_rank,mul_assoc,← volume_product]
    exact (S.pcRank_le (r := S.pcRank)).mp le_rfl _ _
  obtain ⟨x,g,_,eq⟩ := pcRank_attained S
  have hd (k) : x.sizes k ∣ (d * x.sizes) k := dvd_mul_left _ _
  have hp := pcRank_pad S x.data g.pos hd eq
  obtain ⟨N,hN⟩ := joinPoint_surjective (e := x.sizes) M (padPoint _ _ x.data : Point α (d * x.sizes))
  have hi := ((S.inflate M).pcRank_le (r := (S.inflate M).pcRank)).mp le_rfl _ N
  rw [S.inflate_rank,hN,hp,volume_product,← mul_assoc] at hi
  exact Nat.le_of_mul_le_mul_right hi (volume_pos g.pos)

/-- Improvement over an exact witness is equivalent to a gap between
the rank of the constant part and the tensor rank of the expansion. -/
theorem System.gain_iff (S : System ι κ α) (M : Point α d) (pos : ∀ k, 0 < d k)
    (eq : (S.eval M).rank = r * Block.volume d) :
    r < S.pcRank ↔ (S.inflate M).base.rank < (S.inflate M).pcRank := by
  rw [S.pcRank_inflate,show (S.inflate M).base = S.eval M from rfl,eq]
  exact (Nat.mul_lt_mul_right (volume_pos pos)).symm

end Rigidity.E3.PC
