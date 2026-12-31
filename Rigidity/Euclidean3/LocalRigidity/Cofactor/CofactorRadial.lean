module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorWidth

@[expose] public section

/-! Up to three spokes are independent, even in ambient sets of
order below five. We complete the row matrix with constant rows. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {N S T : Finset (Fin n)} {p : Config n 2}
  {v : Fin n} {M : Submodule ℝ (Config n 3)}

lemma prescribe (hp : AlgebraicGeneric p) (no : v ∉ T) (small : T.card ≤ 3)
    (y : T → ℝ) : ∃ x : Point 3, ∀ i : T, cofactorRow (p v - p i) ⬝ᵥ x = y i := by
  let e : T ↪ Fin 3 := (equivFin T).toEmbedding.trans (Fin.castLEEmb small)
  let g : Fin 3 → Option T := Function.extend e some (fun _ => none)
  let z : Fin 3 → Point 2 := ![![1,0],![1,1],![0,1]]
  let c : Matrix (Fin 3) (Fin 3) (Four.Poly n 2) := !![1,0,0;1,1,1;0,0,1]
  let A : Matrix (Fin 3) (Fin 3) (Four.Poly n 2) :=
    .of fun i j => (g i).elim (c i j) (fun b => symbol v b.val j)
  let q : Config n 2 := fun i => if h : i ∈ T then z (e ⟨i,h⟩) else 0
  have rel (i : Fin 3) (b : T) (h : g i = some b) : e b = i := by
    by_cases f : ∃ t, e t = i
    · obtain ⟨t,rfl⟩ := f
      have k : g (e t) = some t := e.injective.extend_apply _ _ _
      rw [k] at h
      exact congrArg e (Option.some.inj h).symm
    have k : g i = none := Function.extend_apply' _ _ _ f
    rw [k] at h
    contradiction
  have a : A.map (Four.evaluate q) = c.map (Four.evaluate q) := by
    ext i j
    simp only [A,Matrix.map_apply,of_apply]
    cases h : g i with
    | none => rfl
    | some b =>
      have qb : q b = z i := by simp [q,b.property,rel i b h]
      have qv : q v = 0 := by simp [q,no]
      simp only [Option.elim_some,symbol_eval,qb,qv]
      fin_cases i <;> fin_cases j <;> norm_num [z,c,cofactorRow]
  have unit : IsUnit (A.map (Four.evaluate p)) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
      ← RingHom.mapMatrix_apply,← RingHom.map_det,Four.eval_ne hp]
    intro k
    have b := congrArg Matrix.det a
    have det : c.det = 1 := by
      rw [Matrix.det_fin_three]
      change (1:Four.Poly n 2)*1*1 - 1*1*0 - 0*1*1 + 0*1*0 + 0*1*0 - 0*1*0 = 1
      ring
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,k,map_zero,
      ← RingHom.mapMatrix_apply,← RingHom.map_det,det,map_one] at b
    exact zero_ne_one b
  obtain ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr unit (Function.extend e y 0)
  refine ⟨x,fun i => ?_⟩
  have h : g (e i) = some i := e.injective.extend_apply _ _ _
  have h' : Function.extend e y 0 (e i) = y i := e.injective.extend_apply _ _ _
  have eq := congrFun hx (e i)
  rw [h'] at eq
  change (A.map (Four.evaluate p)) (e i) ⬝ᵥ x = y i at eq
  have row : (A.map (Four.evaluate p)) (e i) = cofactorRow (p v - p i) := by
    funext j
    simp [A,h,symbol_eval]
  rwa [row] at eq

lemma radial (hp : AlgebraicGeneric p) (no : v ∉ N)
    (free : ∀ x : Point 3, (fun i => if i = v then x else 0) ∈ M) :
    min 3 N.card ≤ finrank ℝ (M.map (incident N v p)) := by
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (min_le_right 3 N.card)
  let P : M.map (incident N v p) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun u i => u.val ⟨i,sub i.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have surj : Function.Surjective P := by
    intro y
    obtain ⟨x,f⟩ := prescribe hp (fun h => no (sub h)) (card.le.trans (min_le_left _ _)) y
    let u : Config n 3 := fun i => if i = v then x else 0
    refine ⟨⟨_,u,free x,rfl⟩,?_⟩
    funext i
    change rate p u v i = y i
    have ne : i.val ≠ v := fun h => no (h ▸ sub i.property)
    simpa [rate,u,ne] using f i
  have h := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_pi,Fintype.card_coe,card] at h
  omega

lemma rise (no : v ∉ S) :
    cofactorRank (pairs S) + min 3 S.card ≤ cofactorRank (pairs (insert v S)) := by
  obtain ⟨p,hp⟩ := generic n
  have free (x : Point 3) : (fun i => if i = v then x else 0) ∈ flex p (pairs S) := by
    apply mem_clique.mpr
    intro i hi j hj
    simp [rate,show i ≠ v from fun h => no (h ▸ hi),show j ≠ v from fun h => no (h ▸ hj)]
  have l := radial hp no free
  have sub : flex p (pairs (insert v S)) ≤
      flex p (pairs S) ⊓ LinearMap.ker (incident S v p) := by
    intro u m
    have h := mem_clique.mp m
    exact ⟨mem_clique.mpr (fun _ hi _ hj => h _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj)),
      LinearMap.mem_ker.mpr (funext fun i => h v (mem_insert_self _ _) _ (mem_insert_of_mem i.property))⟩
  have a := Submodule.finrank_mono sub
  have b := map_null (flex p (pairs S)) (incident S v p)
  have c := rank_null hp (pairs S)
  have d := rank_null hp (pairs (insert v S))
  omega

lemma clique_full (big : 3 ≤ S.card) : cofactorRank (pairs S) + 6 = 3 * S.card := by
  refine le_antisymm (clique_upper big) ?_
  suffices h : (S.card = 2 → 1 ≤ cofactorRank (pairs S)) ∧
      3 * S.card ≤ cofactorRank (pairs S) + 6 from h.2
  clear big
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v T no ih =>
    have a := rise no
    rw [card_insert_of_notMem no]
    constructor <;> omega

end Rigidity.E3.Cofactor
