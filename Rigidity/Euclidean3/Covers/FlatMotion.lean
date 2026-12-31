module

public import Rigidity.Euclidean3.Covers.CoverLiftRank
public import Rigidity.Euclidean3.Geometry.Jets

@[expose] public section

/-! The simplicial-vertex argument for Euclidean flats. Differentiate a
pinned infinitesimal motion in three directions at the vertex. The resulting
columns lie in the space of incident rates. If this space has dimension at
most four, they are proportional after pinning three neighbours. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Flat
open Star
variable {n : ℕ} {G : Graph n} {V W T : Finset (Fin n)} {v : Fin n}
  {p u : Config n 3}

/-- Every edge of a cyclic flat will be covered by a five-clique. -/
def Rich (G : Graph n) (V : Finset (Fin n)) :=
  ∀ i ∈ V, ∀ j ∈ V, G.Adj i j →
    ∃ X ⊆ V, X.card = 5 ∧ Clique G X ∧ i ∈ X ∧ j ∈ X

lemma Rich.at_vertex (ri : Rich G V) (hv : v ∈ V) {i} (hi : i ∈ nbr G V v) :
    ∃ T ⊆ nbr G V v, T.card = 4 ∧ Clique G T ∧ i ∈ T := by
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨X,xs,sz,cl,xv,xi⟩ := ri _ hv _ a b
  refine ⟨X.erase v,?_,by rw [card_erase_of_mem xv,sz],
    fun i m j k => cl i (mem_erase.mp m).2 j (mem_erase.mp k).2,mem_erase.mpr ⟨b.ne.symm,xi⟩⟩
  intro j h
  obtain ⟨ne,k⟩ := mem_erase.mp h
  exact mem_filter.mpr ⟨xs k,cl _ xv _ k ne.symm⟩

lemma orthogonal (hp : AlgebraicGeneric p) (away : v ∉ T) (sz : 3 ≤ T.card)
    {z : Point 3} (h : ∀ i ∈ T, (p i - p v) ⬝ᵥ z = 0) : z = 0 := by
  obtain ⟨U,us,un⟩ := exists_subset_card_eq sz
  let e := (equivFinOfCardEq un).symm
  let f : Fin 3 → Fin n := fun i => (e i).val
  have mem (i) : f i ∈ T := us (e i).property
  apply mulVec_injective_of_isUnit (frame_unit hp v f (fun _ _ a => e.injective (Subtype.ext a))
    (fun i a => away (a ▸ mem i)))
  rw [mulVec_zero]
  exact funext fun i => h _ (mem i)

lemma pin (hp : AlgebraicGeneric p) (hv : v ∈ V) (fix : FixedAt G V p u)
    (sub : T ⊆ nbr G V v) (sz : T.card = 3) (cl : Clique G T) :
    ∃ w, FixedAt G V p w ∧ w v = 0 ∧ (∀ i ∈ T, w i = 0) ∧
      ∀ i j, vel p w i j = vel p u i j := by
  let e := (equivFinOfCardEq sz).symm
  let f : Fin 3 → Fin n := fun i => (e i).val
  have mem (i) : f i ∈ T := (e i).property
  have out : v ∉ T := fun m => (mem_erase.mp (nbr_subset (sub m))).1 rfl
  have unit := frame_unit hp v f (fun _ _ a => e.injective (Subtype.ext a)) (fun i a => out (a ▸ mem i))
  choose z hz using fun k : Fin 3 =>
    mulVec_surjective_iff_isUnit.mpr unit (fun i => (u (f i) - u v) k)
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j => z k j
  have fit (i) (h : i ∈ T) : A *ᵥ (p i - p v) = u i - u v := by
    obtain ⟨j,jh⟩ := e.surjective ⟨i,h⟩
    have eq : f j = i := congrArg Subtype.val jh
    rw [← eq]
    funext k
    change z k ⬝ᵥ (p (f j) - p v) = _
    rw [dotProduct_comm]
    exact congrFun (hz k) j
  have zero (i) (h : i ∈ T) : (p i - p v) ⬝ᵥ (u i - u v) = 0 :=
    fix i (mem_filter.mp (sub h)).1 v hv (mem_filter.mp (sub h)).2.symm
  have skew (i) (hi : i ∈ T) (j) (hj : j ∈ T) :
      (p i - p v) ⬝ᵥ A *ᵥ (p j - p v) + (p j - p v) ⬝ᵥ A *ᵥ (p i - p v) = 0 := by
    rw [fit _ hi,fit _ hj]
    have d : vel p u i j = 0 := by
      by_cases eq : i = j
      · simp [vel,eq]
      exact fix i (mem_filter.mp (sub hi)).1 j (mem_filter.mp (sub hj)).1 (cl i hi j hj eq)
    have h₁ := zero i hi
    have h₂ := zero j hj
    simp only [vel,sub_dotProduct,dotProduct_sub] at d h₁ h₂ ⊢
    linarith
  have symm (x y : Point 3) :
      x ⬝ᵥ (A *ᵥ y + Aᵀ *ᵥ y) = x ⬝ᵥ A *ᵥ y + y ⬝ᵥ A *ᵥ x := by
    rw [dotProduct_add,dotProduct_comm x (Aᵀ *ᵥ y),mulVec_transpose,← dotProduct_mulVec]
  have sk (x : Point 3) : A *ᵥ x + Aᵀ *ᵥ x = 0 := by
    have zT (j) (hj : j ∈ T) : A *ᵥ (p j - p v) + Aᵀ *ᵥ (p j - p v) = 0 :=
      orthogonal hp out sz.ge (fun i hi => (symm _ _).trans (skew i hi j hj))
    apply orthogonal hp out sz.ge
    intro i hi
    rw [symm,add_comm,← symm,zT i hi,dotProduct_zero]
  have diag (x : Point 3) : x ⬝ᵥ A *ᵥ x = 0 := by
    have h := symm x x
    rw [sk,dotProduct_zero] at h
    linarith
  let w : Config n 3 := fun i => u i - u v - A *ᵥ (p i - p v)
  have same (i j) : vel p w i j = vel p u i j := by
    have k : w i - w j = u i - u j - A *ᵥ (p i - p j) := by
      simp only [w,mulVec_sub]
      abel
    rw [vel,k,dotProduct_sub,diag,sub_zero,vel]
  exact ⟨w,fun i hi j hj h => (same i j).trans (fix i hi j hj h),by simp [w],
    fun i hi => sub_eq_zero.mpr (fit i hi).symm,same⟩

lemma velocity_column (hp : AlgebraicGeneric p) (hv : v ∈ V) (fix : FixedAt G V p u)
    (uv : u v = 0) (k : Fin 3) :
    (fun i : nbr G V v => u i k) ∈ space G V v p := by
  obtain ⟨K,D,w,_,a,b,_⟩ := vertex_jet hp u v k 0
  have der (i) (hi : i ∈ V) (j) (hj : j ∈ V) (adj : G.Adj i j) :
      vel p w i j + ((if i = v then Pi.single k 1 else (0 : Point 3)) -
        (if j = v then Pi.single k 1 else 0)) ⬝ᵥ (u i - u j) = 0 := by
    have d := ((a i).sub (a j)).dot ((b i).sub (b j))
    rw [show (p i - p j) ⬝ᵥ (u i - u j) = 0 from fix i hi j hj adj] at d
    exact d.unique ⟨0,rfl,by simp⟩
  have fw : FixedAt G (V.erase v) p w := by
    intro i hi j hj adj
    simpa [(mem_erase.mp hi).1,(mem_erase.mp hj).1] using
      der i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 adj
  refine ⟨⟨w,mem_row_ker.mpr fw⟩,?_⟩
  funext i
  obtain ⟨iv,adj⟩ := mem_filter.mp i.property
  change vel p w i v = u i k
  have d := der i iv v hv adj.symm
  simp [adj.ne.symm,uv,single_dotProduct] at d
  linarith

lemma space_bound (hp : AlgebraicGeneric p) (hv : v ∈ V) :
    Module.finrank ℝ (space G V v p) + rank G (V.erase v) ≤ rank G V := by
  rw [rank_at_generic hp,rank_at_generic hp]
  apply relative_bound
  · exact fun _ m => mem_row_ker.mpr fun _ i _ j a =>
      mem_row_ker.mp m _ (mem_erase.mp i).2 _ (mem_erase.mp j).2 a
  intro u m
  rw [LinearMap.mem_ker]
  exact funext fun i => mem_row_ker.mp m _ (mem_filter.mp i.property).1 _ hv
    (mem_filter.mp i.property).2.symm

lemma pinned_vanish (hp : AlgebraicGeneric p) (hv : v ∈ V) (ri : Rich G V)
    (low : rank G V ≤ rank G (V.erase v) + 4)
    (fix : FixedAt G V p u) (uv : u v = 0) (sub : T ⊆ nbr G V v)
    (sz : T.card = 3) (pinT : ∀ i ∈ T, u i = 0) :
    ∀ i ∈ nbr G V v, u i = 0 := by
  let W := nbr G V v
  let R := radial W v p
  let S := LinearMap.range R
  let col (k : Fin 3) := fun i : W => u i k
  have out : v ∉ W := fun h => (mem_erase.mp (nbr_subset h)).1 rfl
  have no : v ∉ T := fun h => out (sub h)
  have inj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun z m => orthogonal hp no sz.ge fun i h => congrFun m ⟨i,sub h⟩
  have dim : Module.finrank ℝ S = 3 := by
    rw [show S = LinearMap.range R from rfl,LinearMap.finrank_range_of_inj inj]
    simp [Point]
  have vanish (x : W → ℝ) (m : x ∈ S) (z : ∀ i : W, i.val ∈ T → x i = 0) : x = 0 := by
    obtain ⟨r,rfl⟩ := m
    have r0 : r = 0 := orthogonal hp no sz.ge (fun i h => z ⟨i,sub h⟩ h)
    rw [r0,map_zero]
  intro a ha
  by_contra nz
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nz
  have ck : col k ⟨a,ha⟩ ≠ 0 := hk
  have miss : col k ∉ S := fun m => ck (congrFun (vanish _ m
    (fun i h => by simp [col,pinT i h])) ⟨a,ha⟩)
  have inc : S ≤ space G V v p := contains hp (fun _ _ _ => rfl) hv
  have d := space_bound (G := G) hp hv
  have gen := codim_one S (space G V v p) inc (by rw [dim]; exact Nat.le_of_add_le_add_right (by rw [Nat.add_comm (3+1)]; exact d.trans low)) (velocity_column hp hv fix uv k) miss
  choose t ht using fun j => gen _ (velocity_column hp hv fix uv j)
  have form (i) (hi : i ∈ W) : u i = col k ⟨i,hi⟩ • t := by
    funext j
    have z : col j - t j • col k = 0 :=
      vanish _ (ht j) (fun x hx => by simp [col,pinT x hx])
    have e := congrFun z ⟨i,hi⟩
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_eq_zero] at e
    exact e.trans (mul_comm _ _)
  have zero (i) (hi : i ∈ W) (m : col k ⟨i,hi⟩ ≠ 0) : (p i - p v) ⬝ᵥ t = 0 := by
    obtain ⟨iv,adj⟩ := mem_filter.mp hi
    have k := fix _ iv _ hv adj.symm
    rw [vel,uv,sub_zero,form i hi,dotProduct_smul,smul_eq_mul] at k
    exact (mul_eq_zero.mp k).resolve_left m
  obtain ⟨Y,ys,yn,cl,ay⟩ := ri.at_vertex hv ha
  have tz : t = 0 := by
    apply orthogonal hp (show v ∉ Y from fun h => out (ys h)) (by omega)
    intro i hi
    by_cases ne : col k ⟨i,ys hi⟩ ≠ 0
    · exact zero _ _ ne
    have z := not_ne_iff.mp ne
    have ia : a ≠ i := by rintro rfl; exact ck z
    have h := fix a (mem_filter.mp ha).1 i (mem_filter.mp (ys hi)).1 (cl a ay i hi ia)
    rw [vel,form _ ha,form _ (ys hi),z,zero_smul,sub_zero,dotProduct_smul,smul_eq_mul] at h
    have h' := (mul_eq_zero.mp h).resolve_left ck
    have ha' := zero _ ha ck
    simp only [sub_dotProduct] at h' ha' ⊢
    linarith
  exact nz (by rw [form _ ha,tz,smul_zero])

theorem fixed_neighbours (hp : AlgebraicGeneric p) (hv : v ∈ V) (ri : Rich G V)
    (low : rank G V ≤ rank G (V.erase v) + 4) (fix : FixedAt G V p u)
    {i j} (hi : i ∈ nbr G V v) (hj : j ∈ nbr G V v) : vel p u i j = 0 := by
  obtain ⟨Y,ys,yn,cl,_⟩ := ri.at_vertex hv hi
  obtain ⟨T,ts,tn⟩ := exists_subset_card_eq (show 3 ≤ Y.card by omega)
  have sub := Subset.trans ts ys
  obtain ⟨w,fw,z,pinT,same⟩ := pin hp hv fix sub tn
    (fun a ha b hb => cl a (ts ha) b (ts hb))
  have k := pinned_vanish hp hv ri low fw z sub tn pinT
  rw [← same,vel,k i hi,k j hj,sub_self,dotProduct_zero]

end Rigidity.E3.Flat
