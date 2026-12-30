import Rigidity.PlaneEnergy
open Function Filter Topology Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {w : Edge G → ℝ} {x : Fin n → ℝ}

def Current (w : Edge G → ℝ) (x : Fin n → ℝ) (e : Edge G) :=
  ∀ a, ∑ i, w i * delta x i * delta a i = delta a e

lemma current_exists (pos : ∀ i, 0 < w i) (e : Edge G) : ∃ x, Current w x e := by
  let A := stressOp (flowForm w) 2 (fun _ => 0)
  let d : (Fin n → ℝ) →ₗ[ℝ] ℝ := {
                                    toFun := fun a => delta a e
                                    map_add' := by intros; simp [delta]; ring
                                    map_smul' := by intros; simp [delta]; ring }
  have kill (a) (ha : A a = 0) : d a = 0 := by
    have h : laplace (flowForm w) 2 (fun _ => 0) a a = 0 := LinearMap.congr_fun ha a
    rw [flow_laplace] at h
    simp only [mul_assoc,← sq] at h
    have q := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (pos i).le (sq_nonneg (delta a i)))).mp h e (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp q).resolve_left (pos e).ne')
  have sur : Surjective A.rangeRestrict := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨B,hB⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    (LinearMap.range_eq_top.mpr sur)
  obtain ⟨F,hF⟩ := (d.comp B).exists_extend
  obtain ⟨y,hy⟩ := (Module.evalEquiv ℝ (Fin n → ℝ)).surjective F
  refine ⟨y,fun a => ?_⟩
  have eq : A (B (A.rangeRestrict a)) = A a :=
    congrArg Subtype.val (LinearMap.congr_fun hB (A.rangeRestrict a))
  have z := kill (B (A.rangeRestrict a) - a) (by rw [map_sub,eq,sub_self])
  rw [map_sub,sub_eq_zero] at z
  have q : A a y = d a := by
    change Module.evalEquiv ℝ (Fin n → ℝ) y (A a) = _
    rw [hy]
    exact (LinearMap.congr_fun hF (A.rangeRestrict a)).trans z
  change laplace (flowForm w) 2 (fun _ => 0) a y = delta a e at q
  rw [flow_laplace] at q
  simpa only [mul_assoc,mul_comm,mul_left_comm] using q

lemma current_nonzero (pos : ∀ i, 0 < w i) {e : Edge G} (h : Current w x e) :
    delta x e ≠ 0 := by
  intro z
  have q := (h x).trans z
  simp only [mul_assoc,← sq] at q
  have all (i : Edge G) : delta x i = 0 := by
    have a := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (pos j).le (sq_nonneg (delta x j)))).mp q i (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp a).resolve_left (pos i).ne')
  have ne : src e ≠ dst e := e.property.1.ne
  have t := h (Pi.single (src e) 1)
  simp only [all,mul_zero,zero_mul,Finset.sum_const_zero] at t
  simp [delta,Pi.single_apply,ne.symm] at t

def active (G : Graph n) (x : Fin n → ℝ) := {i : Edge G | delta x i ≠ 0}

lemma current_perturb (pos : ∀ i, 0 < w i) {e i : Edge G} (h : Current w x e)
    (hi : i ∈ active G x) {y} (hy : Current w y i) :
    ∃ (w' : Edge G → ℝ) (z : Fin n → ℝ), (∀ j, 0 < w' j) ∧ Current w' z e ∧
      active G x ⊆ active G z ∧ active G y ⊆ active G z := by
  let z := fun t : ℝ => x + t • y
  have dz (t) (j : Edge G) : delta (z t) j = delta x j + t * delta y j := by
    simp [z,delta]; ring
  have z0 : z 0 = x := by simp [z]
  have ct (j : Edge G) : ContinuousAt (fun t => delta (z t) j) 0 := by
    simp only [dz]; fun_prop
  have keep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Edge G, j ∈ active G x → delta (z t) j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ active G x
    · exact ((ct j).eventually_ne (y := 0) (by rwa [z0])).mono fun _ q _ => q
    exact Eventually.of_forall fun _ he => (hj he).elim
  have c : ContinuousAt (fun t : ℝ => w i - t / delta (z t) i) 0 :=
    continuousAt_const.sub (continuousAt_id.div (ct i) (by rwa [z0]))
  have p : ∀ᶠ t in 𝓝 (0:ℝ), 0 < w i - t / delta (z t) i :=
    c.eventually (lt_mem_nhds (by simpa using pos i))
  obtain ⟨t,⟨kt,pt⟩,tn⟩ := (((keep.and p).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)).and eventually_mem_nhdsWithin).exists
  let w' := fun j => w j - if j = i then t / delta (z t) i else 0
  refine ⟨w',z t,?_,?_,fun _ a => kt _ a,?_⟩
  · intro j
    by_cases hji : j = i
    · simpa [w',hji] using pt
    simpa [w',hji] using pos j
  · intro a
    have term (j : Edge G) : w' j * delta (z t) j * delta a j =
        w j * delta x j * delta a j + t * (w j * delta y j * delta a j) -
        (if j = i then t * delta a i else 0) := by
      by_cases hji : j = i
      · subst j
        simp only [w',if_true,sub_mul,div_mul_cancel₀ _ (kt i hi)]
        rw [dz]; ring
      simp only [w',if_neg hji,dz]; ring
    simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,h a,hy a]
    simp
  · intro j hj
    by_cases hx : delta x j = 0
    · change delta (z t) j ≠ 0
      rw [dz,hx,zero_add]
      exact mul_ne_zero tn hj
    exact kt j hx

lemma current_mask (e : Edge G) :
    ∃ (w : Edge G → ℝ) (x : Fin n → ℝ), (∀ j, 0 < w j) ∧ Current w x e ∧
      ∀ a : Fin n → ℝ, ∃ z : Fin n → ℝ, ∀ i : Edge G,
        delta z i = if i ∈ active G x then delta a i else 0 := by
  let S := {s : Set (Edge G) | ∃ (w : Edge G → ℝ) (x : Fin n → ℝ),
    (∀ i, 0 < w i) ∧ Current w x e ∧ active G x = s}
  obtain ⟨u,hu⟩ := current_exists (w := fun _ => 1) (fun _ => one_pos) e
  obtain ⟨_,⟨w,x,pos,h,rfl⟩,maximal⟩ := Set.Finite.exists_maximal_wrt id S
    (Set.toFinite _) ⟨_,_,u,fun _ => one_pos,hu,rfl⟩
  choose y hy using fun i => current_exists pos i
  have restrict (i : Edge G) (hi : i ∈ active G x) : active G (y i) ⊆ active G x := by
    obtain ⟨q,z,pq,hz,inc,sub⟩ := current_perturb pos h hi (hy i)
    have eq : active G x = active G z := maximal _ ⟨q,z,pq,hz,rfl⟩ inc
    rwa [eq]
  have sym (i j : Edge G) : delta (y i) j = delta (y j) i := by
    rw [← hy j (y i),← hy i (y j)]
    apply Finset.sum_congr rfl
    intro l _
    ring
  refine ⟨w,x,pos,h,?_⟩
  intro a
  let f := fun i : Edge G => if i ∈ active G x then w i * delta a i else 0
  refine ⟨fun b => ∑ i, f i * y i b,?_⟩
  intro j
  change (∑ i, f i * y i (src j)) - (∑ i, f i * y i (dst j)) = _
  rw [← Finset.sum_sub_distrib]
  by_cases hj : j ∈ active G x
  · rw [if_pos hj,← hy j a]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub]
    change f i * delta (y i) j = _
    rw [sym]
    by_cases hi : i ∈ active G x
    · simp only [f,if_pos hi]; ring
    have z : delta (y j) i = 0 := of_not_not fun ne => hi (restrict j hj ne)
    simp [f,hi,z]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i _
    rw [← mul_sub]
    change f i * delta (y i) j = 0
    by_cases hi : i ∈ active G x
    · exact mul_eq_zero_of_right _ (of_not_not fun ne => hj (restrict i hi ne))
    simp [f,hi]

theorem current_all_edges (hc : ForestCircuit G 2) (e : Edge G) :
    ∃ (w : Edge G → ℝ) (x : Fin n → ℝ), (∀ j, 0 < w j) ∧ Current w x e ∧
      ∀ i : Edge G, delta x i ≠ 0 := by
  obtain ⟨w,x,pos,h,mask⟩ := current_mask e
  have he : e ∈ active G x := current_nonzero pos h
  refine ⟨w,x,pos,h,?_⟩
  intro i
  by_contra zero
  have off : i ∉ active G x := fun hi => hi zero
  obtain ⟨b,hb⟩ := (dense_universal n (p := 3) (by norm_num) (by norm_num)).nonempty
  obtain ⟨W,hW⟩ := cofactor_one e (hb _ (hc.delete e))
  obtain ⟨u,t,hu⟩ := split_basis i (hb _ (hc.delete i)) (Pi.single e 1)
  choose z hz using fun k => mask (axis u k)
  let v : Config n 2 := fun l k => z k l
  have eq : rate (weights G 3 b) v = Pi.single e 1 := by
    funext j
    have d (k : Fin 2) : diff v (j,k) = if j ∈ active G x then diff u (j,k) else 0 := hz k j
    by_cases hj : j ∈ active G x
    · have ji : j ≠ i := fun eq => off (eq ▸ hj)
      have a : (Pi.single e 1 : Edge G → ℝ) j = rate (weights G 3 b) u j := by
        simpa only [Pi.add_apply,Pi.smul_apply,Pi.single_apply,if_neg ji,smul_zero,add_zero]
          using congrFun hu j
      rw [a]
      simp only [rate,d,if_pos hj]
    have je : j ≠ e := fun eq => hj (eq.symm ▸ he)
    simp [rate,d,hj,Pi.single_apply,je]
  have q := cofactor_eq hc e W (weights G 3 b) v
  rw [eq,hW] at q
  exact one_ne_zero q

theorem circuit_formal (hc : ForestCircuit G 2) : FormalWitness G := by
  have ex : Nonempty (Edge G) := by
    by_contra bad
    exact hc.1 (free_iff_forests.mp ⟨fun _ => 0,fullRows_iff_surjective.mpr
      (fun _ => ⟨0,funext fun e => (bad ⟨e⟩).elim⟩)⟩)
  obtain ⟨e⟩ := ex
  obtain ⟨w,x,pos,h,nz⟩ := current_all_edges hc e
  let f := fun i => w i * delta x i - if i = e then 1 else 0
  apply formal_of_positive_flow hc e x f nz
  · intro a
    simp only [f,sub_mul,Finset.sum_sub_distrib,h a]
    simp [ite_mul]
  · intro i hi
    simp only [f,if_neg hi,sub_zero,mul_div_cancel_right₀ _ (nz i)]
    exact pos i

theorem global_irrational {p : ℝ} {b : Config n 2} (hp : 1 < p) (irr : Irrational p)
    (hx : PGeneric p b) (two : TwoConnected G) (red : Redundant G 2) : Global G p b :=
  global_irrational_of_formal hp irr hx two red (fun _ _ hc => circuit_formal hc)
end Rigidity.Plane
