module

public import Rigidity.Euclidean3.Elimination.StarSpace

@[expose] public section

/-! Simultaneously vary the three coordinates of the deleted vertex.
The array of first variations of all neighbour distances has rank at most
one. Its three multipliers work for every row and every pair. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Star
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q : Config n 3} {v : Fin n}

lemma separator {A : Type} [AddCommGroup A] [Module ℝ A] {U : Submodule ℝ A}
    {x : A} (out : x ∉ U) :
    ∃ L : A →ₗ[ℝ] ℝ, L x = 1 ∧ ∀ y ∈ U, L y = 0 := by
  let f := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (U.mkQ x)
  have nz : U.mkQ x ≠ 0 := fun k => out (Submodule.Quotient.mk_eq_zero _ |>.mp k)
  have inj : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a h
    exact (smul_eq_zero.mp (show a • U.mkQ x = 0 from h)).resolve_right nz
  obtain ⟨g,e⟩ := LinearMap.exists_leftInverse_of_injective f inj
  refine ⟨g.comp U.mkQ,by simpa [f] using LinearMap.congr_fun e 1,fun y m => ?_⟩
  rw [LinearMap.comp_apply,show U.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr m,map_zero]

lemma varied (s : OneStep G V v) (w : Witness G V v p q) (sub : W ⊆ V.erase v)
    (t : W → ℝ) (z : W → Point 3) :
    ∃ (r : W → W → ℝ) (c : Point 3), ∀ k : Fin 3,
      ∃ K : IntermediateField ℚ ℝ, ∃ D : Differential K, ∃ dt : W → ℝ, ∃ dz : W → Point 3,
        Jet3 D (p v) (Pi.single k 1) ∧ (∀ i : W, Jet3 D (p i) 0) ∧
        (∀ j, Jet D (t j) (dt j)) ∧ (∀ j, Jet3 D (z j) (dz j)) ∧
        ∀ i j : W, Jet D (delta p q W j i) (c k * r j i) := by
  obtain ⟨r,h⟩ := one_rate s w.1 w.2.1 sub
  suffices aux : ∀ k : Fin 3, ∃ c : ℝ,
      ∃ K : IntermediateField ℚ ℝ, ∃ D : Differential K, ∃ dt : W → ℝ, ∃ dz : W → Point 3,
        Jet3 D (p v) (Pi.single k 1) ∧ (∀ i : W, Jet3 D (p i) 0) ∧
        (∀ j, Jet D (t j) (dt j)) ∧ (∀ j, Jet3 D (z j) (dz j)) ∧
        ∀ i j : W, Jet D (delta p q W j i) (c * r i j) by
    choose c good using aux
    exact ⟨fun j i => r i j,c,good⟩
  intro k
  let d : Fin n × Fin 3 → ℚ := fun e => if e.1 = v ∧ e.2 = k then 1 else 0
  let b : (Fin n × Fin 3) ⊕ (↥W ⊕ (↥W × Fin 3)) → ℝ :=
    Sum.elim (flat q) (Sum.elim t (fun e => z e.1 e.2))
  obtain ⟨K,D,a,g⟩ := extend_derivation w.1 d b
  choose y hy using g
  let u : Config n 3 := fun i j => (D.deriv (y (.inl (i,j)))).val
  have bq (i) : Jet3 D (q i) (u i) := fun j => ⟨_,hy (.inl (i,j)),rfl⟩
  have pa (i) (m : i ∈ V.erase v) : Jet3 D (p i) 0 := by
    intro j
    obtain ⟨l,e,d'⟩ := a (i,j)
    exact ⟨l,e,by rw [d']; simp [d,(mem_erase.mp m).1]⟩
  have eh : Equivalent (restrict G (V.erase v)) 2 p q := fun _ _ e =>
    w.2.1 _ _ ⟨(mem_erase.mp e.1).2,(mem_erase.mp e.2.1).2,e.2.2⟩
  obtain ⟨c,hc⟩ := h u (jet_fixed pa bq eh)
  refine ⟨2*c,K,D,(fun j => (D.deriv (y (.inr (.inl j)))).val),
    (fun j l => (D.deriv (y (.inr (.inr (j,l))))).val),?_,fun i => pa _ (sub i.property),
    fun j => ⟨_,hy (.inr (.inl j)),rfl⟩,fun j l => ⟨_,hy (.inr (.inr (j,l))),rfl⟩,?_⟩
  · intro j
    obtain ⟨l,e,d'⟩ := a (v,j)
    exact ⟨l,e,by rw [d']; simp [d,Pi.single_apply,apply_ite]⟩
  intro i j
  have e := ((bq i).distance (bq j)).sub ((pa i (sub i.property)).distance (pa j (sub j.property)))
  rw [← show vel q u i j = (q i - q j) ⬝ᵥ (u i - u j) from rfl,hc,sub_self,dotProduct_zero,mul_zero,sub_zero,
    ← mul_assoc] at e
  exact e


theorem collapse_rows (s : OneStep G V v) (w : Witness G V v p q)
    (out : (1 : nbr G V v → ℝ) ∉ space G V v p)
    (b : nbr G V v) (t : nbr G V v → ℝ) (z : nbr G V v → Point 3)
    (eq : ∀ j, delta p q (nbr G V v) j - t j • delta p q (nbr G V v) b =
      radial (nbr G V v) v p (z j)) :
    ∃ (c : Point 3) (a : nbr G V v → ℝ), ∀ j, z j = a j • c := by
  let W := nbr G V v
  obtain ⟨L,l,h⟩ := separator out
  obtain ⟨r,c,m⟩ := varied s w (show W ⊆ V.erase v from nbr_subset) t z
  refine ⟨c,fun j => t j * L (r b) - L (r j),fun j => ?_⟩
  funext k
  obtain ⟨K,D,dt,dz,av,ai,d,e,f⟩ := m k
  have row : c k • r j - (t j • (c k • r b) + dt j • delta p q W b) =
      radial W v p (dz j) - z j k • (1 : W → ℝ) := by
    funext i
    have u := (f i j).sub ((d j).mul (f i b))
    have g : delta p q W j i - t j * delta p q W b i = (p i - p v) ⬝ᵥ z j := congrFun (eq j) i
    rw [g] at u
    have y := u.unique (((ai i).sub av).dot (e j))
    simp only [zero_sub,neg_dotProduct,single_dotProduct,one_mul] at y
    change c k * r j i - (t j * (c k * r b i) + dt j * delta p q W b i) =
      (p i - p v) ⬝ᵥ dz j - z j k * 1
    simpa [sub_eq_add_neg] using y
  have a := congrArg L row
  have p0 := h _ (contains w.1 (q := p) (fun _ _ _ => rfl) s.1.1
    (LinearMap.mem_range_self _ (dz j)))
  simp only [W,map_sub,map_smul,map_add,l,p0,h _ (delta_mem w s.1.1 b),smul_eq_mul] at a
  change z j k = (t j * L (r b) - L (r j)) * c k
  linarith

lemma diag (p q : Config n 3) (W : Finset (Fin n)) (i : W) : delta p q W i i = 0 := by
  simp [delta,sq_zero]

lemma symm (p q : Config n 3) (W : Finset (Fin n)) (i j : W) :
    delta p q W i j = delta p q W j i := by
  unfold delta
  rw [sq_symm (q j),sq_symm (p j)]

lemma nonzero (w : Witness G V v p q) : ∃ b a : nbr G V v,
    delta p q (nbr G V v) b a ≠ 0 := by
  obtain ⟨e,m⟩ := w.2.2
  obtain ⟨k,d⟩ := mem_filter.mp m
  obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp k).1
  exact ⟨⟨_,y⟩,⟨_,x⟩,fun e => d (sub_eq_zero.mp e).symm⟩

lemma nonradial (s : OneStep G V v) (w : Witness G V v p q)
    (out : (1 : nbr G V v → ℝ) ∉ space G V v p) :
    ∃ b, delta p q (nbr G V v) b ∉ LinearMap.range (radial (nbr G V v) v p) := by
  let W := nbr G V v
  by_contra! all
  obtain ⟨b,i,ne⟩ := nonzero w
  choose z hz using fun j => (show ∃ u, radial W v p u = delta p q W j from all j)
  obtain ⟨c,a,h⟩ := collapse_rows s w out b 0 z (by intro j; simp only [Pi.zero_apply,zero_smul,sub_zero]; exact (hz j).symm)
  have row (j : W) : delta p q W j = a j • radial W v p c := by rw [← hz j,h,map_smul]
  have d := diag p q W b
  have di := diag p q W i
  have e := symm p q W b i
  rw [row b,Pi.smul_apply,smul_eq_mul] at ne d e
  rw [row i,Pi.smul_apply,smul_eq_mul] at e di
  obtain ⟨k,l⟩ := mul_ne_zero_iff.mp ne
  rw [(mul_eq_zero.mp d).resolve_left k,mul_zero] at e
  exact ne e

theorem two_rows (s : OneStep G V v) (w : Witness G V v p q)
    (out : (1 : nbr G V v → ℝ) ∉ space G V v p) :
    ∃ b : nbr G V v, ∃ y : nbr G V v → ℝ, ∀ j, ∃ a t : ℝ,
      delta p q (nbr G V v) j = a • y + t • delta p q (nbr G V v) b := by
  let W := nbr G V v
  obtain ⟨b,m⟩ := nonradial s w out
  have d := dim s.1 w.1 (q := p) (fun _ _ _ => rfl)
  have u := small s w.1
  have gen := codim_one _ _ (contains w.1 (q := p) (fun _ _ _ => rfl) s.1.1)
    (by omega) (delta_mem w s.1.1 b) m
  choose t z e using fun j => (show ∃ t : ℝ, ∃ z, radial W v p z =
      delta p q W j - t • delta p q W b from gen _ (delta_mem w s.1.1 j))
  obtain ⟨c,a,h⟩ := collapse_rows s w out b t z (fun j => (e j).symm)
  refine ⟨b,radial W v p c,fun j => ⟨a j,t j,?_⟩⟩
  have g := (e j).symm
  rw [h,map_smul] at g
  exact sub_eq_iff_eq_add.mp g

end Rigidity.E3.Star
