import Rigidity.StarDegree
open Function Finset
noncomputable section
namespace Rigidity.Star.Network
variable {n : ℕ} {E : Type} (N : Network n E)

def jump (e : E) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun u := u (N.left e) - u (N.right e)
  map_add' := by intro u w; simp [add_sub_add_comm]
  map_smul' := by intro c u; simp [mul_sub]

def Fits (A : E → Prop) := ∀ r : E → ℝ, ∃ u, ∀ e, A e → N.jump e u = r e

def Cross (A : E → Prop) (e : E) :=
  ∃ u, N.jump e u ≠ 0 ∧ ∀ f, A f → N.jump f u = 0

variable {N} {A B : E → Prop} {e : E}

lemma Fits.mono (h : N.Fits A) (sub : ∀ i, B i → A i) : N.Fits B := by
  intro r
  obtain ⟨u,hu⟩ := h r
  exact ⟨u,fun i hi => hu i (sub i hi)⟩

lemma Fits.insert (h : N.Fits A) (c : N.Cross A e) :
    N.Fits (fun i => A i ∨ i = e) := by
  intro r
  obtain ⟨u,hu⟩ := h r
  obtain ⟨w,hw,off⟩ := c
  refine ⟨u + ((r e - N.jump e u) / N.jump e w) • w,?_⟩
  rintro i (hi|rfl)
  · rw [map_add,map_smul,off i hi,smul_zero,add_zero,hu i hi]
  · rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hw,add_sub_cancel]

lemma Fits.cut (h : N.Fits A) (he : A e) : N.Cross (fun i => A i ∧ i ≠ e) e := by
  classical
  obtain ⟨u,hu⟩ := h (fun i => if i = e then 1 else 0)
  exact ⟨u,by rw [hu e he,if_pos rfl]; exact one_ne_zero,
    fun i hi => (hu i hi.1).trans (if_neg hi.2)⟩

/-- A separator of e either permits direct insertion, or crosses an edge
whose removal permits insertion. -/
theorem Fits.exchange [Fintype E] (h : N.Fits B) {u : Fin n → ℝ}
    (hu : N.jump e u ≠ 0) :
    N.Cross B e ∨ ∃ f, B f ∧ N.jump f u ≠ 0 ∧ N.Cross (fun i => B i ∧ i ≠ f) e := by
  classical
  by_cases ok : N.Cross B e
  · exact .inl ok
  right
  by_contra! bad
  let r := fun f i : E => if i = f then N.jump f u else 0
  choose w hw using fun f => h (r f)
  let T := univ.filter B
  let z := ∑ f ∈ T, w f
  have ze : N.jump e z = 0 := by
    unfold z
    rw [map_sum]
    apply sum_eq_zero
    intro f hf
    have bf := (mem_filter.mp hf).2
    by_contra ne
    have off (i) (bi : B i) (ni : i ≠ f) : N.jump i (w f) = 0 :=
      (hw f i bi).trans (if_neg ni)
    by_cases n : N.jump f u = 0
    · apply ok
      refine ⟨w f,ne,fun i hi => ?_⟩
      rw [hw f i hi]
      simp [r,n]
    exact bad f bf n ⟨w f,ne,fun i hi => off i hi.1 hi.2⟩
  apply ok
  refine ⟨u-z,by rwa [map_sub,ze,sub_zero],fun i hi => ?_⟩
  rw [map_sub,sub_eq_zero]
  unfold z
  rw [map_sum]
  simp only [fun f => hw f i hi,r]
  simp [T,hi]

lemma incident_flat {v : Fin n} (he : N.incident v e) {u : Fin n → ℝ}
    (hu : N.jump e u = 0) : u (N.left e) = u v ∧ u (N.right e) = u v := by
  have eq : u (N.left e) = u (N.right e) := sub_eq_zero.mp hu
  rcases he with h|h <;> simp_all

lemma two_cuts {v : Fin n} {f : E} (he : N.incident v e) (hf : N.incident v f)
    (ne : e ≠ f) (ae : A e) (af : A f) (h : N.Fits A) (b : Fin n) :
    ∃ i, (i = e ∨ i = f) ∧ ∃ u, N.jump i u ≠ 0 ∧ u b = u v ∧
      ∀ j, A j → j ≠ i → N.jump j u = 0 := by
  obtain ⟨u,nu,eu⟩ := h.cut ae
  obtain ⟨w,nw,ew⟩ := h.cut af
  by_cases hb : w b = w v
  · exact ⟨f,.inr rfl,w,nw,hb,fun j hj nj => ew j ⟨hj,nj⟩⟩
  let z := fun i => (u i - u v) * (w i - w v)
  have flat (i) (hi : A i) : N.jump i z = 0 := by
    change z _ - z _ = 0
    by_cases ie : i = e
    · subst i
      obtain ⟨a,c⟩ := incident_flat he (ew e ⟨ae,ne⟩)
      simp [z,a,c]
    by_cases jf : i = f
    · subst i
      obtain ⟨a,c⟩ := incident_flat hf (eu f ⟨af,ne.symm⟩)
      simp [z,a,c]
    have a : u (N.left i) = u (N.right i) := sub_eq_zero.mp (eu i ⟨hi,ie⟩)
    have c : w (N.left i) = w (N.right i) := sub_eq_zero.mp (ew i ⟨hi,jf⟩)
    simp [z,a,c]
  refine ⟨e,.inl rfl,u - (w b - w v)⁻¹ • z,?_,?_,?_⟩
  · rwa [map_sub,map_smul,flat e ae,smul_zero,sub_zero]
  · simp [z]
    field_simp [sub_ne_zero.mpr hb]
  · intro j hj nj
    rw [map_sub,map_smul,flat j hj,smul_zero,sub_zero,eu j ⟨hj,nj⟩]
end Rigidity.Star.Network
