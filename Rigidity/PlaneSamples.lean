import Rigidity.IntegerThree
open Matrix Finset
namespace Rigidity.Plane
def code : Fin 8 → (Fin 3 → Fin 2) :=
  ![![0,0,0],![0,0,1],![0,1,0],![0,1,1],![1,0,0],![1,0,1],![1,1,0],![1,1,1]]

noncomputable def order : Fin 8 ≃ (Fin 3 → Fin 2) :=
  Equiv.ofBijective code (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    have h : ∀ i j, code i = code j → i = j := by decide +kernel
    exact ⟨fun i j => h i j,by simp [Fintype.card_fun]⟩)

def pt : Fin 8 → Fin 2 → ℤ :=
  ![![0,1],![0,2],![0,3],![1,0],![1,2],![1,3],![2,0],![3,0]]

def evalMat (m : ℕ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => ∏ k : Fin 3, ((k.val : ℤ) - pt j (code i k))^m

def inv2 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![-216, 54, 216, -54, 54, 504, -54, 36],
  ![0, 0, 0, 0, 45, -180, 0, 0],
  ![24, -6, -24, 6, -6, 24, 6, -4],
  ![564, -186, -24, 186, -6, 24, 6, -24],
  ![-648, 162, 648, -162, -18, 72, 18, -72],
  ![-24, 6, 24, -6, 6, -24, -6, 24],
  ![-180, 45, 0, 0, 0, 0, 0, 0],
  ![20, 0, 0, 0, 0, 0, 0, 0]]
lemma id2 : evalMat 2 * inv2 = (720 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have h : ∀ i j, (evalMat 2 * inv2) i j = ((720 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) i j := by decide +kernel
  exact Matrix.ext h

def inv3 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![1944, 324, -2592, 324, 324, -16416, 324, 216],
  ![-486, -81, 648, -81, -297, 2376, -81, -54],
  ![72, 12, -96, 12, 12, -96, 12, 8],
  ![-12024, -1716, -96, -1716, 12, -96, 12, 72],
  ![-9720, -1620, 12960, -1620, 108, -864, 108, 648],
  ![-72, -12, 96, -12, -12, 96, -12, -72],
  ![1728, 216, 0, 0, 0, 0, 0, 0],
  ![-64, 0, 0, 0, 0, 0, 0, 0]]
lemma id3 : evalMat 3 * inv3 = (13824 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have h : ∀ i j, (evalMat 3 * inv3) i j = ((13824 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) i j := by decide +kernel
  exact Matrix.ext h

lemma cast_cert {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (A B : Matrix I I ℤ) (M : Matrix J J ℝ) (d : ℤ) (hd : d ≠ 0)
    (h : A * B = d • (1 : Matrix I I ℤ))
    (eq : (Int.castRingHom ℝ).mapMatrix A = M.submatrix e e) : M.det ≠ 0 := by
  have hn : A.det ≠ 0 := by
    intro he
    have t := congrArg Matrix.det h
    rw [det_mul,he,zero_mul,det_smul,det_one,mul_one] at t
    exact pow_ne_zero _ hd t.symm
  have hh : (Int.castRingHom ℝ) A.det ≠ 0 := by
    change (A.det : ℝ) ≠ 0
    exact_mod_cast hn
  rw [RingHom.map_det,eq,det_submatrix_equiv_self] at hh
  exact hh

open scoped Classical in
lemma sample_cert {I : Type} [Fintype I] (m : ℕ) (e : Fin 8 ≃ (I → Fin 2))
    (a : I → Point 2) (z : (I → Fin 2) → Point 2) (B : Matrix (Fin 8) (Fin 8) ℤ)
    (d : ℤ) (hd : d ≠ 0) (h : evalMat m * B = d • (1 : Matrix (Fin 8) (Fin 8) ℤ))
    (eq : (Int.castRingHom ℝ).mapMatrix (evalMat m) =
      (Four.samples m a z).submatrix e e) : Four.Interpolates I 2 m :=
  ⟨a,z,cast_cert e (evalMat m) B (Four.samples m a z) d hd h eq⟩

lemma from_inverse {m : ℕ} (B : Matrix (Fin 8) (Fin 8) ℤ) (d : ℤ) (hd : d ≠ 0)
    (h : evalMat m * B = d • (1 : Matrix (Fin 8) (Fin 8) ℤ)) :
    Four.Interpolates (Fin 3) 2 m := by
  let a : Config 3 2 := fun k _ => k.val
  let z := fun i : Fin 3 → Fin 2 => fun j => (pt (order.symm i) j : ℝ)
  have eq : (Int.castRingHom ℝ).mapMatrix (evalMat m) =
      (Four.samples m a z).submatrix order order := by
    ext i j
    simp [RingHom.mapMatrix_apply,evalMat,Four.samples,z,a,show ∀ i, order i = code i from
      fun _ => rfl,order]
  exact sample_cert m order a z B d hd h eq

theorem good {m : ℕ} (hm : 2 ≤ m) : Four.Good 2 m := by
  intro t ht
  by_cases le : 2^(t-1) ≤ m
  · exact Star.explicit_interpolation t 2 m le
  have eq : t = 3 := by
    interval_cases t <;> norm_num at le <;> omega
  subst t
  norm_num at le
  interval_cases m
  · exact from_inverse inv2 720 (by decide) id2
  · exact from_inverse inv3 13824 (by decide) id3

theorem independent {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}
    (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x) :
    IndependentAt G p x ↔ Forests G 2 := by
  by_cases h : ∃ z : ℤ, p = z
  · obtain ⟨m,rfl⟩ := Four.integer_form hp h
    have hm : 2 ≤ m := by
      by_contra! lt
      interval_cases m <;> norm_num at hp hne
    exact Four.good_independent (good hm) (Four.algebraic_of_pGeneric hx)
  exact generic_independent_nonint hp (fun z he => h ⟨z,he⟩) hx

variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

theorem universal (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x) : Universal p x :=
  fun _ => (independent hp hne hx).mpr

theorem local_plane [Nonempty (Fin n)] (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x) :
    Local G p x ↔ Packs G 2 :=
  (generic_local_iff_inf hp hne hx).trans
    ⟨InfRigid.packs,rigid_of_independence (universal hp hne hx)⟩

open scoped Classical in
theorem circuit_rank (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (hc : ForestCircuit G 2) (e : Edge G) : rowRank G p x + 1 = ec G := by
  let D := G.deleteEdges {s(src e,dst e)}
  have le : D ≤ G := SimpleGraph.deleteEdges_le _
  have diff : D < G := by
    refine lt_of_le_of_ne le ?_
    intro eq
    have h : ec D + 1 = ec G := delete_count e
    rw [eq] at h
    omega
  have low := rank_mono (p := p) (x := x) le
  rw [rank_independent (universal hp hne hx D (hc.2 D diff))] at low
  have count : ec D + 1 = ec G := delete_count e
  have ne : rowRank G p x ≠ ec G := fun h => hc.1 (necessary_forests (independent_rank.mpr h))
  obtain ⟨H,sub,sp,ind⟩ := basis_rows G p x
  have high := (rank_mono_spans sp).trans ((rank_independent ind).le.trans (ec_le sub))
  change ec D ≤ _ at low
  omega
end Rigidity.Plane
