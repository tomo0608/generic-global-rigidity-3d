import Rigidity.Propagation
open SimpleGraph
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n}

def ForestCircuit (C : Graph n) (d : ℕ) : Prop :=
  ¬ Forests C d ∧ ∀ H : Graph n, H < C → Forests H d

lemma circuit_inside (bad : ¬ Forests G d) :
    ∃ C : Graph n, C ≤ G ∧ ForestCircuit C d := by
  let S := {H : Graph n | H ≤ G ∧ ¬ Forests H d}
  obtain ⟨C,⟨le,hc⟩,minimal⟩ := Set.Finite.exists_minimal_wrt id S
    (Set.toFinite _) ⟨G,le_rfl,bad⟩
  refine ⟨C,le,hc,?_⟩
  intro H lt
  by_contra no
  exact lt.ne (minimal H ⟨lt.le.trans le,no⟩ lt.le).symm

lemma universal_witness (n d : ℕ) : ∃ p : ℝ, ∃ x : Config n d, Universal p x := by
  have hz : ∀ z : ℤ, (3/2:ℝ) ≠ z := by
    intro z e
    have a : (1:ℤ) < z := by exact_mod_cast (show (1:ℝ) < z by linarith)
    have b : z < (2:ℤ) := by exact_mod_cast (show (z:ℝ) < 2 by linarith)
    omega
  obtain ⟨U,_,hd,h⟩ := simultaneous_noninteger n d (by norm_num) hz
  obtain ⟨x,hx⟩ := hd.nonempty
  exact ⟨_,x,fun H => (h x hx H).2.1.mpr⟩

theorem circuit_cover (red : Redundant G d) (e : Edge G) :
    ∃ C : Graph n, C ≤ G ∧ C.Adj (src e) (dst e) ∧ ForestCircuit C d := by
  letI : Nonempty (Fin n) := ⟨src e⟩
  obtain ⟨p,x,hx⟩ := universal_witness n d
  let D := G.deleteEdges {s(src e,dst e)}
  have rd : InfRigid D p x := rigid_of_independence hx (red.2 _ e.property.2)
  obtain ⟨B,le,sp,ind⟩ := basis_rows D p x
  let K := B ⊔ fromEdgeSet {s(src e,dst e)}
  have sub : K ≤ G := by
    apply sup_le (le.trans (deleteEdges_le _))
    intro i j hij
    have he : s(i,j) = s(src e,dst e) := (fromEdgeSet_adj _ |>.mp hij).1
    have a : s(i,j) ∈ G.edgeSet := by rw [he]; exact e.property.2
    exact a
  have ke : K.Adj (src e) (dst e) := Or.inr (fromEdgeSet_adj _ |>.mpr ⟨rfl,e.property.1.ne⟩)
  have lt : ec B < ec K := ec_lt le_sup_left ke (fun hb => (deleteEdges_adj.mp (le hb)).2 rfl)
  have back : K.deleteEdges {s(src e,dst e)} ≤ B := by
    intro a b hab
    obtain ⟨ha,hn⟩ := deleteEdges_adj.mp hab
    exact ha.elim id fun he => False.elim (hn (fromEdgeSet_adj _ |>.mp he).1)
  have bad : ¬ Forests K d := by
    intro hk
    have r := (rank_mono (p := p) (x := x) sub).trans
      ((rigid_rank.mp (rigid_of_independence hx red.1)).le.trans
      ((rigid_rank.mp rd).ge.trans (rank_mono_spans sp)))
    rw [rank_independent (hx _ hk),rank_independent ind] at r
    exact (not_le_of_gt lt) r
  obtain ⟨C,lC,hC⟩ := circuit_inside bad
  refine ⟨C,lC.trans sub,?_,hC⟩
  by_contra he
  apply hC.1
  apply sparse_iff_forests.mp
  apply (necessary_forests ind).sparse.mono
  apply le_trans _ back
  intro i j hij
  refine deleteEdges_adj.mpr ⟨lC hij,?_⟩
  intro h
  have a : s(i,j) = s(src e,dst e) := h
  have b : s(src e,dst e) ∈ C.edgeSet := by rw [← a]; exact hij
  exact he b

lemma ForestCircuit.delete {C : Graph n} (h : ForestCircuit C d) (e : Edge C) :
    Forests (C.deleteEdges {s(src e,dst e)}) d := by
  apply h.2
  refine ⟨deleteEdges_le _,?_⟩
  intro le
  exact (deleteEdges_adj.mp (le _ _ e.property.2)).2 rfl

theorem ForestCircuit.rank {C : Graph n} (h : ForestCircuit C d) {p : ℝ} {x : Config n d}
    (hx : Universal p x) (e : Edge C) :
    rowRank C p x + 1 = ec C ∧ rowRank C p x = (n - cc C)*d := by
  have r (f : Edge C) :
      rowRank (C.deleteEdges {s(src f,dst f)}) p x + 1 = ec C := by
    rw [independent_rank.mp (hx _ (h.delete f)),delete_count]
  have lt : rowRank C p x < ec C := by
    have le := (LinearMap.range (rowMap C p x)).finrank_le
    rw [Module.finrank_pi] at le
    exact lt_of_le_of_ne le (fun eq => h.1 (necessary_forests (independent_rank.mpr eq)))
  have noDrop (f : Edge C) : rowRank C p x ≤ rowRank (C.deleteEdges {s(src f,dst f)}) p x := by
    have a := r f
    omega
  have l := rank_mono (p := p) (x := x) (deleteEdges_le (G := C) {s(src e,dst e)})
  exact ⟨by rw [le_antisymm (noDrop e) l]; exact r e,
    le_antisymm (component_bound C p x) (component_lower (saturated hx noDrop))⟩

lemma ForestCircuit.lock {C : Graph n} (h : ForestCircuit C d) {p : ℝ} {x : Config n d}
    (hx : Universal p x) {u : Config n d} (hu : ∀ f, rate (weights C p x) u f = 0)
    {a b} (adj : C.Adj a b) : u a = u b := by
  have noDrop (e : Edge C) :
      rowRank C p x ≤ rowRank (C.deleteEdges {s(src e,dst e)}) p x := by
    have z := (h.rank hx e).1
    rw [independent_rank.mp (hx _ (h.delete e))]
    have t := delete_count e
    omega
  rcases lt_or_gt_of_ne adj.ne with lt|gt
  · exact saturated hx noDrop u hu ⟨(a,b),lt,adj⟩
  · exact (saturated hx noDrop u hu ⟨(b,a),gt,adj.symm⟩).symm

abbrev Circuits (G : Graph n) (d : ℕ) := {C : Graph n // C ≤ G ∧ ForestCircuit C d}

def Overlap (C D : Circuits G d) := ∃ i j, C.val.Adj i j ∧ D.val.Adj i j

def colored (G : Graph n) (P : Sym2 (Fin n) → Prop) : Graph n where
  Adj i j := G.Adj i j ∧ P s(i,j)
  symm := by rintro i j ⟨a,h⟩; exact ⟨a.symm,by rw [Sym2.eq_swap]; exact h⟩
  loopless := by rintro i ⟨a,_⟩; exact a.ne rfl

lemma color_velocity (red : Redundant G d) (P : Sym2 (Fin n) → Prop)
    (mono : ∀ C : Circuits G d, ∀ i j, C.val.Adj i j → ∀ a b, C.val.Adj a b →
      (P s(i,j) ↔ P s(a,b))) (w : Config n d) :
    ∃ u : Config n d, ∀ i j, G.Adj i j →
      u i - u j = if P s(i,j) then w i - w j else 0 := by
  obtain ⟨p,x,hx⟩ := universal_witness n d
  let R := colored G P
  let B := colored G (fun z => ¬ P z)
  obtain ⟨A,la,sa,ia⟩ := basis_rows R p x
  obtain ⟨D,ld,sd,id'⟩ := basis_rows B p x
  let K := A ⊔ D
  have sub : K ≤ G := by
    intro i j e
    exact e.elim (fun a => (la a).1) (fun b => (ld b).1)
  have free : Forests K d := by
    by_contra bad
    obtain ⟨C,le,hc⟩ := circuit_inside bad
    let c : Circuits G d := ⟨C,le.trans sub,hc⟩
    apply hc.1
    by_cases q : ∃ i j, C.Adj i j ∧ P s(i,j)
    · obtain ⟨i,j,adj,hp⟩ := q
      apply sparse_iff_forests.mp
      apply (necessary_forests ia).sparse.mono
      intro a b he
      exact (le he).elim (fun t => t) fun t =>
        False.elim ((ld t).2 ((mono c i j adj a b he).mp hp))
    · apply sparse_iff_forests.mp
      apply (necessary_forests id').sparse.mono
      intro a b he
      exact (le he).elim (fun t => False.elim (q ⟨a,b,he,(la t).2⟩)) (fun t => t)
  obtain ⟨u,hu⟩ := fullRows_iff_surjective.mp (hx K free)
    (fun e => if P s(src e,dst e) then rate (weights K p x) w e else 0)
  have ar : ∀ e, rate (weights R p x) (u-w) e = 0 := by
    apply sa
    intro e
    let f : Edge K := incl (show A ≤ K from le_sup_left) e
    have q : rowMap K p x u f = rowMap K p x w f := by
      change rate (weights K p x) u f = _
      simp only [hu,if_pos (show P s(src f,dst f) from (la e.property.2).2)]
      rfl
    change rowMap K p x (u-w) f = 0
    rw [map_sub,Pi.sub_apply,q,sub_self]
  have bl : ∀ e, rate (weights B p x) u e = 0 := by
    apply sd
    intro e
    let f : Edge K := incl (show D ≤ K from le_sup_right) e
    change rate (weights K p x) u f = 0
    simp only [hu,if_neg (show ¬ P s(src f,dst f) from (ld e.property.2).2)]
  have cover (i j) (he : G.Adj i j) : ∃ c : Circuits G d, c.val.Adj i j := by
    rcases lt_or_gt_of_ne he.ne with lt|gt
    · obtain ⟨C,l,h,k⟩ := circuit_cover red ⟨(i,j),lt,he⟩
      exact ⟨⟨C,l,k⟩,h⟩
    · obtain ⟨C,l,h,k⟩ := circuit_cover red ⟨(j,i),gt,he.symm⟩
      exact ⟨⟨C,l,k⟩,h.symm⟩
  refine ⟨u,?_⟩
  intro i j he
  obtain ⟨c,adj⟩ := cover i j he
  split_ifs with q
  · have l : c.val ≤ R := fun {a b} t => ⟨c.property.1 t,(mono c i j adj a b t).mp q⟩
    have eq : u i - w i = u j - w j :=
      c.property.2.lock hx (u := u-w) (fun f => ar (incl l f)) adj
    calc
      _ = (u i - w i) - u j + w i := by abel
      _ = _ := by rw [eq]; abel
  · have l : c.val ≤ B := fun {a b} t => ⟨c.property.1 t,fun z => q ((mono c i j adj a b t).mpr z)⟩
    exact sub_eq_zero.mpr (c.property.2.lock hx (u := u) (fun f => bl (incl l f)) adj)

theorem circuit_connected [NeZero d] (two : TwoConnected G) (red : Redundant G d)
    (a b : Circuits G d) : Relation.ReflTransGen Overlap a b := by
  let P := fun z => ∃ c : Circuits G d, Relation.ReflTransGen Overlap a c ∧ z ∈ c.val.edgeSet
  have step (c : Circuits G d) (i j) (ij : c.val.Adj i j) (l m) (lm : c.val.Adj l m)
      (h : P s(i,j)) : P s(l,m) := by
    obtain ⟨e,link,he⟩ := h
    exact ⟨c,link.tail ⟨i,j,he,ij⟩,lm⟩
  have mono : ∀ c : Circuits G d, ∀ i j, c.val.Adj i j → ∀ l m, c.val.Adj l m →
      (P s(i,j) ↔ P s(l,m)) :=
    fun c i j ij l m lm => ⟨step c i j ij l m lm,step c l m lm i j ij⟩
  have incident (v i j) (vi : G.Adj v i) (vj : G.Adj v j) (pv : P s(v,i)) : P s(v,j) := by
    let w : Config n d := fun z _ => if z = v then 1 else 0
    obtain ⟨u,hu⟩ := color_velocity red P mono w
    have off : u i = u j := by
      apply two.off_constant v u _ vi.ne.symm vj.ne.symm
      intro l m hl hm lm
      apply sub_eq_zero.mp
      rw [hu l m lm]
      have eq : w l = w m := by funext k; simp [w,hl,hm]
      simp [eq]
    by_contra bad
    have e := hu v i vi
    have f := hu v j vj
    rw [if_pos pv,off] at e
    rw [if_neg bad] at f
    have q := congrFun (e.symm.trans f) (0 : Fin d)
    simp [w,vi.ne.symm] at q
  let Q := fun i => ∃ j, G.Adj i j ∧ P s(i,j)
  have nextQ (i j) (ij : G.Adj i j) (q : Q i) : Q j := by
    obtain ⟨k,ik,t⟩ := q
    exact ⟨i,ij.symm,by rw [Sym2.eq_swap]; exact incident i k j ik ij t⟩
  have same := two.is_constant Q (fun i j ij => propext ⟨nextQ i j ij,nextQ j i ij.symm⟩)
  have edge (c : Circuits G d) : ∃ i j, c.val.Adj i j := by
    by_contra bad
    apply c.property.2.1
    apply free_iff_forests.mp
    refine ⟨fun _ => 0,fullRows_iff_surjective.mpr ?_⟩
    intro r
    exact ⟨0,funext fun e => (bad ⟨_,_,e.property.2⟩).elim⟩
  obtain ⟨i,j,ij⟩ := edge a
  obtain ⟨l,m,lm⟩ := edge b
  have qi : Q i := ⟨j,a.property.1 ij,a,.refl,ij⟩
  have ql : Q l := (same i l) ▸ qi
  obtain ⟨k,lk,t⟩ := ql
  obtain ⟨c,path,he⟩ := incident l k m lk (b.property.1 lm) t
  exact path.tail ⟨l,m,he,lm⟩

theorem global_of_circuit_recovery {p : ℝ} {x : Config n 2}
    (hp : 1 < p) (hx : PGeneric p x) (two : TwoConnected G) (red : Redundant G 2)
    (recover : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 →
      ∀ y, Equivalent C p x y → ∃ σ, Matches C p x y σ) : Global G p x := by
  have cover (i j : Fin n) (h : G.Adj i j) : ∃ c : Circuits G 2, c.val.Adj i j := by
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · obtain ⟨C,l,e,k⟩ := circuit_cover red ⟨(i,j),lt,h⟩
      exact ⟨⟨C,l,k⟩,e⟩
    · obtain ⟨C,l,e,k⟩ := circuit_cover red ⟨(j,i),gt,h.symm⟩
      exact ⟨⟨C,l,k⟩,e.symm⟩
  have hn := two.1
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨i,_,j,_,_,adj⟩ := two.2 ⟨2,by omega⟩ {o} (by simp [o]) o rfl
    ⟨1,by omega⟩ (by simp [o]) (by simp)
  obtain ⟨c,_⟩ := cover i j adj
  letI : Nonempty (Circuits G 2) := ⟨c⟩
  apply propagate (fun z : Circuits G 2 => z.val) cover (circuit_connected two red) hp hx two
  intro y hy z
  exact recover z.val z.property.1 z.property.2 y (fun i j h => hy i j (z.property.1 h))

end Rigidity
