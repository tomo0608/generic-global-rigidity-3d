import Rigidity.Euclidean3

/-! Statement checks unroll the graph-level and local targets. -/
open Rigidity Rigidity.E3 Finset
open scoped Classical
namespace Euclidean3Check

example : Source.cgt210 := cgt210
example : Source.ghtRank := ghtRank
example : Source.ght44 := ght44
example : Source.hendrickson := hendrickson3
example : Source.survey48 := survey48_unconditional
example {n} {G : Graph n} {V : Finset (Fin n)} (h : V.card ≤ 4) :
    GGR G V ↔ ∀ i ∈ V, ∀ j ∈ V, i ≠ j → G.Adj i j := small_global h

example : Source.k55 := k55
example : Source.jt42 := jt42

example {n} (G : Graph n) (V : Finset (Fin n)) (hc : Conn G V 4) (hr : RR G V) :
    (∑ v ∈ V, freedom G V v) + 10 ≤ 2 * V.card ∧ 5 ≤ (V.filter fun v => freedom G V v ≤ 1).card :=
  ⟨freedomSum G V hc hr, five_choices (freedomSum G V hc hr)⟩

example {n : ℕ} (G : Graph n) (hn : 5 ≤ n) (p : Config n 3) (hp : AlgebraicGeneric p)
    (global : ∀ x : Config n 3, AlgebraicGeneric x → Global G 2 x) :
    Conn G univ 4 ∧ ∀ q, Equivalent G 2 p q →
      ∀ i j, (∑ k, (p i k - p j k)^2) = ∑ k, (q i k - q j k)^2 := by
  refine ⟨((ggr_univ G).mpr global).connected (by simpa),?_⟩
  intro q h i j
  rw [← measure_sq,← measure_sq]
  exact ((global p hp q h).pair i j).symm

example {n : ℕ} (V : Finset (Fin n)) (F : Pairs n) (sub : F ⊆ pairs V)
    (h : rank (graphOf F) V = F.card) (L : Blocks n)
    (proper : ∀ A X B, L = A ++ X :: B → X ⊆ V ∧ X.card = 5 ∧
      ¬ pairs X ⊆ covered A) : L.length ≤ (covered L \ F).card :=
  jt12_forward sub h L proper

example {n : ℕ} (G : Graph n) (V : Finset (Fin n)) (hn : 5 ≤ V.card)
    (F : Pairs n) (L : Blocks n) (sh : Shell V 3 L) (sub : F ⊆ edges G V)
    (cover : edges G V \ F ⊆ covered L) :
    (rank G V : ℤ) ≤ F.card + value V L :=
  local_cover_bound G V F L hn sh ⟨sub,cover⟩

example : Source.jt44 := jt44
example : Source.jt12 := jt12
example : Source.jt11 := jt11
example : Statement.special := special
example : Statement.collapse := collapse
example : Statement.mirrorExclusion := mirrorExclusion

example : FiveForward := FiveProof.forward
example : Statement.torsoCriterion := torsoCriterion
example : Statement.elimination := elimination
example : Statement.dichotomy := dichotomy
example : Statement.affineFive := affineFive
example : Statement.fiveConnected := fiveConnected
example : Statement.coverCriterion := coverCriterion
example : Statement.freedomSum := freedomSum

example
    {n : ℕ} (hn : 5 ≤ n) (G : Graph n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      Conn G univ 4 ∧ ¬ K55 G univ ∧
      ∀ B : Finset (Fin n), 5 ≤ B.card → RR (torso G univ B) B := by
  rw [← ggr_univ,torsoCriterion G univ (by simpa)]
  simp [TorsoCondition,AllTorsos]

example {n : ℕ} (G : Graph n) (big : 5 ≤ n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      ¬ K55 G univ ∧ ∀ (F : Pairs n) (L : Blocks n), Shell univ 3 L → Covers G univ F L →
        capacity (univ : Finset (Fin n)) ≤ F.card + value univ L ∧
        (F.card + value univ L = capacity (univ : Finset (Fin n)) → F = ∅ ∧ L = [univ]) := by
  rw [global_iff_cover,if_neg (by omega)]
  rfl

example {n} (G : Graph n) :
    ((Queries.solve (n+1) G univ).run Queries.oracle = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    ∀ r, (Queries.solve (n+1) G univ).calls r ≤ (n+1) * (1 + (n*n+n)) :=
  rank_queries G

example {n} (G : Graph n) :
    ((Queries.Fast.solve G).run Queries.oracle = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    ∀ r, (Queries.Fast.solve G).calls r ≤ 1 + n*(n-1)/2 + n*(n+6) :=
  quadratic_queries G

example {n} (G : Graph n) :
    ((Queries.Fast.solve G).run (fun H => (PC.graphSystem H).algorithm.1) = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    (Queries.Fast.solve G).calls (fun H => (PC.graphSystem H).algorithm.1) ≤
      1 + n*(n-1)/2 + n*(n+6) :=
  quadratic_algorithm G

example : Source.cjt45 := cjt45
example : Source.cjt63 := cjt63
example {n} (G : Graph n) (V : Finset (Fin n)) : rank G V = cofactorRank (edges G V) := by
  rw [← euclideanRank_edges]
  exact cofactor_eq (filter_subset _ _)

example {n} (G : Graph n) (d : Fin 3 → ℕ) :
    IsGreatest (Set.range fun M : Block.TensorData n d =>
      Block.tensorRank (Block.pencil (edges G univ)) M) ((∏ k, d k) * rank G univ) := by
  rw [← Block.volume_eq]
  exact Block.tensor_maximum G d

example {n} (G : Graph n) :
    (Queries.solve (n+1) G univ).run (fun H => (PC.graphSystem H).algorithm.1) = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p :=
  (global_algorithm G).1

example : Nonempty (Turing.TM2ComputableInPolyTime bitEncoding bitEncoding Poly.elimRank) ∧
    ∀ {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℚ),
      Poly.elimRank (Poly.encodeFinMatrix A) = List.replicate A.rank true :=
  ⟨Poly.elim_polytime,fun A => Poly.elimRank_correct A⟩

/- Theorem numbers refer to the two editions of the three-dimensional paper.
   Keep the quantifiers here independent of the packaged Statement predicates. -/
section Paper
variable {n : ℕ} (G : Graph n) (V : Finset (Fin n)) (v : Fin n)

-- Theorem 2. Every eligible vertex works.
example (hv : v ∈ V) (hc : Conn G V 4) (hr : RR G V) (s : freedom G V v ≤ 1) :
    GGR G V ↔ ¬ K55 G V ∧ GGR (fill G {v}) (V.erase v) :=
  elimination G V v ⟨hv, hc, hr, s⟩

-- Theorem 3. Only the first placement has a genericity hypothesis.
example (hv : v ∈ V) (hc : Conn G V 4) (hr : RR G V) (s : freedom G V v = 1) :
    let W := nbr G V v
    let D := missing G (V.erase v) W
    (∀ p q, AlgebraicGeneric p → Equivalent (restrict G V) 2 p q →
      (changedPairs W p q).Nonempty →
      (∃ L R I, Partition W L R I ∧ D ⊆ cross L R ∧ changedPairs W p q = cross L R) ∨
        Bv G V v) ∧
    (Bv G V v → D = pairs W ∧ ¬ GGR G V) ∧
    ((¬ ∃ L R I, Partition W L R I ∧ D ⊆ cross L R) →
      (GGR G V ↔ ¬ Bv G V v ∧ GGR (fill G {v}) (V.erase v))) := by
  obtain ⟨branch, obstruction, converse⟩ := dichotomy G V v ⟨⟨hv, hc, hr, s.le⟩, s⟩
  refine ⟨?_, obstruction, converse⟩
  intro p q hp he h
  rcases branch p q ⟨hp, he, h⟩ with ⟨L, R, I, ⟨part, sub⟩, eq⟩ | b
  · exact .inl ⟨L, R, I, part, sub, eq⟩
  · exact .inr b

-- Theorem 4. All motions are affine on the five points, some are nontrivial there.
example (p : Config n 4) (hp : AlgebraicGeneric p) (S : Finset (Fin n)) (hs : S.card = 5) :
    let condition := (∀ q, Motion G p q → AffineOn S p q) ∧
      ∃ q, Motion G p q ∧ ¬ TrivialOn S p q
    (condition ↔ (∃ D, CommonFour G univ S D) ∧ (missing G univ S).Nonempty) ∧
    (condition → OneDimOn {q | Motion G p q} S p ∧ missing G univ S = pairs S) :=
  affineFive G p hp S hs

-- Theorem 11. Uniqueness concerns the four vertices, independently of the shell.
example (hv : v ∈ V) (hc : Conn G V 4) (hr : RR G V) (deg : (nbr G V v).card = 5) :
    let U := V.erase v
    let W := nbr G V v
    ((freedom G V v = 1 ∧ Bv G V v) ↔ ∃ (A : Finset (Fin n)) (L : Blocks n),
      A ⊆ U \ W ∧ A.card = 4 ∧ Shell U 2 L ∧
      (∀ X ∈ L, (X ∩ A).card ≤ 1 ∧ (X ∩ W).card ≤ 1) ∧
      edges G U ⊆ cross A W ∪ covered L ∧
      20 + value U L - ((covered L ∩ cross A W).card : ℤ) = capacity U - 1) ∧
    ((freedom G V v = 1 ∧ Bv G V v) → ¬ GGR G V ∧ ∃! A, CommonFour G U W A) :=
  special G V v hv hc hr deg

-- Theorems 13 and 14.
example (hv : v ∈ V) (hc : Conn G V 4) (hr : RR G V) (s : freedom G V v = 1)
    (b : Bv G V v) (hg : GGR (fill G {v}) (V.erase v)) : K55 G V :=
  collapse G V v ⟨⟨hv, hc, hr, s.le⟩, s⟩ b hg

example (hv : v ∈ V) (hc : Conn G V 4) (hr : RR G V) (s : freedom G V v = 1)
    (p q : Config n 3) (hp : AlgebraicGeneric p) (he : Equivalent (restrict G V) 2 p q)
    (change : (changedPairs (nbr G V v) p q).Nonempty)
    (plane : DifferencePlane (nbr G V v) p q) : ¬ GGR (fill G {v}) (V.erase v) :=
  mirrorExclusion G V v ⟨⟨hv, hc, hr, s.le⟩, s⟩ p q ⟨hp, he, change⟩ plane

-- Grouped form of Theorem 17 and the five-connectivity consequence (Theorem 18).
example (hc : Conn G V 4) (hr : RR G V) :
    10 + (∑ j ∈ (V.image (freedom G V)).filter (3 ≤ ·), (j-2) * freedomCount G V j)
      ≤ 2 * freedomCount G V 0 + freedomCount G V 1 :=
  freedomCounts hc hr

example (hc : Conn G V 5) : GGR G V ↔ RR G V ∧ ¬ K55 G V :=
  fiveConnected G V hc

-- Simultaneous cancellation following Theorem 19, for arbitrary roots and basis.
example (big : 5 ≤ V.card) (hr : RR G V) (W : Finset (Fin n)) (sub : W ⊆ V)
    (size : W.card = 4) (B : Pairs n) (b : Signed.Basis G V B) :
    Signed.Cancel G V B (V \ W) ↔ K55 G V ∨
      ∃ L : Blocks n, 2 ≤ L.length ∧ Shell V 3 L ∧
        edges G V ⊆ covered L ∧ value V L = capacity V :=
  signed_obstruction big hr sub size b

end Paper

end Euclidean3Check
