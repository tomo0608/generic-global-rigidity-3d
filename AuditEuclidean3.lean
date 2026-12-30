import Rigidity.Euclidean3
import Lean.Util.CollectAxioms

/-! Check the dependencies of every safe kernel declaration from the Euclidean
modules, including private helpers. The two namespaces of open propositions
are printed separately. A conditional theorem can pass the axiom check. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut decls := #[]
  let mut modules : Nat := 0
  for idx in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[idx]!
    if name.toString.startsWith "Rigidity.Euclidean3" then
      modules := modules + 1
      for d in env.header.moduleData[idx]!.constNames do
        if let some info := env.checked.get.find? d then
          unless info.isUnsafe do decls := decls.push d
  unless modules > 0 && decls.size > 0 do
    throwError "no Euclidean modules in the import graph"
  let action : CollectAxioms.M Unit := decls.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
      throwError "unexpected axiom: {ax}"
  logInfo m!"Checked {modules} Euclidean modules including private declarations"
  logInfo m!"Axioms: {state.axioms.map Name.toString |>.qsort (· < ·)}"

open Rigidity.E3
#print Source.jt11
#print Source.jt12
#print Source.jt42
#print Source.jt44
#print Source.cjt45
#print Source.cjt63
#print Source.hendrickson
#print Source.survey48
#print Source.ghtRank
#print Source.ght44
#print Source.k55
#print Source.cgt210
#print Source.dbt32
#print Statement.torsoCriterion
#print Statement.elimination
#print Statement.dichotomy
#print Statement.affineFive
#print Statement.special
#print Statement.collapse
#print Statement.mirrorExclusion
#print Statement.freedomSum
#print Statement.fiveConnected
#print Statement.coverCriterion
#print DistanceBranches
#print MovingBranches
#print ConstantBranch
#print FiveForward
#check generic_scale
#check normalized_generic
#check fixed_iff_closed
#check affine_five
#check constant_of_five
#check distance_of_five
#check Bv.constant
#check Bv.unique
#check nine_skew
#check CommonFour.no_side
#check CommonFour.one_dim
#check affineFive_iff
#check no_type_a
#check dichotomy_of_forward
#check star_upper
#check singles_cross
#check special_forward
#check special_reverse
#check special_of_flats
#check cross_rank
#check Attained.paste
#check Attained.shared
#check shell_attained
#check hinge_lower
#check hinges_upper
#check no_blocks
#check nil_k55
#check collapse_of_flats
#check CoverLift.lift_torso
#check CoverTest.connected
#check CoverTest.torso_condition
#check cover_of_flats
#check five_of_flats
#check main_of_flats
#check mirror_exclusion
#check Flat.simplicial
#print CyclicCliques
#check jt12_iff_cyclic
#check jt12_iff_flats
#check Gale.positive_stress
#check kernel_section
#check Stress.section_at
#check MaxStress.open_stable
#print StressNecessity
#check cgt_of_necessity
#check GHT.Parameterized.linear_image
#check GHT.Parameterized.regular
#check GHT.fiber_compact
#check GHT.slice
#check orbit_crossing
#check GHT.Parameterized.maximal
#check GHT.necessity
#check cgt210
#check ghtRank
#check ght44
#check hendrickson3
#check survey48_unconditional
#check main_of_sequence
#check cyclic_cliques
#check jt12_of_jt44
#check main_of_star
#check Queries.bound
#check Queries.correct
#check Queries.reduction
#check small_global
#check pick_circuit
#check Signed.exists_basis
#check Signed.normal_exists
#check Signed.cancellation_iff
#check Signed.obstruction_iff
#check Signed.Normal.spans
#print Signed.Cancel
#check Signed.denominator_ne
#check Signed.polynomial_eval
#check Signed.cancellation
#check Signed.signed_obstruction
#check cgt_iff_ghtRank
#check Stress.zero_diagonal
#check Bv.not_global
#check dichotomy_from_five
#check elimination_from_five
#check Star.plane
#check Star.two_rows
#check Star.rectangle
#check moving_branches
#check rigid_deletion
#check rigid_peel
#check witness_one
#check witness_missing
#check distance_branches
#check GGR.connected
#check jt42
#check clique_rank
#check GGR.rigid
#check freedomSum
#check five_choices
#check GGR.torso
#check restore
#check euclidean_matroid
#check local_cover_bound
#check jt12_forward
#check jt12_from_maximality
#check jt11_of_sequence
#check euclidean_clique_formula
#check affine_one_dim
#check pinned_zero
#check k55
#check Twist.near
#check k55_of_cgt
#check extend_derivation
#check differential_image
#check Stress.transfer
#check MinimalShared.unique
#check MaxStress.unique
#check MinimalShared.generic
#check MaxStress.generic
#check max_stress_sufficient
#check shared_sufficient
#check ghtRank_of_cgt
#check ght44_of_cgt
#check hendrickson_of_cgt
#check survey48
#check survey48_from_stresses
#check necessary_cover_and_torsos
#check torso_from_stresses
#check five_from_cover
#check jt44
#check jt12
#check jt11
#check flats
#check special
#check collapse
#check mirrorExclusion
#check cofactor_le
#check FiveProof.forward
#check affineFive
#check dichotomy
#check elimination
#check torsoCriterion
#check fiveConnected
#check coverCriterion
#check global_iff_torsos
#check global_iff_cover
#check signed_obstruction
#check rank_queries
#print axioms global_iff_torsos
#print axioms global_iff_cover
#print axioms signed_obstruction
#print axioms rank_queries
#check Block.scalar_dim
#check Block.Scaled.upper
#check Cofactor.cjt45_of_equal
#check Cofactor.cjt63_of_equal
#check Mirror.Aligned.stationary_derivative
#check freedomCounts
#check Machine.sound
#print Cofactor.LocalBound
#check Cofactor.compare
#check Cofactor.clique_full
#check Cofactor.saturate
#check rank_grid
#check Block.five_drop
#check Block.maximum
#check Block.coefficients
#check Block.eval_dim
#print axioms Block.maximum
#check Cofactor.local_bound
#check cofactor_eq
#check cjt45
#check cjt63
#print axioms cjt45
#print axioms cjt63
#print Block.pencil
#print Block.tensorRank
#check Block.rational_rank
#check Block.embed_commute
#check Block.tensor_witness
#check Block.tensor_maximum
#print axioms Block.tensor_maximum
#check Machine.sound_output
#check PC.graph_rank
#check PC.cyclic_dvd
#check PC.roundBlock_step
#check PC.roundTensor_step
#check PC.dimension_gap
#check PC.compress_keep
#check Poly.Computes.machine
#check Poly.Computes.iterate
#check Poly.Computes.unary
#print axioms PC.roundTensor_step
#check PC.boost_spec
#check PC.pcRank_attained
#print axioms PC.pcRank_attained
#check PC.simultaneous_rank
#check PC.pcRank_polynomial_witness
#print axioms PC.pcRank_polynomial_witness
#check Poly.Computes.flatMapRange
#check Poly.convert_graph_length
#check Poly.convert_polytime
#check Poly.convert_rank
#check Poly.dbt32_of_pencil
#print axioms Poly.dbt32_of_pencil
#check PC.pcRank_common
#check PC.System.rowRank_submod
#check PC.System.greedyRows_spec
#check PC.System.pcRank_inflate
#check PC.pivot_exists
#check PC.schur_grid_iff
#check PC.System.normal_gain_iff
#check PC.System.probe_iff
#check PC.System.advance_spec
#print axioms PC.System.probe_iff
#print axioms PC.System.advance_spec
#check PC.pivotSearch
#check PC.PivotSearch.rank_tests
#check PC.System.realize_rank
#check PC.System.tryNext_spec
#check PC.System.runRank_spec
#print axioms PC.System.runRank_spec
#check Poly.ComputesBin.mul
#check Poly.ComputesBin.ifLt
#print axioms Poly.ComputesBin.mul
#check PC.System.word_of_power
#check PC.word_shift_nonzero
#check PC.System.history_rank
#check PC.System.frontier_small
#check PC.System.frontier_hit
#check PC.PowerTest.liftClass_solves
#check PC.threeTests_solves
#check PC.System.algorithm_spec
#check PC.graph_algorithm
#print axioms PC.graph_algorithm
#check Poly.ComputesBin.gcd
#check Poly.ComputesRat.div
#check Poly.ComputesRat.sumRange
#print axioms Poly.ComputesRat.sumRange
#check Poly.mulWords_polytime
#check Poly.pivot_spec
#check PC.Elimination.rank_update
#check PC.Elimination.Invariant.height_le
#check Poly.elimRank_correct
#check Poly.elim_polytime
#check Poly.rational_rank
#print axioms Poly.rational_rank
#check PC.rationalSelect_spec
#print axioms PC.rationalSelect_spec
#print localRankAlgorithm
#print globalAlgorithm
#check global_algorithm
#print axioms global_algorithm
#check Poly.ComputesNat.search3
#check Poly.paramEntry_eq
#check Poly.tableScore_eq
#check Poly.selectTables_eq
#check Poly.computes_selectTables
#print axioms Poly.computes_selectTables
#check Poly.roundTables_bound
#check Poly.roundTables_spec
#check Poly.computes_roundTables
#print axioms Poly.roundTables_spec
#print axioms Poly.computes_roundTables
#check Poly.tensorScore_eq
#check Poly.computes_tensorScore
#print axioms Poly.computes_tensorScore
#check Poly.ComputesDims.shape
#check Poly.ComputesDims.stepSizes
#check Poly.stepDown_sizes
#print axioms Poly.ComputesDims.stepSizes
#check torso_torso
#print axioms torso_torso
#check Poly.splitScore
#check Poly.padTriple_score
#check Poly.roundTriple_spec
#check Poly.roundTriple_gain
#check Poly.roundTriple_bound
#check Poly.computes_roundTriple
#print axioms Poly.roundTriple_spec
#print axioms Poly.computes_roundTriple
#check Poly.pivotMinor_ne
#check Poly.computes_pivotTable
#check Poly.inverseWords_correct
#check Poly.inverseWords_polytime
#print axioms Poly.inverseWords_correct
#print axioms Poly.inverseWords_polytime
#check Poly.boostState_spec
#check Poly.computes_boostState
#check Poly.rankStates_correct
#check Poly.computes_rankStates
#check Poly.normalizeScore
#check Poly.computes_normalizeTriple
#check Poly.tensorScore_inflate
#check Poly.computes_joinTriple
#check Poly.computes_matrixPower
#check Poly.toMatrix_matrixPower
#check Poly.queryHit_iff_tableHit
#check Poly.dbt32_of_tableRank
#print Poly.PowerRoutine.Runs
#print Poly.PowerRoutine.Solves
#check Poly.PowerRoutine.Solves.above
#check Poly.PowerRoutine.Runs.probe
#check Poly.dbt32_of_power
#print axioms Poly.dbt32_of_power
#check Poly.PowerRoutine.empty_runs
#check Poly.PowerRoutine.empty_solves
#check Poly.hitScore_pos
#check Poly.computes_hitScore
#print axioms Poly.PowerRoutine.empty_solves
#print axioms Poly.computes_hitScore

#check quadratic_queries
#print axioms quadratic_queries
#check quadratic_algorithm
#print axioms quadratic_algorithm
