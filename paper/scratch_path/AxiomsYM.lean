-- Scratch for paper/path_2026-11-20.md: #print axioms on the intake modules of plans_2026-11-17/ym_gap_newer,
-- as built by that folder's test.sh into .lake/intake_build_ymnewer (oleans checked newer than their sources).
-- Run (repository root): lake env sh -c "LEAN_PATH=$PWD/.lake/intake_build_ymnewer:\$LEAN_PATH:$PWD/.lake/intake_build_ympencil:$PWD/.lake/intake_build:$PWD/.lake/intake_ym LEAN_NUM_THREADS=4 lean paper/scratch_path/AxiomsYM.lean"
import GoldenTree
import TreeFoldDoor
import GoldenArithmetic
import E8Block
import Level23
import Flip167
import Level167Curves
import HolonomyTrace
import LinkHolonomy
import WindingCopies
import KerrOrbits
import PlaquetteCell
import FrobeniusPoints
#print axioms YangMills.GoldenTree.golden_fold
#print axioms YangMills.GoldenTree.sqrt_eq_one_sub_iff
#print axioms YangMills.GoldenTree.golden_gap
#print axioms YangMills.GoldenTree.three_rpow_goldenSigma
#print axioms RH.YMGapNewer.tree_internal_contracts
#print axioms RH.YMGapNewer.zeta_ne_zero_of_tree_fold
#print axioms YangMills.GoldenTree.golden_gap_eq_regulator
#print axioms YangMills.GoldenTree.golden_residue_eq_dedekind
#print axioms YangMills.GoldenTree.golden_residue_eq_LFunction
#print axioms YangMills.E8Block.Ico.three_term
#print axioms YangMills.E8Block.Ico.A_up_mul_A_down
#print axioms YangMills.E8Block.Ico.N_nonneg
#print axioms YangMills.E8Block.Ico.par_up
#print axioms YangMills.E8Block.Ico.perp_up
#print axioms YangMills.E8Block.Ico.N_eq_par_mul_perp
#print axioms YangMills.E8Block.Ico.mul_phi
#print axioms YangMills.Level23.rate23_eq
#print axioms YangMills.Flip167.rate_three_eq
#print axioms YangMills.Flip167.odd_two_contracts
#print axioms YangMills.Level167.level167_two_flipOdd_iterate
#print axioms YangMills.Level167.level167_two_kappa_lt
#print axioms YangMills.Level167.flip167_is_frobenius
#print axioms YangMills.HolonomyTrace.Letters.z_mul_le
#print axioms YangMills.re_trace_phased_pow_le
#print axioms YangMills.index_pair_term_nonneg
#print axioms YangMills.WindingCopies.winding_trace
#print axioms YangMills.WindingCopies.winding_le_copies
#print axioms YangMills.WindingCopies.prime_no_fold
#print axioms YangMills.KerrOrbits.cubic_form
#print axioms YangMills.KerrOrbits.ladder_ge_four
#print axioms YangMills.KerrOrbits.horizon_factor
#print axioms YangMills.KerrOrbits.photonOrbit_of_angle
#print axioms YangMills.KerrOrbits.extremal_meet
#print axioms YangMills.PlaquetteCell.fanoLine_card
#print axioms YangMills.PlaquetteCell.card_union_two_plaquettes
#print axioms YangMills.PlaquetteCell.spatial_split
#print axioms YangMills.FrobeniusPoints.points_two
#print axioms YangMills.FrobeniusPoints.points_1728
#print axioms YangMills.E8Block.Ico.N_up
#print axioms YangMills.Flip167.golden_bound_three
