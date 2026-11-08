import V304Final

-- Public source types and literal intended definitions; endpoint types checked below.
#check @DesertTargetAudit.V304.ColumnRep
#check @DesertTargetAudit.V304.DualAdmissible
#check @DesertTargetAudit.V304.dualValue
#check @DesertTargetAudit.V304.smoothKernel
#check @DesertTargetAudit.V304.eta
#check @DesertTargetAudit.V304.smallScale
#check @DesertTargetAudit.V304.scaleCut
#check @DesertTargetAudit.V304.evenSquarefree
#check @DesertTargetAudit.V304.center
#check @DesertTargetAudit.V304.radius
#check @DesertTargetAudit.V304.tent
#check @DesertTargetAudit.V304.test
#check @DesertTargetAudit.V304.columnRep_mobiusLift
#check @DesertTargetAudit.V304.dualValue_eq_columns
#check @DesertTargetAudit.V304.dualValue_le_cost
#check @DesertTargetAudit.V304.dualValue_eq_jump
#check @DesertTargetAudit.V304.dualAdmissible_of_bounds
#check @DesertTargetAudit.V304.smoothKernel_eq
#check @DesertTargetAudit.V304.profile_mean_two
#check @DesertTargetAudit.V304.profile_V_two
#check @DesertTargetAudit.V304.profile_eta_closed_form
#check @DesertTargetAudit.V304.profile_poly_pos
#check @DesertTargetAudit.V304.eta_pos
#check @DesertTargetAudit.V304.profile_h
#check @DesertTargetAudit.V304.profile_H
#check @DesertTargetAudit.V304.profile_blk_card
#check @DesertTargetAudit.V304.profile_h_nonneg
#check @DesertTargetAudit.V304.profile_H_nonneg
#check @DesertTargetAudit.V304.profile_h_le
#check @DesertTargetAudit.V304.profile_H_le
#check @DesertTargetAudit.V304.profile_smoothKernel_form
#check @DesertTargetAudit.V304.profile_log_sub_le
#check @DesertTargetAudit.V304.smoothKernel_difference
#check @DesertTargetAudit.V304.profile_zeroExt_eq
#check @DesertTargetAudit.V304.entry_positive
#check @DesertTargetAudit.V304.nat_straddle_iff_div
#check @DesertTargetAudit.V304.center_eq_iff_straddle
#check @DesertTargetAudit.V304.mul_center_lt
#check @DesertTargetAudit.V304.mul_center_le_sub_one
#check @DesertTargetAudit.V304.le_mul_center_add_one
#check @DesertTargetAudit.V304.ktildeZeroExt_center_eq_zero
#check @DesertTargetAudit.V304.center_succ_mem_Ico
#check @DesertTargetAudit.V304.upper_double_eq_center
#check @DesertTargetAudit.V304.cast_pred_div_lt_div
#check @DesertTargetAudit.V304.div_le_cast_pred_div_add_one
#check @DesertTargetAudit.V304.center_lt_div
#check @DesertTargetAudit.V304.div_le_center_add_one
#check @DesertTargetAudit.V304.upper_floor_lt_two_mul_div
#check @DesertTargetAudit.V304.two_mul_div_le_upper_floor_add_one
#check @DesertTargetAudit.V304.mem_evenSquarefree
#check @DesertTargetAudit.V304.mu_double_even
#check @DesertTargetAudit.V304.abs_mu_of_squarefree
#check @DesertTargetAudit.V304.abs_mu_evenSquarefree
#check @DesertTargetAudit.V304.mu_sq_of_squarefree
#check @DesertTargetAudit.V304.abs_mu_le_one
#check @DesertTargetAudit.V304.radius_nonneg
#check @DesertTargetAudit.V304.radius_le_center_div_two
#check @DesertTargetAudit.V304.tent_eq_zero_of_radius_le
#check @DesertTargetAudit.V304.tent_ne_zero_imp
#check @DesertTargetAudit.V304.tent_ne_zero_bounds
#check @DesertTargetAudit.V304.tent_ne_zero_closed_bounds
#check @DesertTargetAudit.V304.center_div_two_lt_of_tent_ne_zero
#check @DesertTargetAudit.V304.tent_zero
#check @DesertTargetAudit.V304.test_zero
#check @DesertTargetAudit.V304.tent_center
#check @DesertTargetAudit.V304.neg_mu_mul_tent_center
#check @DesertTargetAudit.V304.abs_tent_le_radius
#check @DesertTargetAudit.V304.abs_tent_le_sqrt
#check @DesertTargetAudit.V304.abs_tent_sub_le
#check @DesertTargetAudit.V304.evenSquarefree_card_lower
#check @DesertTargetAudit.V304.evenSquarefree_sum_inv_sqrt_lower
#check @DesertTargetAudit.V304.smallScale_pos
#check @DesertTargetAudit.V304.smallScale_le_one_div
#check @DesertTargetAudit.V304.smallScale_rpow_le
#check @DesertTargetAudit.V304.smallScale_error_budget
#check @DesertTargetAudit.V304.cube_bound_of_smallScale
#check @DesertTargetAudit.V304.scaleCut_le
#check @DesertTargetAudit.V304.scaleCut_cube_bound
#check @DesertTargetAudit.V304.scaleCut_ge_half
#check @DesertTargetAudit.V304.scaleCut_sqrt_lower
#check @DesertTargetAudit.V304.exists_scaleCut_threshold
#check @DesertTargetAudit.V304.smallScale_dilate_error
#check @DesertTargetAudit.V304.Jump.lowerTerm
#check @DesertTargetAudit.V304.Jump.upperTerm
#check @DesertTargetAudit.V304.Jump.smoothTerm
#check @DesertTargetAudit.V304.Jump.lowerSum
#check @DesertTargetAudit.V304.Jump.upperSum
#check @DesertTargetAudit.V304.Jump.smoothSum
#check @DesertTargetAudit.V304.Jump.kernel_difference_eq
#check @DesertTargetAudit.V304.Jump.mobiusLift_difference_eq
#check @DesertTargetAudit.V304.Jump.interior_dilate_le
#check @DesertTargetAudit.V304.Jump.smoothTerm_eq_zero_of_gt
#check @DesertTargetAudit.V304.Jump.smoothTerm_abs_le
#check @DesertTargetAudit.V304.Jump.smoothSum_abs_le
#check @DesertTargetAudit.V304.aggregate_unique
#check @DesertTargetAudit.V304.aggregate_test_eq_tent
#check @DesertTargetAudit.V304.aggregate_test_eq_zero
#check @DesertTargetAudit.V304.aggregate_cases
#check @DesertTargetAudit.V304.aggregate_envelope
#check @DesertTargetAudit.V304.aggregate_tent_le_gap
#check @DesertTargetAudit.V304.aggregate_tent_le_of_ne
#check @DesertTargetAudit.V304.aggregate_lipschitz
#check @DesertTargetAudit.V304.aggregate_dualAdmissible
#check @DesertTargetAudit.V304.aggregate_radius_sq
#check @DesertTargetAudit.V304.tent_mass_le
#check @DesertTargetAudit.V304.rpow_three_halves
#check @DesertTargetAudit.V304.scale_error_le
#check @DesertTargetAudit.V304.gain_from_main_error
#check @DesertTargetAudit.V304.one_le_x_of_cube_bound
#check @DesertTargetAudit.V304.sixty_four_le_center
#check @DesertTargetAudit.V304.one_le_radius
#check @DesertTargetAudit.V304.div_two_mul_le_center
#check @DesertTargetAudit.V304.div_four_mul_le_of_tent_ne_zero
#check @DesertTargetAudit.V304.tent_nat_mem_Icc
#check @DesertTargetAudit.V304.tent_nat_mem_Icc_two_mul
#check @DesertTargetAudit.V304.dilate_lt_eight_mul_of_tent_ne_zero
#check @DesertTargetAudit.V304.dilate_le_eight_mul_of_tent_ne_zero
#check @DesertTargetAudit.V304.lower_eq_of_tent_ne_zero
#check @DesertTargetAudit.V304.tent_lower_eq_zero_of_ne
#check @DesertTargetAudit.V304.upper_eq_two_mul_of_tent_ne_zero
#check @DesertTargetAudit.V304.tent_upper_eq_zero_of_ne_two_mul
#check @DesertTargetAudit.V304.Contribution.lowerSum_mul_tent_eq
#check @DesertTargetAudit.V304.Contribution.upperSum_mul_tent_eq_zero
#check @DesertTargetAudit.V304.Contribution.single_tent_contribution_eq
#check @DesertTargetAudit.V304.kernel_lipschitz_on_nat_block
#check @DesertTargetAudit.V304.smooth_tent_error_le
#check @DesertTargetAudit.V304.single_tent_gain
#check @DesertTargetAudit.V304.disjoint_sep_ordered
#check @DesertTargetAudit.V304.aggregate_hsep_of_cube_bound
#check @DesertTargetAudit.V304.actual_tent_dual_lower
#check @DesertTargetAudit.V304.actual_unequal_split_representation_cost_lower_bound
#check @DesertTargetAudit.V304.actual_unequal_split_repBounded_cost_lower_bound

#print DesertTargetAudit.V304.ColumnRep
#print DesertTargetAudit.V304.DualAdmissible
#print DesertTargetAudit.V304.dualValue
#print DesertTargetAudit.V304.smoothKernel
#print DesertTargetAudit.V304.eta
#print DesertTargetAudit.V304.smallScale
#print DesertTargetAudit.V304.scaleCut
#print DesertTargetAudit.V304.evenSquarefree
#print DesertTargetAudit.V304.center
#print DesertTargetAudit.V304.radius
#print DesertTargetAudit.V304.tent
#print DesertTargetAudit.V304.test
#print DesertTargetAudit.V304.profile_h
#print DesertTargetAudit.V304.profile_H
#print DesertTargetAudit.V304.Jump.lowerTerm
#print DesertTargetAudit.V304.Jump.upperTerm
#print DesertTargetAudit.V304.Jump.smoothTerm
#print DesertTargetAudit.V304.Jump.lowerSum
#print DesertTargetAudit.V304.Jump.upperSum
#print DesertTargetAudit.V304.Jump.smoothSum
#print DesertTargetAudit.UnequalSplit.splitPairs
#print DesertTargetAudit.UnequalSplit.rho
#print DesertTargetAudit.UnequalSplit.splitRow
#print DesertTargetAudit.UnequalSplit.ktildeZeroExt
#print DesertTargetAudit.UnequalSplit.RepBounded
#print DesertTargetAudit.UnequalSplit.mobiusLift
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.M0
#print DesertTargetAudit.V298.J0
#print DesertTargetAudit.V295.muAF
#print DesertTargetAudit.V298.Continuum.kappa

noncomputable section
open Finset
namespace DesertTargetAudit.V304
open UnequalSplit

example :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ c : ℕ × ℕ → ℝ, ColumnRep (2*x) c (ktildeZeroExt x 2) →
        c₁ * (x : ℝ) ^ (1 / 6 : ℝ) ≤
          ∑ p ∈ splitPairs (2*x), rho p.1 p.2 * |c p| :=
  actual_unequal_split_representation_cost_lower_bound

example :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ B : ℝ, RepBounded (2*x) B (mobiusLift (2*x) (ktildeZeroExt x 2)) →
        c₁ * (x : ℝ) ^ (1 / 6 : ℝ) ≤ B :=
  actual_unequal_split_repBounded_cost_lower_bound

end DesertTargetAudit.V304

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[
    `V304Definitions,
    `V304Dual,
    `V304Profile,
    `V304Geometry,
    `V304Count,
    `V304Scale,
    `V304Jump,
    `V304Aggregate,
    `V304GainAlgebra,
    `V304Separation,
    `V304Contribution,
    `V304Gain,
    `V304Disjoint,
    `V304Final]
  let isOwned := fun (n : Lean.Name) => ownedModules.contains (modOf n)
  let mut names : Array Lean.Name := #[]
  let mut used : Lean.NameSet := {}
  for (name, ci) in env.constants.toList do
    if isOwned name then
      names := names.push name
      for u in ci.getUsedConstantsAsSet.toList do
        if !isOwned u then
          used := used.insert u
  for modName in ownedModules do
    let count := (names.filter fun n => modOf n == modName).size
    Lean.logInfo m!"V304_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V304_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    let ax := String.intercalate ", " ((axioms.qsort Lean.Name.lt).toList.map toString)
    Lean.logInfo m!"V304_AXIOMS declaration={name} axioms=[{ax}]"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V304_DIRECT declaration={u} module={modOf u}"
