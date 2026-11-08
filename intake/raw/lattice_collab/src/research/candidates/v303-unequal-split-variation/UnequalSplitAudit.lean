import UnequalSplitReassembly

-- All public source types and actual definitions; exact TARGETS checks below.
#check @DesertTargetAudit.UnequalSplit.splitPairs
#check @DesertTargetAudit.UnequalSplit.rho
#check @DesertTargetAudit.UnequalSplit.splitRow
#check @DesertTargetAudit.UnequalSplit.totalVariation
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt
#check @DesertTargetAudit.UnequalSplit.prefixInd
#check @DesertTargetAudit.UnequalSplit.prefixRow
#check @DesertTargetAudit.UnequalSplit.RepBounded
#check @DesertTargetAudit.UnequalSplit.mobiusLift
#check @DesertTargetAudit.UnequalSplit.mem_splitPairs
#check @DesertTargetAudit.UnequalSplit.mk_mem_splitPairs
#check @DesertTargetAudit.UnequalSplit.splitPairs_mono
#check @DesertTargetAudit.UnequalSplit.rho_nonneg
#check @DesertTargetAudit.UnequalSplit.one_le_rho
#check @DesertTargetAudit.UnequalSplit.rho_symm
#check @DesertTargetAudit.UnequalSplit.rho_le_sqrt
#check @DesertTargetAudit.UnequalSplit.rho_le_sqrt_of_add_le
#check @DesertTargetAudit.UnequalSplit.rho_le_min
#check @DesertTargetAudit.UnequalSplit.rho_le_left
#check @DesertTargetAudit.UnequalSplit.rho_le_right
#check @DesertTargetAudit.UnequalSplit.prefixInd_eq_one
#check @DesertTargetAudit.UnequalSplit.prefixInd_zero_right
#check @DesertTargetAudit.UnequalSplit.prefixInd_zero_left
#check @DesertTargetAudit.UnequalSplit.prefixInd_of_gt
#check @DesertTargetAudit.UnequalSplit.prefixInd_nonneg
#check @DesertTargetAudit.UnequalSplit.prefixInd_le_one
#check @DesertTargetAudit.UnequalSplit.prefixInd_sub_prefixInd
#check @DesertTargetAudit.UnequalSplit.prefixRow_symm
#check @DesertTargetAudit.UnequalSplit.prefixRow_zero_right
#check @DesertTargetAudit.UnequalSplit.prefixRow_zero_left
#check @DesertTargetAudit.UnequalSplit.prefixRow_zero_mid
#check @DesertTargetAudit.UnequalSplit.prefixRow_of_gt
#check @DesertTargetAudit.UnequalSplit.prefixRow_eq_zero_of_mem_splitPairs
#check @DesertTargetAudit.UnequalSplit.prefixRow_pred_one
#check @DesertTargetAudit.UnequalSplit.abs_prefixRow_le_one
#check @DesertTargetAudit.UnequalSplit.RepBounded.nonneg
#check @DesertTargetAudit.UnequalSplit.RepBounded.apply_zero
#check @DesertTargetAudit.UnequalSplit.RepBounded.apply_of_gt
#check @DesertTargetAudit.UnequalSplit.RepBounded.zero_zero
#check @DesertTargetAudit.UnequalSplit.RepBounded.congr
#check @DesertTargetAudit.UnequalSplit.RepBounded.mono_bound
#check @DesertTargetAudit.UnequalSplit.RepBounded.zero
#check @DesertTargetAudit.UnequalSplit.RepBounded.mono_L
#check @DesertTargetAudit.UnequalSplit.RepBounded.single
#check @DesertTargetAudit.UnequalSplit.RepBounded.single_le
#check @DesertTargetAudit.UnequalSplit.RepBounded.smul
#check @DesertTargetAudit.UnequalSplit.RepBounded.neg
#check @DesertTargetAudit.UnequalSplit.RepBounded.add
#check @DesertTargetAudit.UnequalSplit.RepBounded.sub
#check @DesertTargetAudit.UnequalSplit.RepBounded.finset_sum
#check @DesertTargetAudit.UnequalSplit.RepBounded.finset_sum_le
#check @DesertTargetAudit.UnequalSplit.prefixRow_of_lt
#check @DesertTargetAudit.UnequalSplit.mobiusLift_zero
#check @DesertTargetAudit.UnequalSplit.mobiusLift_of_le
#check @DesertTargetAudit.UnequalSplit.sum_prefixInd_mul
#check @DesertTargetAudit.UnequalSplit.prefixRow_dictionary
#check @DesertTargetAudit.UnequalSplit.mobiusLift_inversion
#check @DesertTargetAudit.UnequalSplit.universal_of_repBounded
#check @DesertTargetAudit.UnequalSplit.mem_blk_nat
#check @DesertTargetAudit.UnequalSplit.blk_nat_eq_Ico
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt_eq_of_mem
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt_eq_zero_of_lt
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt_eq_zero_of_ge
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt_zero
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt_support
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt_one
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt_sum_zero
#check @DesertTargetAudit.UnequalSplit.totalVariation_eq_boundary_jumps
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt_variation_eq
#check @DesertTargetAudit.UnequalSplit.ktildeZeroExt_variation_le
#check @DesertTargetAudit.UnequalSplit.centeredPrefix
#check @DesertTargetAudit.UnequalSplit.centeredPrefix_zero_right
#check @DesertTargetAudit.UnequalSplit.centeredPrefix_self
#check @DesertTargetAudit.UnequalSplit.centeredPrefix_zero_repBounded
#check @DesertTargetAudit.UnequalSplit.centeredPrefix_self_repBounded
#check @DesertTargetAudit.UnequalSplit.euclideanStageSum
#check @DesertTargetAudit.UnequalSplit.euclideanStageSum_eq
#check @DesertTargetAudit.UnequalSplit.centeredPrefix_eq_stage
#check @DesertTargetAudit.UnequalSplit.euclideanStageSum_repBounded
#check @DesertTargetAudit.UnequalSplit.centeredPrefix_step
#check @DesertTargetAudit.UnequalSplit.centeredPrefix_repBounded
#check @DesertTargetAudit.UnequalSplit.dilationLength
#check @DesertTargetAudit.UnequalSplit.dilationMass
#check @DesertTargetAudit.UnequalSplit.centeredDilation
#check @DesertTargetAudit.UnequalSplit.dil_le_pred_of_lt
#check @DesertTargetAudit.UnequalSplit.one_le_dilationLength
#check @DesertTargetAudit.UnequalSplit.centeredDilation_support
#check @DesertTargetAudit.UnequalSplit.centeredDilation_sum_zero
#check @DesertTargetAudit.UnequalSplit.dil_telescope
#check @DesertTargetAudit.UnequalSplit.dil_abs_step_le
#check @DesertTargetAudit.UnequalSplit.dil_partial_le
#check @DesertTargetAudit.UnequalSplit.dilation_variation_le
#check @DesertTargetAudit.UnequalSplit.dil_Icc_eq_range
#check @DesertTargetAudit.UnequalSplit.dil_block_sum
#check @DesertTargetAudit.UnequalSplit.dil_shift_le
#check @DesertTargetAudit.UnequalSplit.dil_sub_sub_abs_le
#check @DesertTargetAudit.UnequalSplit.dil_spike_step
#check @DesertTargetAudit.UnequalSplit.dilationMass_abs_le
#check @DesertTargetAudit.UnequalSplit.centeredDilation_variation_le
#check @DesertTargetAudit.UnequalSplit.mobiusLift_eq_centered
#check @DesertTargetAudit.UnequalSplit.sum_Ico_backward_difference
#check @DesertTargetAudit.UnequalSplit.sum_Icc_eq_endpoint_add_weighted_difference
#check @DesertTargetAudit.UnequalSplit.supported_prefix_expansion
#check @DesertTargetAudit.UnequalSplit.zero_sum_centeredPrefix_expansion
#check @DesertTargetAudit.UnequalSplit.zero_sum_repBounded_internalVariation
#check @DesertTargetAudit.UnequalSplit.zero_sum_repBounded_totalVariation
#check @DesertTargetAudit.UnequalSplit.reciprocal_sqrt_step
#check @DesertTargetAudit.UnequalSplit.sum_reciprocal_sqrt_range_le
#check @DesertTargetAudit.UnequalSplit.sum_reciprocal_sqrt_Ico_le
#check @DesertTargetAudit.UnequalSplit.sqrt_dilationLength_le
#check @DesertTargetAudit.UnequalSplit.sum_sqrt_dilationLength_le
#check @DesertTargetAudit.UnequalSplit.reassembly_totalVariation_nonneg
#check @DesertTargetAudit.UnequalSplit.mobiusLift_repBounded_twentyfour
#check @DesertTargetAudit.UnequalSplit.universal_unequal_split_representation_bound
#check @DesertTargetAudit.UnequalSplit.actual_unequal_split_representation_variation_bound

#print DesertTargetAudit.UnequalSplit.splitPairs
#print DesertTargetAudit.UnequalSplit.rho
#print DesertTargetAudit.UnequalSplit.splitRow
#print DesertTargetAudit.UnequalSplit.totalVariation
#print DesertTargetAudit.UnequalSplit.ktildeZeroExt
#print DesertTargetAudit.UnequalSplit.prefixInd
#print DesertTargetAudit.UnequalSplit.prefixRow
#print DesertTargetAudit.UnequalSplit.RepBounded
#print DesertTargetAudit.UnequalSplit.mobiusLift
#print DesertTargetAudit.UnequalSplit.centeredPrefix
#print DesertTargetAudit.UnequalSplit.euclideanStageSum
#print DesertTargetAudit.UnequalSplit.dilationLength
#print DesertTargetAudit.UnequalSplit.dilationMass
#print DesertTargetAudit.UnequalSplit.centeredDilation
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.M0
#print DesertTargetAudit.V298.J0
#print DesertTargetAudit.V295.muAF

noncomputable section
open Finset
namespace DesertTargetAudit.UnequalSplit

example
    (L : ℕ) (hL : 4 ≤ L) (heven : Even L) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0)
    (hk1 : k 1 = 0)
    (hsum : ∑ n ∈ Finset.Ico 1 L, k n = 0) :
    ∃ c : ℕ × ℕ → ℝ,
      (∀ p ∉ splitPairs L, c p = 0) ∧
      (∀ d : ℕ, 0 < d →
        ∑ p ∈ splitPairs L, c p * splitRow p.1 p.2 d = k d) ∧
      (∑ p ∈ splitPairs L, rho p.1 p.2 * |c p| ≤
        12 * (2 + 4 / Real.log 2) * (L : ℝ) * totalVariation L k) :=
  universal_unequal_split_representation_bound L hL heven k hsupp hk1 hsum

example
    (x w : ℕ) (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ∃ c : ℕ × ℕ → ℝ,
      (∀ p ∉ splitPairs (w * x), c p = 0) ∧
      (∀ d : ℕ, 0 < d →
        ∑ p ∈ splitPairs (w * x), c p * splitRow p.1 p.2 d = ktildeZeroExt x w d) ∧
      (∑ p ∈ splitPairs (w * x), rho p.1 p.2 * |c p| ≤
        12 * (2 + 4 / Real.log 2) * (w : ℝ) *
          (3 * V298.J0 + 2 * V298.M0) * Real.sqrt (x : ℝ)) :=
  actual_unequal_split_representation_variation_bound x w hx hw

end DesertTargetAudit.UnequalSplit

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[
    `UnequalSplitDefinitions,
    `UnequalSplitPrefix,
    `UnequalSplitDictionary,
    `UnequalSplitActualKernel,
    `UnequalSplitEuclidean,
    `UnequalSplitDilations,
    `UnequalSplitVariation,
    `UnequalSplitReassembly]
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
    Lean.logInfo m!"V303_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V303_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    let ax := String.intercalate ", " ((axioms.qsort Lean.Name.lt).toList.map toString)
    Lean.logInfo m!"V303_AXIOMS declaration={name} axioms=[{ax}]"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V303_DIRECT declaration={u} module={modOf u}"
