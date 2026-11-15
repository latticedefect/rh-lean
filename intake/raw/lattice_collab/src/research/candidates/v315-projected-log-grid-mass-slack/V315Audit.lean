import V315SignedSlack

noncomputable section
open Finset
open scoped BigOperators
namespace DesertTargetAudit.V315

example : ∀ (_x _w : ℝ),
    Finset ℕ := @interior

example : ∀ (_x _w : ℝ),
    ℝ := @logWeightMass

example : ∀ {w : ℝ} (_hw : w = 2 ∨ w = 4),
    2 ≤ w ∧ w ≤ 4 := @two_width_bounds

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    3 ≤ (V282.blk x w).card := @two_width_card

example : ∀ {x w : ℝ} (_hw : w = 2 ∨ w = 4),
    (⌈w * x⌉₊ : ℝ) ≤ w * (⌈x⌉₊ : ℝ) := @two_width_ceil

example : ∀ {x w : ℝ} (_hc : 2 ≤ (V282.blk x w).card),
    logWeightMass x w = V314.logSlope (V282.kW x w) (⌈w * x⌉₊ - 2) -
      V314.logSlope (V282.kW x w) ⌈x⌉₊ := @logWeightMass_eq_endpoint

example : ∀ {x w : ℝ}
    (_hc : (V282.blk x w).card ≤ 2),
    logWeightMass x w = 0 := @logWeightMass_zero_of_card_le_two

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hw : w ≤ 16)
    (_hc : 3 ≤ (V282.blk x w).card),
    0 < logWeightMass x w := @logWeightMass_pos

example : ∀ (x w : ℝ),
    0 ≤ V312.halfMass x w := @halfMass_nonneg

example : ∀ (x w : ℝ),
    0 ≤ V312.recipMass x w := @recipMass_nonneg

example : ∀ {x : ℝ} (w : ℝ) (_hx : 0 < x),
    V312.halfMass x w ≤ (V282.blk x w).card / Real.sqrt (⌈x⌉₊ : ℝ) := @halfMass_le_card_div_sqrt

example : ∀ (x w : ℝ) (n : ℕ),
    V282.kW x w n = V312.halfMass x w / n - V312.recipMass x w / Real.sqrt n := @kW_eq_recip

example : ∀ (H Q a b : ℝ) (_ha : 0 < a) (_hb : 0 < b),
    (H / b^2 - Q / b) - (H / a^2 - Q / a) =
      (b - a) * (Q * a * b - H * (a + b)) / (a^2 * b^2) := @recip_kernel_difference

example : ∀ {x w : ℝ} (_hx : 0 < x) {n : ℕ}
    (_hn : 1 ≤ n) (_hupper : (n + 1 : ℕ) ≤ 4 * ⌈x⌉₊),
    V282.kW x w (n + 1) ≤ V282.kW x w n := @kW_adjacent_nonincreasing

example : ∀ {n : ℕ} (_hn : 1 ≤ n),
    1 / (n + 1 : ℕ) ≤ V314.logStep n := @logStep_lower

example : ∀ (x w : ℝ) {n : ℕ} (_hn : 1 ≤ n),
    -V314.logSlope (V282.kW x w) n ≤ V312.halfMass x w / n := @neg_logSlope_le_halfMass_div

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    0 < logWeightMass x w ∧ logWeightMass x w ≤ (w - 1) / Real.sqrt x := @logWeightMass_bounds

example : ∀ {x w : ℝ} (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4),
    0 < logWeightMass x w * Real.sqrt x ∧ logWeightMass x w * Real.sqrt x ≤ w - 1 := @logWeightMass_mul_sqrt_bounds

example : ∀ (_x _w _sigma _M : ℝ) (_g : ℕ → ℝ) (_n : ℕ),
    ℝ := @componentSlack

example : ∀ (_x _w _sigma _M : ℝ) (_g : ℕ → ℝ),
    ℝ := @totalSlack

example : ∀ (x w _sigma _M : ℝ) (_g : ℕ → ℝ),
    RetainedData x w := @retainedData

example : ∀ {x w : ℝ} (_hx : 0 < x)
    (_hc : 2 ≤ (V282.blk x w).card) (sigma M N : ℝ) (g h : ℕ → ℝ)
    (_he : retainedData x w sigma M g = retainedData x w sigma N h),
    ∀ n ∈ V282.blk x w, g n = h n := @retainedData_injective

example : ∀ {x : ℝ} (w sigma A : ℝ) (_hx : 0 < x) (g : ℕ → ℝ),
    sigma * V298.Dtilde x w g = logWeightMass x w * A - totalSlack x w sigma A g := @signed_slack_identity

example : ∀ {x w : ℝ} (_hc : 3 ≤ (V282.blk x w).card)
    (sigma : ℝ) (g : ℕ → ℝ),
    ∃ M : ℝ, (∃ n0 ∈ interior x w, M = sigma * V314.FlogPerp x w g n0) ∧
      ∀ n ∈ interior x w, sigma * V314.FlogPerp x w g n ≤ M := @signed_max_exists

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hw : w ≤ 16)
    (_hc : 3 ≤ (V282.blk x w).card) (sigma M : ℝ) (g : ℕ → ℝ)
    (_hattained : ∃ n0 ∈ interior x w, M = sigma * V314.FlogPerp x w g n0)
    (_hmax : ∀ n ∈ interior x w, sigma * V314.FlogPerp x w g n ≤ M),
    (∀ n ∈ interior x w, 0 ≤ componentSlack x w sigma M g n) ∧
      0 ≤ totalSlack x w sigma M g ∧
      sigma * V298.Dtilde x w g = logWeightMass x w * M - totalSlack x w sigma M g ∧
      sigma * V298.Dtilde x w g ≤ logWeightMass x w * M ∧
      ∃ n0 ∈ interior x w, componentSlack x w sigma M g n0 = 0 := @signed_max_slack

example : ∀ {x w : ℝ} (_hx : 0 < x) (_hc : (V282.blk x w).card ≤ 2)
    (g : ℕ → ℝ),
    interior x w = ∅ ∧ logWeightMass x w = 0 ∧ V298.Dtilde x w g = 0 := @short_block

example : ∀ (x w sigma G : ℝ) (g : ℕ → ℝ)
    (_hx : 256 ≤ x) (_hw : w = 2 ∨ w = 4) (_hG : 0 ≤ G)
    (_hmajorant : ∀ n ∈ Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2),
      sigma * V314.FlogPerp x w g n ≤ G),
    sigma * V298.Dtilde x w g ≤ (w - 1) * G / Real.sqrt x := @Dtilde_le_of_nonneg_Flog_majorant

example : ℝ → ℝ → Type := RetainedData

end DesertTargetAudit.V315

#print DesertTargetAudit.V315.interior
#print DesertTargetAudit.V315.logWeightMass
#check DesertTargetAudit.V315.two_width_bounds
#check DesertTargetAudit.V315.two_width_card
#check DesertTargetAudit.V315.two_width_ceil
#check DesertTargetAudit.V315.logWeightMass_eq_endpoint
#check DesertTargetAudit.V315.logWeightMass_zero_of_card_le_two
#check DesertTargetAudit.V315.logWeightMass_pos
#check DesertTargetAudit.V315.halfMass_nonneg
#check DesertTargetAudit.V315.recipMass_nonneg
#check DesertTargetAudit.V315.halfMass_le_card_div_sqrt
#check DesertTargetAudit.V315.kW_eq_recip
#check DesertTargetAudit.V315.recip_kernel_difference
#check DesertTargetAudit.V315.kW_adjacent_nonincreasing
#check DesertTargetAudit.V315.logStep_lower
#check DesertTargetAudit.V315.neg_logSlope_le_halfMass_div
#check DesertTargetAudit.V315.logWeightMass_bounds
#check DesertTargetAudit.V315.logWeightMass_mul_sqrt_bounds
#print DesertTargetAudit.V315.componentSlack
#print DesertTargetAudit.V315.totalSlack
#print DesertTargetAudit.V315.RetainedData
#print DesertTargetAudit.V315.retainedData
#check DesertTargetAudit.V315.retainedData_injective
#check DesertTargetAudit.V315.signed_slack_identity
#check DesertTargetAudit.V315.signed_max_exists
#check DesertTargetAudit.V315.signed_max_slack
#check DesertTargetAudit.V315.short_block
#check DesertTargetAudit.V315.Dtilde_le_of_nonneg_Flog_majorant
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V282.kW
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V312.halfMass
#print DesertTargetAudit.V312.recipMass
#print DesertTargetAudit.V314.fitIntercept
#print DesertTargetAudit.V314.fitSlope
#print DesertTargetAudit.V314.logStep
#print DesertTargetAudit.V314.logSlope
#print DesertTargetAudit.V314.logWeight
#print DesertTargetAudit.V314.FlogPerp
#check DesertTargetAudit.V314.retained_bridge_injective
#check DesertTargetAudit.V314.bridge_right_zeros
#check DesertTargetAudit.V314.prefix_sentinel

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name :=
    #[`V315LogMass, `V315SignedSlack]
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
    Lean.logInfo m!"V315_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V315_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V315_DIRECT declaration={u} module={modOf u}"

    let axioms ← Lean.collectAxioms u
    Lean.logInfo m!"V315_SUPPLIER_AXIOMS declaration={u} axioms={axioms.qsort Lean.Name.lt |>.toList}"

