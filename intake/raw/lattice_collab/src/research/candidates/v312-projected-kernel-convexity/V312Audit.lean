import V312Convexity
import V312SignZones
import V312Triads

-- V312 inventory. The compiled run_cmd below emits exactly one dependency record per
-- constant defined in the three owned modules; no standalone report commands.
#print DesertTargetAudit.V282.f
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V282.kW
#print DesertTargetAudit.V298.logMean
#print DesertTargetAudit.V298.ell
#print DesertTargetAudit.V298.variance
#print DesertTargetAudit.V298.b
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V312.halfMass
#print DesertTargetAudit.V312.recipMass
#print DesertTargetAudit.V312.kWLogProfile
#print DesertTargetAudit.V312.ktildeLogProfile
#print DesertTargetAudit.V312.orderedTriads
#print DesertTargetAudit.V312.logVandermonde3
#print DesertTargetAudit.V312.logDet3
#print DesertTargetAudit.V312.logDivDiff2
#print DesertTargetAudit.V312.triadWeight
#print DesertTargetAudit.V312.logGramDet
#print DesertTargetAudit.V312.det3

namespace DesertTargetAudit.V312

-- (T1)
#check (kW_eq_kWLogProfile_log :
  ∀ (x w : ℝ) {n : ℕ}, 0 < n → V282.kW x w n = kWLogProfile x w (Real.log (n : ℝ)))
#check (kW_eq_kWLogProfile_of_mem_blk :
  ∀ {x w : ℝ}, 0 < x → ∀ {n : ℕ}, n ∈ V282.blk x w →
    V282.kW x w n = kWLogProfile x w (Real.log (n : ℝ)))
#check (ktilde_eq_ktildeLogProfile_log :
  ∀ (x w : ℝ) {n : ℕ}, 0 < n → V298.ktilde x w n = ktildeLogProfile x w (Real.log (n : ℝ)))
#check (deriv2_kWLogProfile :
  ∀ (x w t : ℝ), deriv^[2] (kWLogProfile x w) t =
    Real.exp (-t / 2) * (halfMass x w * Real.exp (-t / 2) - recipMass x w / 4))
#check (deriv2_ktildeLogProfile_eq :
  ∀ (x w t : ℝ), deriv^[2] (ktildeLogProfile x w) t = deriv^[2] (kWLogProfile x w) t)
#check (sqrt_ceil_mul_recipMass_le_halfMass :
  ∀ {x : ℝ} (w : ℝ), 0 < x → Real.sqrt (⌈x⌉₊ : ℝ) * recipMass x w ≤ halfMass x w)
#check (deriv2_kWLogProfile_pos :
  ∀ {x w : ℝ}, 0 < x → (V282.blk x w).Nonempty → ∀ {t : ℝ},
    t < Real.log (16 * (⌈x⌉₊ : ℝ)) → 0 < deriv^[2] (kWLogProfile x w) t)
#check (kWLogProfile_strictConvexOn_Iio :
  ∀ {x w : ℝ}, 0 < x → (V282.blk x w).Nonempty →
    StrictConvexOn ℝ (Set.Iio (Real.log (16 * (⌈x⌉₊ : ℝ)))) (kWLogProfile x w))
#check (ceil_mul_sub_one_lt_sixteen_mul_ceil :
  ∀ {x w : ℝ}, 0 < x → w ≤ 16 → (V282.blk x w).Nonempty →
    ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) < 16 * (⌈x⌉₊ : ℝ))
#check (kWLogProfile_strictConvexOn_Icc :
  ∀ {x w : ℝ}, 0 < x → w ≤ 16 → (V282.blk x w).Nonempty →
    StrictConvexOn ℝ
      (Set.Icc (Real.log (⌈x⌉₊ : ℝ)) (Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ)))
      (kWLogProfile x w))
#check (ktildeLogProfile_strictConvexOn_Icc :
  ∀ {x w : ℝ}, 0 < x → w ≤ 16 → (V282.blk x w).Nonempty →
    StrictConvexOn ℝ
      (Set.Icc (Real.log (⌈x⌉₊ : ℝ)) (Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ)))
      (ktildeLogProfile x w))

-- (T2)
#check (one_lt_w_of_three_le_card :
  ∀ {x w : ℝ}, 0 < x → 3 ≤ (V282.blk x w).card → 1 < w)
#check (variance_pos_of_two_le_card :
  ∀ {x w : ℝ}, 0 < x → 2 ≤ (V282.blk x w).card → 0 < V298.variance x w)
#check (ktilde_eq_zero_of_card_le_two :
  ∀ {x w : ℝ}, 0 < x → (V282.blk x w).card ≤ 2 → ∀ {n : ℕ}, n ∈ V282.blk x w →
    V298.ktilde x w n = 0)
#check (ktilde_endpoints_pos :
  ∀ {x w : ℝ}, 0 < x → w ≤ 16 → 3 ≤ (V282.blk x w).card →
    0 < V298.ktilde x w ⌈x⌉₊ ∧
      0 < V298.ktilde x w (⌈w * x⌉₊ - 1) ∧
      ∃ m ∈ Finset.Ioo ⌈x⌉₊ (⌈w * x⌉₊ - 1), V298.ktilde x w m < 0)

-- (T3)
#check (blk_eq_Icc_of_nonempty :
  ∀ {x w : ℝ}, (V282.blk x w).Nonempty →
    V282.blk x w = Finset.Icc ⌈x⌉₊ (⌈w * x⌉₊ - 1))
#check (ktilde_sign_zones :
  ∀ {x w : ℝ}, 0 < x → w ≤ 16 → 3 ≤ (V282.blk x w).card →
    ∃ i j : ℕ,
      ⌈x⌉₊ ≤ i ∧ i + 1 < j ∧ j ≤ ⌈w * x⌉₊ - 1 ∧
      0 < V298.ktilde x w ⌈x⌉₊ ∧
      0 < V298.ktilde x w (⌈w * x⌉₊ - 1) ∧
      (∀ n ∈ Finset.Ico ⌈x⌉₊ i, 0 < V298.ktilde x w n) ∧
      (∀ n ∈ Finset.Icc ⌈x⌉₊ i, 0 ≤ V298.ktilde x w n) ∧
      (∀ n ∈ Finset.Ioo i j, V298.ktilde x w n < 0) ∧
      (∀ n ∈ Finset.Icc j (⌈w * x⌉₊ - 1), 0 ≤ V298.ktilde x w n) ∧
      (∀ n ∈ Finset.Ioc j (⌈w * x⌉₊ - 1), 0 < V298.ktilde x w n))
#check (ktilde_sign_card_three :
  ∀ {x w : ℝ}, 0 < x → w ≤ 16 → (V282.blk x w).card = 3 →
    0 < V298.ktilde x w ⌈x⌉₊ ∧
      V298.ktilde x w (⌈x⌉₊ + 1) < 0 ∧
      0 < V298.ktilde x w (⌈x⌉₊ + 2))

-- (T4)
#check (logVandermonde3_pos :
  ∀ {x w : ℝ}, 0 < x → ∀ {t : ℕ × ℕ × ℕ}, t ∈ orderedTriads (V282.blk x w) →
    0 < logVandermonde3 t.1 t.2.1 t.2.2)
#check (triadWeight_eq_vandermonde_mul_det3 :
  ∀ (x w : ℝ) {t : ℕ × ℕ × ℕ}, 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 →
    triadWeight x w t.1 t.2.1 t.2.2 =
      logVandermonde3 t.1 t.2.1 t.2.2 * logDet3 (V282.kW x w) t.1 t.2.1 t.2.2)
#check (triadWeight_pos :
  ∀ {x w : ℝ}, 0 < x → w ≤ 16 → ∀ {t : ℕ × ℕ × ℕ}, t ∈ orderedTriads (V282.blk x w) →
    0 < triadWeight x w t.1 t.2.1 t.2.2)
#check (logGramDet_mul_Dtilde_eq_triads :
  ∀ {x : ℝ} (w : ℝ), 0 < x → ∀ (g : ℕ → ℝ),
    logGramDet x w * V298.Dtilde x w g =
      ∑ t ∈ orderedTriads (V282.blk x w),
        triadWeight x w t.1 t.2.1 t.2.2 * logDivDiff2 g t.1 t.2.1 t.2.2)
#check (logGramDet_mul_Dtilde_f_eq_vonMangoldt_triads :
  ∀ {x : ℝ} (w : ℝ), 0 < x →
    logGramDet x w * V298.Dtilde x w V282.f =
      ∑ t ∈ orderedTriads (V282.blk x w),
        triadWeight x w t.1 t.2.1 t.2.2 *
          logDivDiff2 (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) t.1 t.2.1 t.2.2)

end DesertTargetAudit.V312

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name :=
    #[`V312Convexity, `V312SignZones, `V312Triads]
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
    Lean.logInfo m!"V312_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V312_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V312_DIRECT declaration={u} module={modOf u}"
