import TransferTail
import KernelDilation
import MomentTransfer
import ParityDifference

-- V307 inventory. The compiled run_cmd below emits exactly one dependency record per
-- constant defined in the four owned modules; no standalone report commands.
#print DesertTargetAudit.V307.tailColumn
#print DesertTargetAudit.V307.halfMass
#print DesertTargetAudit.V307.invMass
#print DesertTargetAudit.V307.c
#print DesertTargetAudit.V307.rho
#print DesertTargetAudit.V307.etaCoeff
#print DesertTargetAudit.V307.kappa
#print DesertTargetAudit.V307.moments
#print DesertTargetAudit.V307.transfer
#print DesertTargetAudit.V307.eta
#print DesertTargetAudit.V307.parityDeficit
#print DesertTargetAudit.V298.B
#print DesertTargetAudit.V298.lowerColumn
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V298.b
#print DesertTargetAudit.V298.logMean
#print DesertTargetAudit.V295.h
#print DesertTargetAudit.V295.P
#print DesertTargetAudit.V295.muAF
#print DesertTargetAudit.V295.E
#print DesertTargetAudit.V295.Q
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V282.kW
#print UniqueFactorizationMonoid.radical

#check (DesertTargetAudit.V307.lowerColumn_sum_eq_neg_tail :
  ∀ {x w : ℝ}, 0 < x → 1 ≤ DesertTargetAudit.V295.E x →
    (∑ q ∈ Finset.Icc 2 (DesertTargetAudit.V295.Q x w),
      ArithmeticFunction.vonMangoldt q * DesertTargetAudit.V298.lowerColumn x w q) =
      - ∑ s ∈ Finset.Icc 2 (DesertTargetAudit.V295.Q x w),
        DesertTargetAudit.V298.B s * DesertTargetAudit.V307.tailColumn x w s)

#check (DesertTargetAudit.V307.B_pos : ∀ {n : ℕ}, 2 ≤ n → 0 < DesertTargetAudit.V298.B n)

#check (DesertTargetAudit.V307.P_pos : ∀ {n : ℕ}, n ≠ 0 → 0 < DesertTargetAudit.V295.P n)

#check (DesertTargetAudit.V307.mem_scaled_blk :
  ∀ {y w : ℝ} {r m : ℕ}, 0 < r →
    (r * m ∈ DesertTargetAudit.V282.blk y w ↔ m ∈ DesertTargetAudit.V282.blk (y / r) w))

#check (DesertTargetAudit.V307.moments_convolution :
  ∀ (a f : ArithmeticFunction ℝ) {y w : ℝ}, 0 < y →
    DesertTargetAudit.V307.moments (a * f) y w =
      ∑ r ∈ Finset.Icc 1 (⌈w * y⌉₊ - 1),
        a r • DesertTargetAudit.V307.transfer r (DesertTargetAudit.V307.moments f (y / r) w))

#check (DesertTargetAudit.V307.Dtilde_eq_dot_moments :
  ∀ {y w : ℝ}, 0 < y → ∀ (f : ArithmeticFunction ℝ),
    DesertTargetAudit.V298.Dtilde y w f =
      DesertTargetAudit.V307.halfMass y w * DesertTargetAudit.V307.moments f y w 0 -
        DesertTargetAudit.V307.invMass y w * DesertTargetAudit.V307.moments f y w 1 -
        DesertTargetAudit.V298.b y w * DesertTargetAudit.V307.moments f y w 2 +
        DesertTargetAudit.V298.b y w * DesertTargetAudit.V298.logMean y w *
          DesertTargetAudit.V307.moments f y w 3)

#check (DesertTargetAudit.V307.moments_one_of_one_lt :
  ∀ {y : ℝ} (w : ℝ), 1 < y → DesertTargetAudit.V307.moments (1 : ArithmeticFunction ℝ) y w = 0)

#check (DesertTargetAudit.V307.ktilde_mul :
  ∀ {x w : ℝ} {s n : ℕ}, 0 < x → 0 < s → 0 < n →
    (DesertTargetAudit.V282.blk (x / s) w).Nonempty →
    DesertTargetAudit.V298.ktilde x w (s * n) =
      DesertTargetAudit.V307.c x w s * DesertTargetAudit.V298.ktilde (x / s) w n +
        DesertTargetAudit.V307.rho x w s / n +
        DesertTargetAudit.V307.etaCoeff x w s * Real.log n + DesertTargetAudit.V307.kappa x w s)

#check (DesertTargetAudit.V307.h_eq_eta_mul_P :
  ∀ {n : ℕ}, n ≠ 0 → DesertTargetAudit.V295.h n =
    DesertTargetAudit.V307.eta n * DesertTargetAudit.V295.P n)

#check (DesertTargetAudit.V307.parityDeficit_eq :
  ∀ {n : ℕ}, n ≠ 0 → DesertTargetAudit.V307.parityDeficit n =
    (1 - DesertTargetAudit.V307.eta n) * DesertTargetAudit.V295.P n)

#check (DesertTargetAudit.V307.parityDeficit_bounds :
  ∀ {n : ℕ}, n ≠ 0 → 0 ≤ DesertTargetAudit.V307.parityDeficit n ∧
    DesertTargetAudit.V307.parityDeficit n ≤ 2 * DesertTargetAudit.V295.P n)

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name :=
    #[`TransferTail, `KernelDilation, `MomentTransfer, `ParityDifference]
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
    Lean.logInfo m!"V307_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V307_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V307_DIRECT declaration={u} module={modOf u}"
