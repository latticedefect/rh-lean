import SC1Prefix

-- V306 Stage C inventory. The compiled run_cmd below emits exactly one dependency
-- record per constant defined in SC1Prefix; no standalone report commands.
#print DesertTargetAudit.V306.ell
#print DesertTargetAudit.V306.alpha
#print DesertTargetAudit.V306.beta
#print DesertTargetAudit.V306.fitSwap
#print DesertTargetAudit.V306.fittedL
#print DesertTargetAudit.V306.Rsum
#print DesertTargetAudit.V306.cell
#print DesertTargetAudit.V306.SC1_L
#print DesertTargetAudit.V306.SC1
#print DesertTargetAudit.V306.Flip
#print DesertTargetAudit.V306.Psi
#print DesertTargetAudit.V306.fitted
#print DesertTargetAudit.V306.m
#print DesertTargetAudit.V306.N
#print DesertTargetAudit.V298.tail_E
#print DesertTargetAudit.V298.P_E
#print DesertTargetAudit.V298.h_E
#print DesertTargetAudit.V298.B
#print DesertTargetAudit.V298.g
#print DesertTargetAudit.V298.G
#print DesertTargetAudit.V298.M3
#print DesertTargetAudit.V298.hMoment
#print DesertTargetAudit.V298.hLogMoment
#print DesertTargetAudit.V295.E
#print DesertTargetAudit.V295.a
#print DesertTargetAudit.V295.h
#print DesertTargetAudit.V295.P
#print DesertTargetAudit.V295.discrepancy
#print DesertTargetAudit.V282.f
#print DesertTargetAudit.V282.blk

#check (DesertTargetAudit.V306.prefix_combined_abs_le :
  ∀ {x w : ℝ}, 256 ≤ x → (w = 2 ∨ w = 4) → ∀ {t : ℕ}, t ∈ DesertTargetAudit.V282.blk x w →
    |∑ n ∈ Finset.Icc ⌈x⌉₊ t,
        (DesertTargetAudit.V282.f n + DesertTargetAudit.V306.ell x n -
          DesertTargetAudit.V306.beta x - DesertTargetAudit.V306.alpha x * Real.log (n : ℝ))| ≤
      40 * Real.sqrt x * (1 + Real.log (4 * x)))

#check (DesertTargetAudit.V306.SC1_L_iff_SC1 :
  ∀ sigma : ℝ, DesertTargetAudit.V306.SC1_L sigma ↔ DesertTargetAudit.V306.SC1 sigma)

#check (DesertTargetAudit.V306.fitSwap_fitSwap :
  ∀ (x : ℝ) (c : ℝ × ℝ), DesertTargetAudit.V306.fitSwap x (DesertTargetAudit.V306.fitSwap x c) = c)

#check (DesertTargetAudit.V306.f_add_ell :
  ∀ (x : ℝ) (n : ℕ), DesertTargetAudit.V282.f n + DesertTargetAudit.V306.ell x n =
    (DesertTargetAudit.V298.h_E (DesertTargetAudit.V295.E x) * DesertTargetAudit.V298.B) n - 1)

#check (DesertTargetAudit.V306.Psi_fittedL_fitSwap :
  ∀ (x c1 c2 : ℝ) (n : ℕ),
    DesertTargetAudit.V306.Psi (DesertTargetAudit.V306.fittedL x
      (DesertTargetAudit.V306.fitSwap x (c1, c2)).1 (DesertTargetAudit.V306.fitSwap x (c1, c2)).2) x n =
      DesertTargetAudit.V306.Rsum x n - DesertTargetAudit.V306.Psi (DesertTargetAudit.V306.fitted c1 c2) x n)

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[`SC1Prefix]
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
    Lean.logInfo m!"V306_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V306_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V306_DIRECT declaration={u} module={modOf u}"
