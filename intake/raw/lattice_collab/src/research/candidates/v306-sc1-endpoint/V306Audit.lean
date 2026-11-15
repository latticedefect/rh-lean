import SC1Endpoint

-- V306 Stage A inventory. The compiled run_cmd below emits exactly one dependency
-- record per constant defined in SC1Endpoint; no standalone report commands.
#print DesertTargetAudit.V306.m
#print DesertTargetAudit.V306.N
#print DesertTargetAudit.V306.Psi
#print DesertTargetAudit.V306.fitted
#print DesertTargetAudit.V306.dK
#print DesertTargetAudit.V306.Flip
#print DesertTargetAudit.V306.SC1
#print DesertTargetAudit.V305.OneSidedProjectedTwoWidthBound
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V282.f
#print DesertTargetAudit.V282.blk
#print RiemannHypothesis

#check (DesertTargetAudit.V306.Dtilde_partial_summation :
  ∀ (g : ℕ → ℝ) {x w : ℝ}, 0 < x → (w = 2 ∨ w = 4) →
    DesertTargetAudit.V298.Dtilde x w g =
      (∑ n ∈ Finset.Ico (DesertTargetAudit.V306.m x) (DesertTargetAudit.V306.N x w),
        DesertTargetAudit.V306.Psi g x n * DesertTargetAudit.V306.dK x w n) +
      DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.N x w) *
        DesertTargetAudit.V306.Psi g x (DesertTargetAudit.V306.N x w))

#check (DesertTargetAudit.V306.Dtilde_fitted_eq :
  ∀ {x w : ℝ}, 256 ≤ x → (w = 2 ∨ w = 4) → ∀ (c1 c2 : ℝ),
    DesertTargetAudit.V298.Dtilde x w (DesertTargetAudit.V306.fitted c1 c2) =
      DesertTargetAudit.V298.Dtilde x w DesertTargetAudit.V282.f)

#check (DesertTargetAudit.V306.oneSidedProjectedTwoWidthBound_of_SC1_of_terminal_pos :
  ∀ {sigma : ℝ}, DesertTargetAudit.V306.SC1 sigma →
    (∀ x : ℝ, 256 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
      0 < DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.N x w)) →
    DesertTargetAudit.V305.OneSidedProjectedTwoWidthBound sigma)

#check (DesertTargetAudit.V306.oneSidedProjectedTwoWidthBound_of_SC1_of_flip :
  ∀ {sigma : ℝ}, DesertTargetAudit.V306.SC1 sigma →
    (∀ x : ℝ, 256 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
      0 < DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.m x) ∧
      0 < DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.N x w)) →
    DesertTargetAudit.V305.OneSidedProjectedTwoWidthBound sigma)

#check (DesertTargetAudit.V306.riemannHypothesis_of_SC1_of_flip :
  ∀ {sigma : ℝ}, DesertTargetAudit.V306.SC1 sigma →
    (∀ x : ℝ, 256 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
      0 < DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.m x) ∧
      0 < DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.N x w)) →
    RiemannHypothesis)

#check (DesertTargetAudit.V306.Flip_unique :
  ∀ {x w : ℝ} {k k' : ℕ}, DesertTargetAudit.V306.Flip x w k →
    DesertTargetAudit.V306.Flip x w k' → k = k')

#check (DesertTargetAudit.V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound :
  ∀ sigma : ℝ, (sigma = 1 ∨ sigma = -1) →
    DesertTargetAudit.V305.OneSidedProjectedTwoWidthBound sigma → RiemannHypothesis)

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[`SC1Endpoint]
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
