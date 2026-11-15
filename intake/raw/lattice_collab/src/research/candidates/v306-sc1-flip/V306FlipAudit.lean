import SC1Flip

-- V306 Stage B inventory. The compiled run_cmd below emits exactly one dependency
-- record per constant defined in SC1Flip; no standalone report commands.
#print DesertTargetAudit.V306.halfMass
#print DesertTargetAudit.V306.recipMass
#print DesertTargetAudit.V306.F
#print DesertTargetAudit.V306.slope
#print DesertTargetAudit.V306.m
#print DesertTargetAudit.V306.N
#print DesertTargetAudit.V306.dK
#print DesertTargetAudit.V306.Flip
#print DesertTargetAudit.V306.SC1
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V282.kW
#print DesertTargetAudit.V282.blk
#print RiemannHypothesis

#check (DesertTargetAudit.V306.ktilde_eq_F_log :
  ∀ (x w : ℝ) {n : ℕ}, 0 < n →
    DesertTargetAudit.V298.ktilde x w n = DesertTargetAudit.V306.F x w (Real.log (n : ℝ)))

#check (DesertTargetAudit.V306.F_strictConvexOn :
  ∀ {x w : ℝ}, 256 ≤ x → (w = 2 ∨ w = 4) →
    StrictConvexOn ℝ (Set.Iio (Real.log (4 * x))) (DesertTargetAudit.V306.F x w))

#check (DesertTargetAudit.V306.two_moment_sign_lemma :
  ∀ {a c : ℕ}, a + 2 ≤ c → ∀ {z : ℕ → ℝ} {G : ℝ → ℝ} {D : Set ℝ},
    (∀ i ∈ Finset.Icc a c, ∀ j ∈ Finset.Icc a c, i < j → z i < z j) →
    (∀ i ∈ Finset.Icc a c, z i ∈ D) →
    StrictConvexOn ℝ D G →
    ∑ i ∈ Finset.Icc a c, G (z i) = 0 →
    ∑ i ∈ Finset.Icc a c, G (z i) * z i = 0 →
    0 < G (z a) ∧ 0 < G (z c) ∧ ∃ i ∈ Finset.Ioo a c, G (z i) < 0)

#check (DesertTargetAudit.V306.ktilde_diff_single_sign :
  ∀ {x w : ℝ}, 256 ≤ x → (w = 2 ∨ w = 4) →
    0 < DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.m x) ∧
    0 < DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.N x w) ∧
    ∃ k, DesertTargetAudit.V306.Flip x w k)

#check (DesertTargetAudit.V306.existsUnique_flip :
  ∀ {x w : ℝ}, 256 ≤ x → (w = 2 ∨ w = 4) → ∃! k, DesertTargetAudit.V306.Flip x w k)

#check (DesertTargetAudit.V306.ktilde_endpoints_pos :
  ∀ x : ℝ, 256 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
    0 < DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.m x) ∧
    0 < DesertTargetAudit.V298.ktilde x w (DesertTargetAudit.V306.N x w))

#check (DesertTargetAudit.V306.oneSidedProjectedTwoWidthBound_of_SC1 :
  ∀ {sigma : ℝ}, DesertTargetAudit.V306.SC1 sigma →
    DesertTargetAudit.V305.OneSidedProjectedTwoWidthBound sigma)

#check (DesertTargetAudit.V306.riemannHypothesis_of_SC1 :
  ∀ {sigma : ℝ}, DesertTargetAudit.V306.SC1 sigma → RiemannHypothesis)

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[`SC1Flip]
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
