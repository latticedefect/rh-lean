import MeisselRows

-- V309 inventory. The compiled run_cmd below emits exactly one dependency record per
-- constant defined in the owned module; no standalone report commands.
#print DesertTargetAudit.V309.rowSum
#print DesertTargetAudit.V309.muLe
#print DesertTargetAudit.V309.nuLe
#print DesertTargetAudit.V309.tauGt
#print DesertTargetAudit.V309.meisselMatrix
#print DesertTargetAudit.V308.blockTop
#print DesertTargetAudit.V308.column
#print DesertTargetAudit.V308.columnReader
#print DesertTargetAudit.V308.r_le
#print DesertTargetAudit.V308.h_le
#print DesertTargetAudit.V298.B
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V298.C0
#print DesertTargetAudit.V295.h
#print DesertTargetAudit.V295.r
#print DesertTargetAudit.V295.muAF
#print DesertTargetAudit.V295.zetaAF
#print DesertTargetAudit.V295.E
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V282.f

#check (DesertTargetAudit.V309.rowSum_eq_zero_of_gt_top :
  ∀ {x w : ℝ} {b : ℕ}, DesertTargetAudit.V308.blockTop x w < b →
    DesertTargetAudit.V309.rowSum x w b = 0)

#check (DesertTargetAudit.V309.sparse_eq_rows :
  ∀ (x w : ℝ),
    ∑ d ∈ Finset.Icc (DesertTargetAudit.V295.E x + 1) (DesertTargetAudit.V308.blockTop x w),
        DesertTargetAudit.V295.h d * DesertTargetAudit.V308.columnReader x w d =
      ∑ b ∈ Finset.Icc 1 (DesertTargetAudit.V308.blockTop x w),
        DesertTargetAudit.V295.r b * DesertTargetAudit.V309.rowSum x w b)

#check (DesertTargetAudit.V309.sparse_head_eq_rows_le :
  ∀ (x w : ℝ) (M : ℕ),
    ∑ d ∈ Finset.Icc (DesertTargetAudit.V295.E x + 1) (DesertTargetAudit.V308.blockTop x w),
        DesertTargetAudit.V308.h_le M d * DesertTargetAudit.V308.columnReader x w d =
      ∑ b ∈ Finset.Icc 1 M, DesertTargetAudit.V295.r b * DesertTargetAudit.V309.rowSum x w b)

#check (DesertTargetAudit.V309.rowSum_eq_half :
  ∀ {x w : ℝ} {b : ℕ}, 0 < b →
    DesertTargetAudit.V309.rowSum x w b =
      ∑ a ∈ Finset.Icc (DesertTargetAudit.V295.E x / b + 1)
          (DesertTargetAudit.V308.blockTop x w / (2 * b)),
        DesertTargetAudit.V295.muAF a * DesertTargetAudit.V308.columnReader x w (b * a))

#check (DesertTargetAudit.V309.sum_Icc_mu_eq_neg_meissel :
  ∀ (F : ℕ → ℝ) {A : ℕ}, 1 ≤ A → ∀ (U : ℕ),
    ∑ d ∈ Finset.Icc (A + 1) U, DesertTargetAudit.V295.muAF d * F d =
      -∑ a ∈ Finset.Icc 1 A, ∑ j ∈ Finset.Icc 1 (U / (A + 1)),
        DesertTargetAudit.V295.muAF a * DesertTargetAudit.V295.muAF j *
          ∑ k ∈ Finset.Icc (A / a + 1) (U / (a * j)), F (a * j * k))

#check (DesertTargetAudit.V309.meissel_bilinear_M_b :
  ∀ {x w : ℝ} {b : ℕ}, 0 < b → 1 ≤ DesertTargetAudit.V295.E x / b →
    DesertTargetAudit.V309.rowSum x w b =
      -∑ a ∈ Finset.Icc 1 (DesertTargetAudit.V295.E x / b),
        ∑ j ∈ Finset.Icc 1 (DesertTargetAudit.V308.blockTop x w / (2 * b) /
            (DesertTargetAudit.V295.E x / b + 1)),
          DesertTargetAudit.V295.muAF a * DesertTargetAudit.V295.muAF j *
            DesertTargetAudit.V309.meisselMatrix x w b a j)

#check (DesertTargetAudit.V309.one_le_E_div_of_le_L :
  ∀ {x : ℝ}, 256 ≤ x → ∀ {b : ℕ}, b ∈ Finset.Icc 1 ⌈Real.sqrt (Real.sqrt x)⌉₊ →
    1 ≤ DesertTargetAudit.V295.E x / b)

#check (DesertTargetAudit.V309.head_eq_neg_meissel_bilinear :
  ∀ {x w : ℝ}, 256 ≤ x →
    ∑ b ∈ Finset.Icc 1 ⌈Real.sqrt (Real.sqrt x)⌉₊,
        DesertTargetAudit.V295.r b * DesertTargetAudit.V309.rowSum x w b =
      -∑ b ∈ Finset.Icc 1 ⌈Real.sqrt (Real.sqrt x)⌉₊, DesertTargetAudit.V295.r b *
        ∑ a ∈ Finset.Icc 1 (DesertTargetAudit.V295.E x / b),
          ∑ j ∈ Finset.Icc 1 (DesertTargetAudit.V308.blockTop x w / (2 * b) /
              (DesertTargetAudit.V295.E x / b + 1)),
            DesertTargetAudit.V295.muAF a * DesertTargetAudit.V295.muAF j *
              DesertTargetAudit.V309.meisselMatrix x w b a j)

#check (DesertTargetAudit.V309.reader_sub_head_abs_le :
  ∀ {x w : ℝ}, 256 ≤ x → w = 2 ∨ w = 4 →
    |DesertTargetAudit.V298.Dtilde x w DesertTargetAudit.V282.f -
        ∑ b ∈ Finset.Icc 1 ⌈Real.sqrt (Real.sqrt x)⌉₊,
          DesertTargetAudit.V295.r b * DesertTargetAudit.V309.rowSum x w b| ≤
      39 * DesertTargetAudit.V298.C0 * (1 + Real.log (4 * x)))

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[`MeisselRows]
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
    Lean.logInfo m!"V309_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V309_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V309_DIRECT declaration={u} module={modOf u}"
