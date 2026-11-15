import ColumnIdentities
import Renormalization

-- V308 inventory. The compiled run_cmd below emits exactly one dependency record per
-- constant defined in the two owned modules; no standalone report commands.
#print DesertTargetAudit.V308.blockTop
#print DesertTargetAudit.V308.column
#print DesertTargetAudit.V308.columnReader
#print DesertTargetAudit.V308.gAF
#print DesertTargetAudit.V308.r_le
#print DesertTargetAudit.V308.h_le
#print DesertTargetAudit.V307.tailColumn
#print DesertTargetAudit.V298.B
#print DesertTargetAudit.V298.g
#print DesertTargetAudit.V298.gPositive
#print DesertTargetAudit.V298.R
#print DesertTargetAudit.V298.dilatedProjected
#print DesertTargetAudit.V298.progression
#print DesertTargetAudit.V298.lowerColumn
#print DesertTargetAudit.V298.fullWeighted
#print DesertTargetAudit.V298.ktilde
#print DesertTargetAudit.V298.Dtilde
#print DesertTargetAudit.V298.M3
#print DesertTargetAudit.V298.C0
#print DesertTargetAudit.V295.h
#print DesertTargetAudit.V295.r
#print DesertTargetAudit.V295.R
#print DesertTargetAudit.V295.a
#print DesertTargetAudit.V295.Z3
#print DesertTargetAudit.V295.scale
#print DesertTargetAudit.V295.muAF
#print DesertTargetAudit.V295.zetaAF
#print DesertTargetAudit.V295.E
#print DesertTargetAudit.V295.Q
#print DesertTargetAudit.V282.blk
#print DesertTargetAudit.V282.f

#check (DesertTargetAudit.V308.reader_eq_columns :
  ∀ {x w : ℝ}, 0 < x →
    DesertTargetAudit.V298.Dtilde x w DesertTargetAudit.V282.f =
      ∑ d ∈ Finset.Icc 1 (DesertTargetAudit.V308.blockTop x w),
        DesertTargetAudit.V295.h d * DesertTargetAudit.V308.columnReader x w d)

#check (DesertTargetAudit.V308.dense_eq_fullWeighted :
  ∀ {x w : ℝ}, 0 < x →
    (∑ d ∈ Finset.Icc 1 (DesertTargetAudit.V295.E x),
      DesertTargetAudit.V295.h d * DesertTargetAudit.V308.columnReader x w d) =
      DesertTargetAudit.V298.fullWeighted x w)

#check (DesertTargetAudit.V308.sparse_eq_neg_lower :
  ∀ {x w : ℝ}, 256 ≤ x →
    (∑ d ∈ Finset.Icc (DesertTargetAudit.V295.E x + 1) (DesertTargetAudit.V308.blockTop x w),
      DesertTargetAudit.V295.h d * DesertTargetAudit.V308.columnReader x w d) =
      -(∑ q ∈ Finset.Icc 2 (DesertTargetAudit.V295.Q x w),
        ArithmeticFunction.vonMangoldt q * DesertTargetAudit.V298.lowerColumn x w q))

#check (DesertTargetAudit.V308.dense_abs_le :
  ∀ {x w : ℝ}, 256 ≤ x → w = 2 ∨ w = 4 →
    |∑ d ∈ Finset.Icc 1 (DesertTargetAudit.V295.E x),
      DesertTargetAudit.V295.h d * DesertTargetAudit.V308.columnReader x w d| ≤
      13 * DesertTargetAudit.V298.C0 * (1 + Real.log (4 * x)))

#check (DesertTargetAudit.V308.columnReader_eq_dilatedProjected_B :
  ∀ {x w : ℝ}, 0 < x → ∀ {d : ℕ}, 0 < d →
    DesertTargetAudit.V308.columnReader x w d =
      DesertTargetAudit.V298.dilatedProjected x w DesertTargetAudit.V298.B d)

#check (DesertTargetAudit.V308.columnReader_eq_zero_of_gt_half :
  ∀ {x w : ℝ} {d : ℕ}, DesertTargetAudit.V308.blockTop x w / 2 < d →
    DesertTargetAudit.V308.columnReader x w d = 0)

#check (DesertTargetAudit.V308.columnReader_abs_le :
  ∀ {x w : ℝ}, 256 ≤ x → w = 2 ∨ w = 4 → ∀ (d : ℕ),
    |DesertTargetAudit.V308.columnReader x w d| ≤
      13 * DesertTargetAudit.V298.C0 * (1 + Real.log (4 * x)) / Real.sqrt x)

#check (DesertTargetAudit.V308.sparse_squareful_tail_abs_le :
  ∀ {x w : ℝ}, 256 ≤ x → w = 2 ∨ w = 4 →
    |∑ d ∈ Finset.Icc (DesertTargetAudit.V295.E x + 1) (DesertTargetAudit.V308.blockTop x w),
      (DesertTargetAudit.V295.h d -
        DesertTargetAudit.V308.h_le ⌈Real.sqrt (Real.sqrt x)⌉₊ d) *
        DesertTargetAudit.V308.columnReader x w d| ≤
      26 * DesertTargetAudit.V298.C0 * (1 + Real.log (4 * x)))

#check (DesertTargetAudit.V308.gAF_apply :
  ∀ {n : ℕ}, n ≠ 0 → DesertTargetAudit.V308.gAF n = DesertTargetAudit.V298.g n)

#check (DesertTargetAudit.V308.h_mul_zetaAF :
  DesertTargetAudit.V295.h * DesertTargetAudit.V295.zetaAF = DesertTargetAudit.V295.r)

#check (DesertTargetAudit.V308.h_mul_logAF :
  DesertTargetAudit.V295.h * ArithmeticFunction.log =
    ArithmeticFunction.vonMangoldt * DesertTargetAudit.V295.r)

#check (DesertTargetAudit.V308.a_between :
  0 < DesertTargetAudit.V295.a ∧ DesertTargetAudit.V295.a < 1)

#check (DesertTargetAudit.V308.residual_convolution :
  DesertTargetAudit.V295.h * DesertTargetAudit.V308.gAF =
    DesertTargetAudit.V295.scale (1 - DesertTargetAudit.V295.a) ArithmeticFunction.vonMangoldt -
    DesertTargetAudit.V295.scale DesertTargetAudit.V295.a
      (ArithmeticFunction.vonMangoldt * DesertTargetAudit.V295.R) -
    DesertTargetAudit.V295.scale (DesertTargetAudit.V295.a * DesertTargetAudit.V298.M3)
      DesertTargetAudit.V295.r)

#check (DesertTargetAudit.V308.reader_renormalized :
  ∀ {x w : ℝ}, 0 < x →
    (1 - DesertTargetAudit.V295.a) * DesertTargetAudit.V298.Dtilde x w DesertTargetAudit.V282.f =
      DesertTargetAudit.V295.a *
        DesertTargetAudit.V298.Dtilde x w
          (fun n => (ArithmeticFunction.vonMangoldt * DesertTargetAudit.V295.R) n) +
      (DesertTargetAudit.V295.a * DesertTargetAudit.V298.M3) *
        DesertTargetAudit.V298.Dtilde x w DesertTargetAudit.V295.r +
      DesertTargetAudit.V298.Dtilde x w
        (fun n => (DesertTargetAudit.V295.h * DesertTargetAudit.V308.gAF) n))

#check (DesertTargetAudit.V308.D_g_split :
  ∀ {x w : ℝ}, 256 ≤ x →
    DesertTargetAudit.V298.Dtilde x w
        (fun n => (DesertTargetAudit.V295.h * DesertTargetAudit.V308.gAF) n) =
      (∑ d ∈ Finset.Icc 1 (DesertTargetAudit.V295.E x),
        DesertTargetAudit.V295.h d * DesertTargetAudit.V298.R x w d) -
      (DesertTargetAudit.V295.a * DesertTargetAudit.V298.M3) *
        DesertTargetAudit.V298.Dtilde x w DesertTargetAudit.V295.h +
      ∑ s ∈ Finset.Icc 2 (DesertTargetAudit.V295.Q x w),
        DesertTargetAudit.V298.g s * DesertTargetAudit.V307.tailColumn x w s)

#check (DesertTargetAudit.V308.dense_g_abs_le :
  ∀ {x w : ℝ}, 256 ≤ x → w = 2 ∨ w = 4 →
    |∑ d ∈ Finset.Icc 1 (DesertTargetAudit.V295.E x),
      DesertTargetAudit.V295.h d * DesertTargetAudit.V298.R x w d| ≤
      DesertTargetAudit.V298.C0 * (10 + 5 * Real.log (4 * x)))

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let modOf := fun (n : Lean.Name) =>
    match env.getModuleIdxFor? n with
    | some idx => moduleNames[idx.toNat]!
    | none => `_current
  let ownedModules : Array Lean.Name := #[`ColumnIdentities, `Renormalization]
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
    Lean.logInfo m!"V308_MODULE module={modName} count={count}"
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V308_OWNED declaration={name} module={modOf name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
  for u in used.toList.toArray.qsort Lean.Name.lt do
    Lean.logInfo m!"V308_DIRECT declaration={u} module={modOf u}"
