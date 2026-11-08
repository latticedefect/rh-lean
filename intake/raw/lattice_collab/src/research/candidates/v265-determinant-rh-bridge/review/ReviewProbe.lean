import MertensNormalization
import DeterminantRHBridge

/-!
# V265 independent review 02 probe (reviewer-owned; not part of the candidate)

For each definition and endpoint, elaborate the PACKET.json text independently and require
the frozen constant's declared type (and, for definitions, its value) to be *structurally*
equal (`Expr.eqv`, i.e. `==`, alpha-equivalence only, no unfolding) to the elaborated text.
Also: the main theorem's target is Mathlib's root `RiemannHypothesis`; no constant defined in
the owned modules is an axiom/opaque/unsafe/partial declaration; every axiom reached by any
owned constant is listed.
-/

open Lean Elab Command Term Meta

syntax (name := sameType) "#same_type " ident " : " term : command
syntax (name := sameValue) "#same_value " ident " := " term : command

@[command_elab sameType] def elabSameType : CommandElab := fun stx => do
  let id := stx[1]
  let t := stx[3]
  liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let ty ← elabType t
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    if ty == ci.type then logInfo m!"REVIEW_SAME_TYPE {n}"
    else throwError m!"REVIEW_TYPE_MISMATCH {n}\n{ci.type}\nvs\n{ty}"

@[command_elab sameValue] def elabSameValue : CommandElab := fun stx => do
  let id := stx[1]
  let t := stx[3]
  liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let some v := ci.value? | throwError m!"REVIEW_NO_VALUE {n}"
    let e ← elabTerm t (some ci.type)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e == v then logInfo m!"REVIEW_SAME_VALUE {n}"
    else
      -- Structural mismatch: report reducible-transparency defeq and raw terms for diagnosis.
      let red ← withTransparency .reducible (isDefEq e v)
      let inst ← withTransparency .instances (isDefEq e v)
      logInfo m!"REVIEW_VALUE_NOT_STRUCTURAL {n} reducible_defeq={red} instances_defeq={inst}"
      logInfo m!"REVIEW_RAW_FROZEN {toString v}"
      logInfo m!"REVIEW_RAW_PACKET {toString e}"

open DesertTargetAudit.V265

-- Definitions (types and bodies; PACKET.json `definitions`).
#same_type DesertTargetAudit.V265.f : ℕ → ℝ
#same_value DesertTargetAudit.V265.f := fun (n : ℕ) => (ArithmeticFunction.vonMangoldt n : ℝ) - 1
#same_type DesertTargetAudit.V265.blk : ℝ → ℝ → Finset ℕ
#same_value DesertTargetAudit.V265.blk := fun (x w : ℝ) => Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊
#same_type DesertTargetAudit.V265.detBlk : ℝ → ℝ → ℝ
#same_value DesertTargetAudit.V265.detBlk := fun (x w : ℝ) =>
  (∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk x w, f n / n) -
    (∑ n ∈ blk x w, (1 : ℝ) / n) * (∑ n ∈ blk x w, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)))
#same_type DesertTargetAudit.V265.TwoWidthBound : Prop
#same_value DesertTargetAudit.V265.TwoWidthBound :=
  ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → |detBlk x 2| + |detBlk x 4| ≤ C * x ^ ε
#same_type DesertTargetAudit.V265.meanBlk : ℝ → ℝ
#same_value DesertTargetAudit.V265.meanBlk := fun (x : ℝ) =>
  (∑ n ∈ blk x 2, f n / n) / (∑ n ∈ blk x 2, (1 : ℝ) / n)

-- Statements (PACKET.json `statements`; explicit sums substituted for h, H in the prose ones).
#same_type DesertTargetAudit.V265.mem_blk :
  ∀ (x w : ℝ) (n : ℕ), n ∈ blk x w ↔ x ≤ n ∧ (n : ℝ) < w * x
#same_type DesertTargetAudit.V265.abs_sum_vonMangoldt_sub_one_div_le :
  ∃ B : ℝ, ∀ N : ℕ, |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n| ≤ B
#same_type DesertTargetAudit.V265.abs_sum_vonMangoldt_sub_one_div_le_paper :
  ∀ N : ℕ, |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n| ≤ Real.log 4 + 6
#same_type DesertTargetAudit.V265.abs_sum_vonMangoldt_sub_one_div_le_explicit :
  ∀ N : ℕ, |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n| ≤ Real.log 4 + 4
#same_type DesertTargetAudit.V265.adjacent_identity :
  ∀ x : ℝ, 1 ≤ x →
    ((∑ n ∈ blk (2 * x) 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk x 2, (1 : ℝ) / n) -
        (∑ n ∈ blk x 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk (2 * x) 2, (1 : ℝ) / n)) *
      (meanBlk x - meanBlk (2 * x)) =
    detBlk x 4 - ((∑ n ∈ blk x 4, (1 : ℝ) / n) / (∑ n ∈ blk x 2, (1 : ℝ) / n)) * detBlk x 2 -
      ((∑ n ∈ blk x 4, (1 : ℝ) / n) / (∑ n ∈ blk (2 * x) 2, (1 : ℝ) / n)) * detBlk (2 * x) 2
#same_type DesertTargetAudit.V265.coef_lower :
  ∀ x : ℝ, 2 ≤ x →
    (Real.sqrt 3 - Real.sqrt 2) / 32 * Real.sqrt x ≤
      (∑ n ∈ blk (2 * x) 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk x 2, (1 : ℝ) / n) -
        (∑ n ∈ blk x 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (∑ n ∈ blk (2 * x) 2, (1 : ℝ) / n)
#same_type DesertTargetAudit.V265.mean_bound :
  TwoWidthBound →
    ∀ ε : ℝ, 0 < ε → ∃ D X₁ : ℝ, ∀ x : ℝ, X₁ ≤ x → |meanBlk x| ≤ D * x ^ (ε - 1 / 2)
#same_type DesertTargetAudit.V265.block_bound :
  TwoWidthBound → ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    |∑ n ∈ blk x 2, f n * (n : ℝ) ^ (-(1 / 2 : ℝ))| ≤ C * x ^ ε
#same_type DesertTargetAudit.V265.cutoff_recovery :
  (∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ blk x 2, f n * (n : ℝ) ^ (-(1 / 2 : ℝ))| ≤ C * x ^ ε) →
    ∀ ε : ℝ, 0 < ε → (fun X : ℝ => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      =O[Filter.atTop] fun X => X ^ ε
#same_type DesertTargetAudit.V265.psum_symTwist_zero :
  ∀ X : ℝ, Generations.psum (Generations.symTwist (Generations.vonM - 1) 0) X =
    2 * ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
#same_type DesertTargetAudit.V265.riemannHypothesis_of_twoWidthBound :
  TwoWidthBound → _root_.RiemannHypothesis

-- The interface theorem used, and the defining modules of the interface objects.
#check @Generations.riemannHypothesis_of_twisted_bound
#print RiemannHypothesis

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf := fun (n : Name) =>
    match env.getModuleIdxFor? n with
    | some idx => mods[idx.toNat]!
    | none => `_current
  for n in [``RiemannHypothesis, ``Generations.riemannHypothesis_of_twisted_bound,
      ``Generations.psum, ``Generations.symTwist, ``Generations.twist, ``Generations.vonM,
      ``DesertTargetAudit.V265.riemannHypothesis_of_twoWidthBound] do
    logInfo m!"REVIEW_MODULE {n} {modOf n}"
  -- Kinds of all owned constants; flag axioms, opaque, unsafe, partial, quot.
  let mut count := 0
  let mut axs : NameSet := {}
  for (n, ci) in env.constants.toList do
    let m := modOf n
    if m == `MertensNormalization || m == `DeterminantRHBridge then
      count := count + 1
      match ci with
      | .axiomInfo _ => logError m!"REVIEW_OWNED_AXIOM {n}"
      | .opaqueInfo _ => logError m!"REVIEW_OWNED_OPAQUE {n}"
      | .quotInfo _ => logError m!"REVIEW_OWNED_QUOT {n}"
      | _ => pure ()
      if ci.isUnsafe then logError m!"REVIEW_OWNED_UNSAFE {n}"
      if ci.isPartial then logError m!"REVIEW_OWNED_PARTIAL {n}"
      for a in (← collectAxioms n) do
        axs := axs.insert a
  logInfo m!"REVIEW_OWNED_CONSTANTS {count}"
  logInfo m!"REVIEW_AXIOM_UNION {axs.toList.toArray.qsort Name.lt |>.toList}"
