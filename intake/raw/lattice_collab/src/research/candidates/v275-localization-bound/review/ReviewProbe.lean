import LocalizationBound

/-! V275 REVIEW-01 probe (non-author). Checks, independently of the author's Audit:
1. `blk` unfolds definitionally to V265's `Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊`.
2. The pair filter is exactly the noncoprime ordered pairs `m < n` (stated with `¬ Nat.Coprime`).
3. A reviewer-phrased restatement (x^{-3/2}-free, `¬ Coprime`, explicit L) follows from the theorem.
4. Kind of every constant defined in `LocalizationBound` (no axiom/opaque decls), and the
   defining module of `ArithmeticFunction.vonMangoldt`.
5. `#print axioms` of every public endpoint. -/

open Finset

namespace V275Review

example : DesertTargetAudit.V275.blk = fun x w : ℝ => Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊ := rfl

theorem filter_eq (I : Finset ℕ) :
    (I ×ˢ I).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2) =
      (I ×ˢ I).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2) := by
  apply Finset.filter_congr
  intro q _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun hc => by rw [Nat.Coprime] at hc; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [Nat.Coprime] at h2
    have hz : Nat.gcd q.1 q.2 ≠ 0 := by
      intro hz
      rw [Nat.gcd_eq_zero_iff] at hz
      omega
    omega

theorem restated (x w : ℝ) (hx : 2 ≤ x) (hw : 1 < w) :
    let I := DesertTargetAudit.V275.blk x w
    let L := Real.log (w * x)
    ∑ q ∈ (I ×ˢ I).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2),
      |ArithmeticFunction.vonMangoldt q.1 - ArithmeticFunction.vonMangoldt q.2| *
        ((Real.sqrt (q.2 : ℝ) - Real.sqrt (q.1 : ℝ)) / ((q.1 : ℝ) * (q.2 : ℝ))) ≤
    (Real.sqrt w - 1) / Real.sqrt x * ((w - 1) * L * (1 + L) + w * L) := by
  intro I L
  rw [← filter_eq]
  exact DesertTargetAudit.V275.localization_bound x w hx hw

end V275Review

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  for (name, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! == `LocalizationBound then
        let kind := match ci with
          | .axiomInfo _ => "AXIOM" | .defnInfo d => s!"defn(safety={repr d.safety})"
          | .thmInfo _ => "thm" | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOT"
          | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
        Lean.logInfo m!"REVIEW_KIND {name} {kind}"
  match env.getModuleIdxFor? ``ArithmeticFunction.vonMangoldt with
  | some idx => Lean.logInfo m!"REVIEW_VM_MODULE {moduleNames[idx.toNat]!}"
  | none => Lean.logInfo m!"REVIEW_VM_MODULE none"

#check @ArithmeticFunction.vonMangoldt
#print axioms V275Review.restated
#print axioms V275Review.filter_eq
#print axioms DesertTargetAudit.V275.blk
#print axioms DesertTargetAudit.V275.charge
#print axioms DesertTargetAudit.V275.localization_bound
#print axioms DesertTargetAudit.V275.localization_bound_two
#print axioms DesertTargetAudit.V275.localization_bound_four
