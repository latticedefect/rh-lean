-- MOVED from intake/raw/plans_2026-11-22/vacuous_doors/VacuousDoors.lean@b75b7a677 (whole file, raw).
import Mathlib
import Vendor.Whole.Nov15.WiringAuto

/-!
# Vacuous doors: door hypotheses that are false

Each `fNN` refutes one false hypothesis form, and each `#hyp_refuted D k fNN` checks in Lean that the `k`-th explicit
binder of the door `D` (counted as in `scripts/routes.lean`) has exactly the refuted type, by `isDefEq`; it logs
`VACUOUS D k fNN`. A door with a false hypothesis proves its conclusion from nothing and is on no route to the root.
`scripts/routes.py` marks these doors in `dag/ROUTES.md` from this file's output, `VacuousDoors.out`.
-/

open Lean Meta Elab Command in
/-- `#hyp_refuted D k T`: the `k`-th explicit binder of `D` has a type `P` with no free variables, and `T : ¬ P`. -/
elab "#hyp_refuted " d:ident k:num t:ident : command => liftTermElabM do
  let dn ← realizeGlobalConstNoOverloadWithInfo d
  let tn ← realizeGlobalConstNoOverloadWithInfo t
  let dc ← getConstInfo dn
  let tc ← getConstInfo tn
  forallTelescope dc.type fun xs _ => do
    let ex ← xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit
    let some x := ex[k.getNat - 1]? | throwError "{dn} has no explicit binder {k.getNat}"
    let P ← inferType x
    if P.hasFVar then throwError "binder {k.getNat} of {dn} depends on earlier binders: {P}"
    unless ← isDefEq tc.type (mkNot P) do
      throwError "{tn} : {tc.type}, but binder {k.getNat} of {dn} has type {P}"
    logInfo m!"VACUOUS {dn} {k.getNat} {tn}"

namespace RH.VacuousDoors

/-- `ζ(−2) = 0`, the first trivial zero: the point `D = −8`, `t = 0` refutes the rung forms below. -/
theorem zeta_neg_two : riemannZeta (-2) = 0 := by
  simpa using riemannZeta_neg_two_mul_nat_add_one 0

/-- `∀ (n : ℕ), 2 ≤ n` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 20 doors. -/
theorem f01 : ¬ (∀ (n : ℕ), 2 ≤ n) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (x : ℝ), 1 < x` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 19 doors. -/
theorem f02 : ¬ (∀ (x : ℝ), 1 < x) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (x : ℝ), 1 < x ^ Real.goldenRatio` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 19 doors. -/
theorem f03 : ¬ (∀ (x : ℝ), 1 < x ^ Real.goldenRatio) := fun h => by
  have := h 0; rw [Real.zero_rpow Real.goldenRatio_pos.ne'] at this; norm_num at this

/-- `∀ (n : ℕ) (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 14 doors. -/
theorem f04 : ¬ (∀ (n : ℕ) (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n + 1) g) := fun h => by
  have := (h 0 (fun _ => 1)).support 1; norm_num at this

/-- `∀ (n : ℕ) (g : ℝ → ℝ), RH.Thesis.IsWindow (↑(n - 1) + 1) g` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 8 doors. -/
theorem f05 : ¬ (∀ (n : ℕ) (g : ℝ → ℝ), RH.Thesis.IsWindow (↑(n - 1) + 1) g) := fun h => by
  have := (h 0 (fun _ => 1)).support 1; norm_num at this

/-- `∀ (x : ℝ), x ≤ 17 / 10` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 8 doors. -/
theorem f06 : ¬ (∀ (x : ℝ), x ≤ 17 / 10) := fun h => absurd (h 100) (by norm_num)

/-- `∀ (n : ℕ), 2 ≤ n - 1` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 6 doors. -/
theorem f07 : ¬ (∀ (n : ℕ), 2 ≤ n - 1) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (y : ℝ), y ≤ 2` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 5 doors. -/
theorem f08 : ¬ (∀ (y : ℝ), y ≤ 2) := fun h => absurd (h 100) (by norm_num)

/-- `∀ (n : ℕ), 1 ≤ n` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 4 doors. -/
theorem f09 : ¬ (∀ (n : ℕ), 1 ≤ n) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (x : ℝ), Real.log x ≤ 0.337` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 4 doors. -/
theorem f10 : ¬ (∀ (x : ℝ), Real.log x ≤ 0.337) := fun h => by
  have h1 := h 2; have h2 := Real.log_two_gt_d9; norm_num at h1 h2; linarith

/-- `∀ (x : ℝ), x ≤ 7 / 2` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 4 doors. -/
theorem f11 : ¬ (∀ (x : ℝ), x ≤ 7 / 2) := fun h => absurd (h 100) (by norm_num)

/-- `∀ (x : ℝ), x ≤ 7 / 5` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 4 doors. -/
theorem f12 : ¬ (∀ (x : ℝ), x ≤ 7 / 5) := fun h => absurd (h 100) (by norm_num)

/-- `∀ (x : ℝ), x ≤ 8 / 5` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 4 doors. -/
theorem f13 : ¬ (∀ (x : ℝ), x ≤ 8 / 5) := fun h => absurd (h 100) (by norm_num)

/-- `∀ (n : ℕ), 10 ^ 10 ≤ n` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 3 doors. -/
theorem f15 : ¬ (∀ (n : ℕ), 10 ^ 10 ≤ n) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (n : ℕ), Real.log (↑n + 1) - Real.log ↑n < Real.log ↑n` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 3 doors. -/
theorem f16 : ¬ (∀ (n : ℕ), Real.log (↑n + 1) - Real.log ↑n < Real.log ↑n) := fun h => by
  have h1 := h 1; norm_num at h1; have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith

/-- `∀ (D : ℝ), 4 < D` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 3 doors. -/
theorem f18 : ¬ (∀ (D : ℝ), 4 < D) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (D : ℝ), D ≤ 4` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 3 doors. -/
theorem f19 : ¬ (∀ (D : ℝ), D ≤ 4) := fun h => absurd (h 100) (by norm_num)

/-- `∀ (D D' : ℝ), D < D' → D' ≤ 4 + 1 → RH.FoldOrbits.RungDefinite D'` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f20 : ¬ (∀ (D D' : ℝ), D < D' → D' ≤ 4 + 1 → RH.FoldOrbits.RungDefinite D') := fun h => by
  have := h (-9) (-8) (by norm_num) (by norm_num)
  unfold RH.FoldOrbits.RungDefinite at this
  exact this 0 (by simp only [RH.FoldOrbits.rungM]; norm_num [zeta_neg_two])

/-- `∀ (n : ℕ) (g : ℝ → ℝ), RH.Connections.WidenShell.ShellWindow n g` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f21 : ¬ (∀ (n : ℕ) (g : ℝ → ℝ), RH.Connections.WidenShell.ShellWindow n g) := fun h => by
  have h0 := h 0 (fun _ => 1); unfold RH.Connections.WidenShell.ShellWindow at h0
  have := h0.1.support 1; norm_num at this

/-- `∀ (n : ℕ) (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n) g` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f22 : ¬ (∀ (n : ℕ) (g : ℝ → ℝ), RH.Thesis.IsWindow (↑n) g) := fun h => by
  have := (h 0 (fun _ => 1)).support 1; norm_num at this

/-- `∀ (s : ℂ), 1 ≤ s.re` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f23 : ¬ (∀ (s : ℂ), 1 ≤ s.re) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (n : ℕ), 10 ^ 10 ≤ n - 1` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f24 : ¬ (∀ (n : ℕ), 10 ^ 10 ≤ n - 1) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (g : ℝ → ℝ), RH.LevinsonStep.IsBump 0 (Real.log 2) g` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f25 : ¬ (∀ (g : ℝ → ℝ), RH.LevinsonStep.IsBump 0 (Real.log 2) g) := fun h => by
  have := (h (fun _ => 1)).support (-1) (Or.inl (by norm_num)); norm_num at this

/-- `∀ (g : ℝ → ℝ), RH.OddPrimeTwo.IsOddWindow 2 g` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f26 : ¬ (∀ (g : ℝ → ℝ), RH.OddPrimeTwo.IsOddWindow 2 g) := fun h => by
  have := (h (fun _ => 1)).odd 0; norm_num at this

/-- `∀ (D : ℝ), 0 < D` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f27 : ¬ (∀ (D : ℝ), 0 < D) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (D : ℝ), 7 / 2 < D` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f28 : ¬ (∀ (D : ℝ), 7 / 2 < D) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (x : ℝ), x ^ Real.goldenRatio ≤ 17 / 10` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 2 doors. -/
theorem f29 : ¬ (∀ (x : ℝ), x ^ Real.goldenRatio ≤ 17 / 10) := fun h => by
  have h1 := h 4
  have : (4:ℝ) ≤ 4 ^ Real.goldenRatio := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) Real.one_lt_goldenRatio.le
  linarith

/-- `∀ (D : ℝ) (n : ℕ), D ≠ 8 * ↑n + 12` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f30 : ¬ (∀ (D : ℝ) (n : ℕ), D ≠ 8 * ↑n + 12) := fun h => h 12 0 (by norm_num)

/-- `∀ (D T : ℝ), RH.FoldStepChase.RungDefiniteUpTo D T` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f31 : ¬ (∀ (D T : ℝ), RH.FoldStepChase.RungDefiniteUpTo D T) := fun h => by
  have := h (-8) 0
  unfold RH.FoldStepChase.RungDefiniteUpTo at this
  exact this 0 (by norm_num) (by simp only [RH.FoldOrbits.rungM]; norm_num [zeta_neg_two])

/-- `∀ (D t : ℝ), RH.EisensteinPoint.eisL (↑D / 4) (1 / 2 + ↑t * Complex.I) ≠ 0` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f32 : ¬ (∀ (D t : ℝ), RH.EisensteinPoint.eisL (↑D / 4) (1 / 2 + ↑t * Complex.I) ≠ 0) := fun h => h (-8) 0 (by simp only [RH.EisensteinPoint.eisL]; norm_num [zeta_neg_two])

/-- `∀ (D t : ℝ), RH.FoldOrbits.completedRung D (↑D / 4 + ↑t * Complex.I) ≠ 0` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f33 : ¬ (∀ (D t : ℝ), RH.FoldOrbits.completedRung D (↑D / 4 + ↑t * Complex.I) ≠ 0) := fun h => h (-8) 0 (by simp only [RH.FoldOrbits.completedRung, RH.FoldOrbits.rungM]; norm_num [zeta_neg_two])

/-- `∀ (D t : ℝ), riemannZeta (↑D / 4 + ↑t * Complex.I) ≠ 0 ∧ riemannZeta (1 - ↑D / 4 + ↑t * Complex.I) ≠ 0` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f34 : ¬ (∀ (D t : ℝ), riemannZeta (↑D / 4 + ↑t * Complex.I) ≠ 0 ∧ riemannZeta (1 - ↑D / 4 + ↑t * Complex.I) ≠ 0) := fun h => (h (-8) 0).1 (by norm_num [zeta_neg_two])

/-- `∀ (D' : ℝ), 2 ≤ D'` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f35 : ¬ (∀ (D' : ℝ), 2 ≤ D') := fun h => absurd (h 0) (by norm_num)

/-- `∀ (D' : ℝ), 4 * (41999 / 48000) < D'` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f36 : ¬ (∀ (D' : ℝ), 4 * (41999 / 48000) < D') := fun h => absurd (h 0) (by norm_num)

/-- `∀ (D' : ℝ), D' < D'` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f37 : ¬ (∀ (D' : ℝ), D' < D') := fun h => lt_irrefl _ (h 0)

/-- `∀ (n : ℕ) (g : ℝ → ℝ), RH.Connections.WidenShell.ShellWindow (n - 1) g` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f38 : ¬ (∀ (n : ℕ) (g : ℝ → ℝ), RH.Connections.WidenShell.ShellWindow (n - 1) g) := fun h => by
  have h0 := h 0 (fun _ => 1); unfold RH.Connections.WidenShell.ShellWindow at h0
  have := h0.1.support 1; norm_num at this

/-- `∀ (s : ℂ), 1 < s.re` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f40 : ¬ (∀ (s : ℂ), 1 < s.re) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (s : ℂ), 41999 / 48000 ≤ s.re` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f41 : ¬ (∀ (s : ℂ), 41999 / 48000 ≤ s.re) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (n : ℕ), 1 ≤ n - 1` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f42 : ¬ (∀ (n : ℕ), 1 ≤ n - 1) := fun h => absurd (h 0) (by norm_num)

/-- `∀ (x : ℝ), Real.log (x ^ Real.goldenRatio) ≤ 0.337` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f44 : ¬ (∀ (x : ℝ), Real.log (x ^ Real.goldenRatio) ≤ 0.337) := fun h => by
  have h1 := h (Real.exp 1); rw [Real.exp_one_rpow, Real.log_exp] at h1
  have := Real.one_lt_goldenRatio; norm_num at h1; linarith

/-- `∀ (D : ℝ), D < 12` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f45 : ¬ (∀ (D : ℝ), D < 12) := fun h => absurd (h 100) (by norm_num)

/-- `∀ (x : ℝ), x ^ Real.goldenRatio ≤ 2` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f46 : ¬ (∀ (x : ℝ), x ^ Real.goldenRatio ≤ 2) := fun h => by
  have h1 := h 4
  have : (4:ℝ) ≤ 4 ^ Real.goldenRatio := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) Real.one_lt_goldenRatio.le
  linarith

/-- `∀ (x : ℝ), x ^ Real.goldenRatio ≤ 7 / 2` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f47 : ¬ (∀ (x : ℝ), x ^ Real.goldenRatio ≤ 7 / 2) := fun h => by
  have h1 := h 4
  have : (4:ℝ) ≤ 4 ^ Real.goldenRatio := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) Real.one_lt_goldenRatio.le
  linarith

/-- `∀ (x : ℝ), x ^ Real.goldenRatio ≤ 7 / 5` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f48 : ¬ (∀ (x : ℝ), x ^ Real.goldenRatio ≤ 7 / 5) := fun h => by
  have h1 := h 4
  have : (4:ℝ) ≤ 4 ^ Real.goldenRatio := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) Real.one_lt_goldenRatio.le
  linarith

/-- `∀ (x : ℝ), x ^ Real.goldenRatio ≤ 8 / 5` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f49 : ¬ (∀ (x : ℝ), x ^ Real.goldenRatio ≤ 8 / 5) := fun h => by
  have h1 := h 4
  have : (4:ℝ) ≤ 4 ^ Real.goldenRatio := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) Real.one_lt_goldenRatio.le
  linarith

/-- `∀ (x : ℝ), x ^ Real.goldenRatio ≤ x` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f50 : ¬ (∀ (x : ℝ), x ^ Real.goldenRatio ≤ x) := fun h => by
  have h1 := h 4
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 4) Real.one_lt_goldenRatio
  rw [Real.rpow_one] at this; linarith

/-- `∀ (D : ℝ), D ≤ 4 + 1` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f51 : ¬ (∀ (D : ℝ), D ≤ 4 + 1) := fun h => absurd (h 100) (by norm_num)

/-- `∀ (D : ℝ), D ≤ 5` is false, so a door taking it as a hypothesis applies to nothing and is on no route.
Hypothesis of 1 door. -/
theorem f52 : ¬ (∀ (D : ℝ), D ≤ 5) := fun h => absurd (h 100) (by norm_num)

end RH.VacuousDoors

#hyp_refuted RH.WiringAuto.door_322 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_323 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_348 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_362 3 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_382 3 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_384 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_387 3 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_393 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_396 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_397 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_398 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_399 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_493 3 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_494 3 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_509 1 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_512 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_515 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_516 1 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_517 2 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_519 1 RH.VacuousDoors.f01
#hyp_refuted RH.WiringAuto.door_212 5 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_262 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_263 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_264 5 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_265 5 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_266 5 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_267 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_268 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_271 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_272 5 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_273 6 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_274 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_276 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_277 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_283 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_285 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_286 5 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_288 4 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_289 5 RH.VacuousDoors.f02
#hyp_refuted RH.WiringAuto.door_200 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_201 6 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_202 6 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_203 6 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_204 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_205 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_208 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_209 6 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_210 7 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_211 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_212 7 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_213 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_214 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_220 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_222 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_223 7 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_224 6 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_226 5 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_227 6 RH.VacuousDoors.f03
#hyp_refuted RH.WiringAuto.door_440 3 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_453 2 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_469 4 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_473 3 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_475 5 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_477 3 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_480 3 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_483 3 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_509 4 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_512 3 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_515 4 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_516 6 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_517 4 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_519 4 RH.VacuousDoors.f04
#hyp_refuted RH.WiringAuto.door_17 5 RH.VacuousDoors.f05
#hyp_refuted RH.WiringAuto.door_32 4 RH.VacuousDoors.f05
#hyp_refuted RH.WiringAuto.door_48 5 RH.VacuousDoors.f05
#hyp_refuted RH.WiringAuto.door_52 5 RH.VacuousDoors.f05
#hyp_refuted RH.WiringAuto.door_54 7 RH.VacuousDoors.f05
#hyp_refuted RH.WiringAuto.door_57 5 RH.VacuousDoors.f05
#hyp_refuted RH.WiringAuto.door_60 4 RH.VacuousDoors.f05
#hyp_refuted RH.WiringAuto.door_63 5 RH.VacuousDoors.f05
#hyp_refuted RH.WiringAuto.door_100 4 RH.VacuousDoors.f06
#hyp_refuted RH.WiringAuto.door_257 4 RH.VacuousDoors.f06
#hyp_refuted RH.WiringAuto.door_258 5 RH.VacuousDoors.f06
#hyp_refuted RH.WiringAuto.door_288 5 RH.VacuousDoors.f06
#hyp_refuted RH.WiringAuto.door_289 6 RH.VacuousDoors.f06
#hyp_refuted RH.WiringAuto.door_424 3 RH.VacuousDoors.f06
#hyp_refuted RH.WiringAuto.door_425 4 RH.VacuousDoors.f06
#hyp_refuted RH.WiringAuto.door_99 3 RH.VacuousDoors.f06
#hyp_refuted RH.WiringAuto.door_17 2 RH.VacuousDoors.f07
#hyp_refuted RH.WiringAuto.door_32 3 RH.VacuousDoors.f07
#hyp_refuted RH.WiringAuto.door_52 3 RH.VacuousDoors.f07
#hyp_refuted RH.WiringAuto.door_54 2 RH.VacuousDoors.f07
#hyp_refuted RH.WiringAuto.door_57 3 RH.VacuousDoors.f07
#hyp_refuted RH.WiringAuto.door_63 2 RH.VacuousDoors.f07
#hyp_refuted RH.WiringAuto.door_274 5 RH.VacuousDoors.f08
#hyp_refuted RH.WiringAuto.door_333 2 RH.VacuousDoors.f08
#hyp_refuted RH.WiringAuto.door_410 3 RH.VacuousDoors.f08
#hyp_refuted RH.WiringAuto.door_71 2 RH.VacuousDoors.f08
#hyp_refuted RH.WiringAuto.door_85 3 RH.VacuousDoors.f08
#hyp_refuted RH.WiringAuto.door_166 2 RH.VacuousDoors.f09
#hyp_refuted RH.WiringAuto.door_27 2 RH.VacuousDoors.f09
#hyp_refuted RH.WiringAuto.door_390 3 RH.VacuousDoors.f09
#hyp_refuted RH.WiringAuto.door_480 2 RH.VacuousDoors.f09
#hyp_refuted RH.WiringAuto.door_238 4 RH.VacuousDoors.f10
#hyp_refuted RH.WiringAuto.door_268 5 RH.VacuousDoors.f10
#hyp_refuted RH.WiringAuto.door_405 3 RH.VacuousDoors.f10
#hyp_refuted RH.WiringAuto.door_80 3 RH.VacuousDoors.f10
#hyp_refuted RH.WiringAuto.door_245 4 RH.VacuousDoors.f11
#hyp_refuted RH.WiringAuto.door_276 5 RH.VacuousDoors.f11
#hyp_refuted RH.WiringAuto.door_412 3 RH.VacuousDoors.f11
#hyp_refuted RH.WiringAuto.door_87 3 RH.VacuousDoors.f11
#hyp_refuted RH.WiringAuto.door_252 4 RH.VacuousDoors.f12
#hyp_refuted RH.WiringAuto.door_283 5 RH.VacuousDoors.f12
#hyp_refuted RH.WiringAuto.door_418 3 RH.VacuousDoors.f12
#hyp_refuted RH.WiringAuto.door_93 3 RH.VacuousDoors.f12
#hyp_refuted RH.WiringAuto.door_232 4 RH.VacuousDoors.f13
#hyp_refuted RH.WiringAuto.door_262 5 RH.VacuousDoors.f13
#hyp_refuted RH.WiringAuto.door_400 3 RH.VacuousDoors.f13
#hyp_refuted RH.WiringAuto.door_75 3 RH.VacuousDoors.f13
#hyp_refuted RH.WiringAuto.door_162 1 RH.VacuousDoors.f15
#hyp_refuted RH.WiringAuto.door_386 2 RH.VacuousDoors.f15
#hyp_refuted RH.WiringAuto.door_469 1 RH.VacuousDoors.f15
#hyp_refuted RH.WiringAuto.door_3 2 RH.VacuousDoors.f16
#hyp_refuted RH.WiringAuto.door_321 3 RH.VacuousDoors.f16
#hyp_refuted RH.WiringAuto.door_492 4 RH.VacuousDoors.f16
#hyp_refuted RH.WiringAuto.door_108 1 RH.VacuousDoors.f18
#hyp_refuted RH.WiringAuto.door_111 1 RH.VacuousDoors.f18
#hyp_refuted RH.WiringAuto.door_119 1 RH.VacuousDoors.f18
#hyp_refuted RH.WiringAuto.door_110 3 RH.VacuousDoors.f19
#hyp_refuted RH.WiringAuto.door_112 2 RH.VacuousDoors.f19
#hyp_refuted RH.WiringAuto.door_116 2 RH.VacuousDoors.f19
#hyp_refuted RH.WiringAuto.door_112 3 RH.VacuousDoors.f20
#hyp_refuted RH.WiringAuto.door_339 2 RH.VacuousDoors.f20
#hyp_refuted RH.WiringAuto.door_162 2 RH.VacuousDoors.f21
#hyp_refuted RH.WiringAuto.door_386 3 RH.VacuousDoors.f21
#hyp_refuted RH.WiringAuto.door_148 1 RH.VacuousDoors.f22
#hyp_refuted RH.WiringAuto.door_372 2 RH.VacuousDoors.f22
#hyp_refuted RH.WiringAuto.door_107 3 RH.VacuousDoors.f23
#hyp_refuted RH.WiringAuto.door_500 1 RH.VacuousDoors.f23
#hyp_refuted RH.WiringAuto.door_48 2 RH.VacuousDoors.f24
#hyp_refuted RH.WiringAuto.door_56 2 RH.VacuousDoors.f24
#hyp_refuted RH.WiringAuto.door_318 2 RH.VacuousDoors.f25
#hyp_refuted RH.WiringAuto.door_489 3 RH.VacuousDoors.f25
#hyp_refuted RH.WiringAuto.door_319 2 RH.VacuousDoors.f26
#hyp_refuted RH.WiringAuto.door_490 3 RH.VacuousDoors.f26
#hyp_refuted RH.WiringAuto.door_113 1 RH.VacuousDoors.f27
#hyp_refuted RH.WiringAuto.door_115 1 RH.VacuousDoors.f27
#hyp_refuted RH.WiringAuto.door_110 2 RH.VacuousDoors.f28
#hyp_refuted RH.WiringAuto.door_338 2 RH.VacuousDoors.f28
#hyp_refuted RH.WiringAuto.door_226 6 RH.VacuousDoors.f29
#hyp_refuted RH.WiringAuto.door_227 7 RH.VacuousDoors.f29
#hyp_refuted RH.WiringAuto.door_108 2 RH.VacuousDoors.f30
#hyp_refuted RH.WiringAuto.door_118 1 RH.VacuousDoors.f31
#hyp_refuted RH.WiringAuto.door_117 1 RH.VacuousDoors.f32
#hyp_refuted RH.WiringAuto.door_115 2 RH.VacuousDoors.f33
#hyp_refuted RH.WiringAuto.door_114 1 RH.VacuousDoors.f34
#hyp_refuted RH.WiringAuto.door_66 1 RH.VacuousDoors.f35
#hyp_refuted RH.WiringAuto.door_65 2 RH.VacuousDoors.f36
#hyp_refuted RH.WiringAuto.door_66 3 RH.VacuousDoors.f37
#hyp_refuted RH.WiringAuto.door_56 3 RH.VacuousDoors.f38
#hyp_refuted RH.WiringAuto.door_2 1 RH.VacuousDoors.f40
#hyp_refuted RH.WiringAuto.door_501 2 RH.VacuousDoors.f41
#hyp_refuted RH.WiringAuto.door_60 3 RH.VacuousDoors.f42
#hyp_refuted RH.WiringAuto.door_205 6 RH.VacuousDoors.f44
#hyp_refuted RH.WiringAuto.door_111 2 RH.VacuousDoors.f45
#hyp_refuted RH.WiringAuto.door_211 6 RH.VacuousDoors.f46
#hyp_refuted RH.WiringAuto.door_213 6 RH.VacuousDoors.f47
#hyp_refuted RH.WiringAuto.door_220 6 RH.VacuousDoors.f48
#hyp_refuted RH.WiringAuto.door_200 6 RH.VacuousDoors.f49
#hyp_refuted RH.WiringAuto.door_214 6 RH.VacuousDoors.f50
#hyp_refuted RH.WiringAuto.door_119 2 RH.VacuousDoors.f51
#hyp_refuted RH.WiringAuto.door_113 2 RH.VacuousDoors.f52

#print axioms RH.VacuousDoors.f01
#print axioms RH.VacuousDoors.f02
#print axioms RH.VacuousDoors.f03
#print axioms RH.VacuousDoors.f04
#print axioms RH.VacuousDoors.f05
#print axioms RH.VacuousDoors.f06
#print axioms RH.VacuousDoors.f07
#print axioms RH.VacuousDoors.f08
#print axioms RH.VacuousDoors.f09
#print axioms RH.VacuousDoors.f10
#print axioms RH.VacuousDoors.f11
#print axioms RH.VacuousDoors.f12
#print axioms RH.VacuousDoors.f13
#print axioms RH.VacuousDoors.f15
#print axioms RH.VacuousDoors.f16
#print axioms RH.VacuousDoors.f18
#print axioms RH.VacuousDoors.f19
#print axioms RH.VacuousDoors.f20
#print axioms RH.VacuousDoors.f21
#print axioms RH.VacuousDoors.f22
#print axioms RH.VacuousDoors.f23
#print axioms RH.VacuousDoors.f24
#print axioms RH.VacuousDoors.f25
#print axioms RH.VacuousDoors.f26
#print axioms RH.VacuousDoors.f27
#print axioms RH.VacuousDoors.f28
#print axioms RH.VacuousDoors.f29
#print axioms RH.VacuousDoors.f30
#print axioms RH.VacuousDoors.f31
#print axioms RH.VacuousDoors.f32
#print axioms RH.VacuousDoors.f33
#print axioms RH.VacuousDoors.f34
#print axioms RH.VacuousDoors.f35
#print axioms RH.VacuousDoors.f36
#print axioms RH.VacuousDoors.f37
#print axioms RH.VacuousDoors.f38
#print axioms RH.VacuousDoors.f40
#print axioms RH.VacuousDoors.f41
#print axioms RH.VacuousDoors.f42
#print axioms RH.VacuousDoors.f44
#print axioms RH.VacuousDoors.f45
#print axioms RH.VacuousDoors.f46
#print axioms RH.VacuousDoors.f47
#print axioms RH.VacuousDoors.f48
#print axioms RH.VacuousDoors.f49
#print axioms RH.VacuousDoors.f50
#print axioms RH.VacuousDoors.f51
#print axioms RH.VacuousDoors.f52
