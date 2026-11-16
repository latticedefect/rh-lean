-- VENDORED from intake/raw/plans_2026-11-15/wiring_pass/WiringPass2.lean@8dfccd9a (whole file, sealed as it is; source sha256 b4c92e61ecab37ccfdd3cc387448e6315112cc1608d41fc8b46bf2524bfe584d): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Paths_FirstFailure_rh_of_allLevels
import Theorems.Thm_RH_LevinsonStep_pfLevel_of_statPos
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_of_step
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Hammer_WidenHammer_widen_iff_dilation
import Theorems.Thm_RH_FoldOrbits_rh_of_rungDefinite
import Theorems.Thm_RH_FoldOrbits_rungDefinite_iff_completed
import Theorems.Thm_RH_FoldStepChase_rungs_definite_of_sevenEighths
import Theorems.Thm_RH_Bet_pfAt_of_S3
import Theorems.Thm_RH_Bet_pfAt_of_IR_nonneg
import Vendor.Whole.Nov03.DoorWiden
import Vendor.Whole.Nov03.WidenPrime

/-!
# WiringPass2 — the second set: sealed results that no door used, applied to the doors whose hypotheses they give
-/

namespace RH.WiringPass

open RH.Thesis

private theorem one_lt_cast' {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) < n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Stationary positivity at the logarithm of every integer level gives `RiemannHypothesis`. Route: the level chain, each
level from Levinson's stationary form. -/
theorem riemannHypothesis_of_statPos
    (h : ∀ n : ℕ, 2 ≤ n → RH.LevinsonStep.StatPos (Real.log (n : ℝ))) : _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn => RH.LevinsonStep.pfLevel_of_statPos (one_lt_cast' hn) (h n hn)

/-- The level statement in the form `PFL 1`, at every integer level, gives `RiemannHypothesis`. Route: the level chain. -/
theorem riemannHypothesis_of_pfl_one
    (h : ∀ n : ℕ, 2 ≤ n → RH.Plans.DoorWiden.PFL 1 (n : ℝ)) : _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn => (RH.Plans.DoorWiden.pfL_one_iff (n : ℝ)).mp (h n hn)

/-- Widening by at most one, from any real level `x ≥ 2`, gives `RiemannHypothesis`. Route: the widening step of the live
path, taken over real levels. -/
theorem riemannHypothesis_of_real_step
    (h : ∀ x : ℝ, 2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ y : ℝ, x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core (RH.Stitch.TransferStep.widen_core_of_step h)

/-- The dilation step at every integer level gives `RiemannHypothesis`. Route: the widening step of the live path, read
after dilating the window back to the lower level. -/
theorem riemannHypothesis_of_dilationStep
    (h : ∀ n : ℕ, 2 ≤ n → RH.Hammer.WidenHammer.DilationStep n) : _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ => (RH.Hammer.WidenHammer.widen_iff_dilation n hn).mpr (h n hn)

/-- Non-vanishing of the completed rung function on its own line, at every rung in `(2, 4]`, gives `RiemannHypothesis`.
Route: the rung door, each rung read through its completed function. -/
theorem riemannHypothesis_of_completedRung
    (h : ∀ D : ℝ, 2 < D → D ≤ 4 → ∀ t : ℝ, RH.FoldOrbits.completedRung D ((D : ℂ) / 4 + (t : ℂ) * Complex.I) ≠ 0) :
    _root_.RiemannHypothesis :=
  RH.FoldOrbits.rh_of_rungDefinite fun D h2 h4 =>
    (RH.FoldOrbits.rungDefinite_iff_completed (by linarith)).mpr (h D h2 h4)

/-- A zero-free half-plane `Re s > 7/8` together with the rungs in `(2, 7/2]` gives `RiemannHypothesis`. Route: the rung
door; the rungs in `(7/2, 4]` follow from the zero-free half-plane. -/
theorem riemannHypothesis_of_sevenEighths_and_low_rungs
    (h78 : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0)
    (hlow : ∀ D : ℝ, 2 < D → D ≤ 7 / 2 → RH.FoldOrbits.RungDefinite D) : _root_.RiemannHypothesis :=
  RH.FoldOrbits.rh_of_rungDefinite fun D h2 h4 =>
    (le_or_gt D (7 / 2)).elim (fun hD => hlow D h2 hD)
      (fun hD => RH.FoldStepChase.rungs_definite_of_sevenEighths h78 D hD h4)

/-- The condition `S3` at some height at or above the cut-off, at every integer level, gives `RiemannHypothesis`. Route:
the level chain. -/
theorem riemannHypothesis_of_S3_above_cut
    (h : ∀ n : ℕ, 2 ≤ n → ∃ T : ℝ, RH.Bet.Tcut (n : ℝ) ≤ T ∧ RH.Bet.S3 (n : ℝ) T) : _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn =>
    let ⟨_, hT, hS⟩ := h n hn
    RH.Bet.pfAt_of_S3 hT hS

/-- Non-negativity of the low-frequency form `IR` at some height at or above the cut-off, at every integer level, gives
`RiemannHypothesis`. Route: the level chain. -/
theorem riemannHypothesis_of_IR_nonneg
    (h : ∀ n : ℕ, 2 ≤ n → ∃ T : ℝ, RH.Bet.Tcut (n : ℝ) ≤ T ∧
      ∀ g : ℝ → ℝ, IsWindow (n : ℝ) g → poleMoment g = 0 → 0 ≤ RH.Bet.IR (n : ℝ) T g) : _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn =>
    let ⟨_, hT, hI⟩ := h n hn
    RH.Bet.pfAt_of_IR_nonneg hT hI

/-- A certificate at every prime power, with the free steps, gives `RiemannHypothesis`. Route: the prime-by-prime
widening door. -/
theorem riemannHypothesis_of_primeCerts
    (hP : ∀ p k : ℕ, Nat.Prime p → k ≠ 0 → ∃ c : ℝ, RH.Plans.WidenPrime.PrimeCert p k c)
    (hF : ∀ n : ℕ, 2 ≤ n → ¬IsPrimePow n → RH.Plans.WidenPrime.FreeStep n) : _root_.RiemannHypothesis :=
  RH.Plans.WidenPrime.rh_of_steps (fun p k hp hk => let ⟨_, hc⟩ := hP p k hp hk; RH.Plans.WidenPrime.primeStep_of_cert hc) hF

/-- The level statement just above every prime power, with the free steps, gives `RiemannHypothesis`. Route: the
prime-by-prime widening door. -/
theorem riemannHypothesis_of_prime_power_levels
    (hP : ∀ p k : ℕ, Nat.Prime p → k ≠ 0 → RH.Thesis.Transfer.PFLevel ((p ^ k : ℕ) + 1))
    (hF : ∀ n : ℕ, 2 ≤ n → ¬IsPrimePow n → RH.Plans.WidenPrime.FreeStep n) : _root_.RiemannHypothesis :=
  RH.Plans.WidenPrime.rh_of_steps (fun p k hp hk => (RH.Plans.WidenPrime.primeStep_iff_pfLevel hp hk).mpr (hP p k hp hk)) hF

end RH.WiringPass
