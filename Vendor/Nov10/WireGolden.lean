-- VENDORED from intake/raw/plans_2026-11-10/wire_golden/WireGolden.lean@d5336cf4 (whole file; commit d5336cf4, the doors of the magic map and the fold step): the module laid out at Gate A as Plans.Nov10.WireGolden, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit61. Do not edit; regenerate.
import Vendor.Nov07.MagicMap
import Vendor.Nov08.FoldStep
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_two
import Theorems.Thm_RH_FoldOrbits_rh_of_foldStep
import Definitions.Def_FoldStep
import Definitions.Def_MagicMap

/-!
# The doors of the Poincaré form of the step and of the fold-step abscissa

Each door puts one result on a route. The step at `n ≥ 3` in Poincaré form (near and prime jump energy at least
`−rungMass n · ‖g‖²` on pole-free level-`(n+1)` windows), given photon-free positivity at level `n`, gives RH, the case
`n = 2` being the widening step at `2`. The first fold step is the quasi-Riemann hypothesis, so the fold route splits into a
zero-free half-plane `Re s > θ` with `θ < 1` and the fold step at every rung `2 < D < 4`; in the language of zero-free
half-planes, the same split is the quasi-Riemann hypothesis and the widening of every zero-free half-plane `Re s > c` with
`½ < c < 1`.
-/

namespace RH.ZQSwitch.MagicMap.Wire

open RH.Thesis RH.Thesis.LevyEnergy RH.ZQSwitch.MagicMap

/-- Mathlib's `RiemannHypothesis` follows if, for every natural number `n ≥ 3` with photon-free positivity at level `n`
(`PFLevel n`), every window `g` of level `n + 1` with zero pole moment has near archimedean jump energy at the length
`log (n + 1)` plus prime jump energy at level `n` at least `−rungMass n · ∫ g²`. Proof path: riemannHypothesis_of_widen_core
(the widening step at every `n ≥ 2` gives RH) — this hypothesis is the widening step for `n ≥ 3` in Poincaré form, by
widen_core_iff_poincare, and the case `n = 2` is widen_core_two, so what is left is the step for `n ≥ 3`. -/
theorem riemannHypothesis_of_poincare_ge_three_vendored
    (H : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → ∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      -rungMass n * (∫ w, g w ^ 2) ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn hP g hg hM => by
    rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
    · exact RH.Stitch.TransferStep.widen_core_two g hg hM
    · exact (widen_core_iff_poincare_vendored hn).mpr (H n h3 hP) g hg hM

end RH.ZQSwitch.MagicMap.Wire

namespace RH.FoldStepChase.Wire

open RH.FoldOrbits RH.FoldStepChase

/-- Mathlib's `RiemannHypothesis` follows if `ζ` has no zero on some half-plane `Re s > θ` with `θ < 1` (the
quasi-Riemann hypothesis) and the fold step holds at every rung `2 < D < 4`: whenever every rung in `(D, 5]` is definite,
some interval `(D − ε, D]` of rungs above `2` is definite. Proof path: rh_of_foldStep (the fold step at every rung
`2 < D ≤ 4` gives RH) — the rung `D = 4` of its hypothesis is the quasi-Riemann hypothesis, by
foldStepAt_four_iff_quasiRH, so the route's open input splits into that half-plane and the rungs below `4`. -/
theorem riemannHypothesis_of_quasiRH_and_foldStepAt_vendored
    (hq : ∃ θ : ℝ, θ < 1 ∧ ZeroFreeAbove θ) (h : ∀ D : ℝ, 2 < D → D < 4 → FoldStepAt D) :
    RiemannHypothesis :=
  rh_of_foldStep fun D h2 h4 => by
    rcases h4.lt_or_eq with hlt | rfl
    · exact h D h2 hlt
    · exact foldStepAt_four_iff_quasiRH_vendored.mpr hq

/-- Mathlib's `RiemannHypothesis` follows if `ζ` has no zero on some half-plane `Re s > θ` with `θ < 1` and, for every
`½ < c < 1`, a zero-free half-plane `Re s > c` is contained in a zero-free half-plane `Re s > θ` with `θ < c`. Proof path:
rh_iff_abscissa (RH is the statement that the zero-free abscissa of `ζ` never stops above `½`) — the abscissa `c = 1` is the
quasi-Riemann hypothesis and the abscissas `½ < c < 1` are the remaining steps of the fold route. -/
theorem riemannHypothesis_of_quasiRH_and_abscissa_vendored
    (hq : ∃ θ : ℝ, θ < 1 ∧ ZeroFreeAbove θ)
    (h : ∀ c : ℝ, 1 / 2 < c → c < 1 → ZeroFreeAbove c → ∃ θ : ℝ, θ < c ∧ ZeroFreeAbove θ) :
    RiemannHypothesis :=
  rh_iff_abscissa_vendored.mpr fun c hc1 hc2 hZ => by
    rcases hc2.lt_or_eq with hlt | rfl
    · exact h c hc1 hlt hZ
    · exact hq

end RH.FoldStepChase.Wire
