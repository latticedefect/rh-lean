-- VENDORED from intake/raw/plans_2026-11-15/wiring_pass/WiringPass.lean@12d8516f (whole file, sealed as it is; source sha256 023a39bba6ab08d01d5225a269a3041dceec17df10ee5eb35abc85225e30ff1f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Paths_FirstFailure_rh_of_allLevels
import Theorems.Thm_RH_Hammer_WeilCohnElkies_pfLevel_of_magic
import Theorems.Thm_RH_Hammer_WeilCohnElkies_pfLevel_of_magicD
import Theorems.Thm_RH_Bet_photonFree_iff_S3
import Theorems.Thm_RH_Bet_pfAt_iff_full
import Theorems.Thm_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_WeilParity_riemannHypothesis_of_sectors
import Theorems.Thm_RH_NaturalHodge_oddLinear_iff
import Theorems.Thm_RH_FoldOrbits_rh_of_rungDefinite
import Theorems.Thm_RH_FoldStepChase_rungDefinite_iff_forall_upTo
import Theorems.Thm_RH_FoldOrbits_rh_of_foldStep
import Theorems.Thm_RH_FoldOrbits_orbitFoldStep_iff_foldStep
import Vendor.Whole.Nov01.BCSpec
import Vendor.Whole.Nov03.DoorWiden
import Vendor.Whole.Nov05.EFBridge
import Vendor.Whole.Nov05.CollapseBridge

/-!
# WiringPass — sealed results that no door used, applied to the doors whose hypotheses they give

Each theorem here is a door: an existing sealed door applied to a sealed theorem that proves or reduces its hypothesis.
The pairs were found from Lean (`WireCore.lean`: every hypothesis of every door against every sealed statement).
-/

namespace RH.WiringPass

open RH.Thesis

private theorem one_lt_cast {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) < n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The Bost–Connes dominance inequality at every integer level gives `RiemannHypothesis`. Route: the level chain
(`rh_of_allLevels`), each level read as the dominance of the arithmetic sum by the pole, archimedean and Dirichlet terms. -/
theorem riemannHypothesis_of_bostConnes_dominance
    (h : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow (n : ℝ) g → poleMoment g = 0 →
      2 * RH.BostConnes.lamSum (n : ℝ) * autocorr g 0
        ≤ 2 * poleMoment g ^ 2 + RH.BostConnes.arch g + RH.BostConnes.dirichlet (n : ℝ) g) :
    _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn g hw hp =>
    (RH.BostConnes.weilForm_nonneg_iff_dominance hw).mpr (h n hn g hw hp)

/-- A magic function at every integer level gives `RiemannHypothesis`. Route: the level chain, each level from `WeilMagic`. -/
theorem riemannHypothesis_of_magic
    (H : ∀ n : ℕ, 2 ≤ n → Nonempty (RH.Hammer.WeilCohnElkies.WeilMagic (n : ℝ))) : _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn =>
    (H n hn).elim fun M => RH.Hammer.WeilCohnElkies.pfLevel_of_magic (one_lt_cast hn) M

/-- A magic function with density at every integer level gives `RiemannHypothesis`. Route: the level chain, each level
from `WeilMagicD`. -/
theorem riemannHypothesis_of_magicD
    (H : ∀ n : ℕ, 2 ≤ n → Nonempty (RH.Hammer.WeilCohnElkies.WeilMagicD (n : ℝ))) : _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn =>
    (H n hn).elim fun M => RH.Hammer.WeilCohnElkies.pfLevel_of_magicD (one_lt_cast hn) M

/-- The condition `S3` at the cut-off, at every level, gives `RiemannHypothesis`. Route: pole-free positivity, which `S3`
is equivalent to, then the zero-free door. -/
theorem riemannHypothesis_of_S3 (h : ∀ x : ℝ, 1 < x → RH.Bet.S3 x (RH.Bet.Tcut x)) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero
    (RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree (RH.Bet.photonFree_iff_S3.mpr h))

/-- Domination of the negative part of the kernel by the positive part, at every integer level, gives
`RiemannHypothesis`. Route: the level chain, each level in its spectral form. -/
theorem riemannHypothesis_of_kernel_domination
    (h : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow (n : ℝ) g → poleMoment g = 0 →
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * RH.Bet.Kneg (n : ℝ) τ
        ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * RH.Bet.Kpos (n : ℝ) τ) :
    _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn => (RH.Bet.pfAt_iff_full (n : ℝ)).mpr (h n hn)

/-- Positivity of the form at every cut above each integer level, on that level's pole-free windows, gives
`RiemannHypothesis`. Route: the level chain, each level read over all its cuts. -/
theorem riemannHypothesis_of_all_cuts
    (h : ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, (n : ℝ) ≤ x → ∀ g : ℝ → ℝ, IsWindow (n : ℝ) g → poleMoment g = 0 →
      0 ≤ weilForm x g) : _root_.RiemannHypothesis :=
  RH.Paths.FirstFailure.rh_of_allLevels fun n hn =>
    (RH.Plans.DoorWiden.pfLevel_iff_all_cuts (one_lt_cast hn)).mpr (h n hn)

/-- The lines of the two-dimensional rung give `RiemannHypothesis` through the explicit formula: they make the off-line
sum vanish on every pole-free window. -/
theorem riemannHypothesis_of_d2Lines_explicit (h : RH.DimensionCollapse.D2Lines) : _root_.RiemannHypothesis :=
  RH.EFBridge.riemannHypothesis_of_offLine_zero (RH.CollapseBridge.offLine_zero_of_d2Lines h)

/-- The lines of the four-dimensional rung give `RiemannHypothesis` through the explicit formula. -/
theorem riemannHypothesis_of_d4Lines_explicit (h : RH.DimensionCollapse.D4Lines) : _root_.RiemannHypothesis :=
  RH.EFBridge.riemannHypothesis_of_offLine_zero (RH.CollapseBridge.d4Lines_iff_offLine_zero.mp h)

/-- The lines of the `E₈` rung give `RiemannHypothesis` through the explicit formula. -/
theorem riemannHypothesis_of_e8Lines_explicit (h : RH.DimensionCollapse.E8Lines) : _root_.RiemannHypothesis :=
  RH.EFBridge.riemannHypothesis_of_offLine_zero (RH.CollapseBridge.e8Lines_iff_offLine_zero.mp h)

/-- The sector door with its odd sector supplied by a linear realisation. Route: the even/odd split of Weil positivity. -/
theorem riemannHypothesis_of_oddLinearRealisation (hW : RH.WeilParity.WeilCriterion)
    (harch : ∀ g : ℝ → ℝ, RH.WeilParity.IsTest g → RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g))
    (heven : RH.WeilParity.EvenSectorPositive) (R : RH.NaturalHodge.OddLinearRealisation) : _root_.RiemannHypothesis :=
  RH.WeilParity.riemannHypothesis_of_sectors hW harch heven (RH.NaturalHodge.oddLinear_iff.mp ⟨R⟩).1

/-- Definiteness of every rung in `(2, 4]` up to every height gives `RiemannHypothesis`. Route: the rung door, each rung
read height by height. -/
theorem riemannHypothesis_of_rungDefiniteUpTo
    (h : ∀ D : ℝ, 2 < D → D ≤ 4 → ∀ T : ℝ, RH.FoldStepChase.RungDefiniteUpTo D T) : _root_.RiemannHypothesis :=
  RH.FoldOrbits.rh_of_rungDefinite fun D h2 h4 => (RH.FoldStepChase.rungDefinite_iff_forall_upTo D).mpr (h D h2 h4)

/-- The fold step in its orbit form gives `RiemannHypothesis`. Route: the fold-step door. -/
theorem riemannHypothesis_of_orbitFoldStep (h : RH.FoldOrbits.OrbitFoldStep) : _root_.RiemannHypothesis :=
  RH.FoldOrbits.rh_of_foldStep (RH.FoldOrbits.orbitFoldStep_iff_foldStep.mp h)

end RH.WiringPass

