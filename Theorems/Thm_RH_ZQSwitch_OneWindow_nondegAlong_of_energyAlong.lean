-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.nondegAlong_of_energyAlong
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_nondegAlong_of_energyAlong
import Definitions.Def_RH_ZQSwitch_OneWindow
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- For level-2 windows `ψ`, nonvanishing photon energy and a nonsingular path Gram matrix along the dilation path, with a nonzero path pole vector at every support `t ∈ [2, b]` (`EnergyAlong ψ b`), give `RH.Flips.NondegAlong ψ b`. Proof path: riemannHypothesis_of_widen_core (through widen_core), along the dilation path of RH.Flips from the level-2 base photonFree_le_two — the photon-energy condition supplies the nondegeneracy hypothesis of the dilation path. -/
@[blueprint "thm:rh-zqswitch-onewindow-nondegalong-of-energyalong"]
theorem nondegAlong_of_energyAlong {ψ : ι → ℝ → ℝ} (hψ : ∀ i, RH.Thesis.IsWindow 2 (ψ i)) {b : ℝ}
    (h : EnergyAlong ψ b) : RH.Flips.NondegAlong ψ b := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_nondegAlong_of_energyAlong.solution

end

end RH.ZQSwitch.OneWindow
