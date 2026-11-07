-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.weilForm_ge_of_magicP
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_weilForm_ge_of_magicP
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- **The magic constant bounds the pole term.** A magic certificate `WeilMagicP x` (`x > 1`; the Euler-completed kernel plus far cosines plus `c` times the photon kernel, pointwise `≥ 0`) gives `weilForm x g ≥ (2 − c) M₀(g)²` for every level-`x` window, photon-free or not: the photon kernel reads the pole, the far cosines read nothing. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the magic constant c of a certificate at level x bounds the photon depth of every span at that level, and c ≤ 2 gives whole-form positivity there. -/
@[blueprint "thm:rh-zqswitch-onewindow-weilform-ge-of-magicp"]
theorem weilForm_ge_of_magicP {x : ℝ} (hx : 1 < x) (C : RH.Hammer.WeilCohnElkies.WeilMagicP x) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    (2 - C.c) * RH.Thesis.poleMoment g ^ 2 ≤ RH.Thesis.weilForm x g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_weilForm_ge_of_magicP.solution

end

end RH.ZQSwitch.OneWindow
