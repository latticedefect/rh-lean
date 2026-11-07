-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.energy_le_of_magicP
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_energy_le_of_magicP
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- With a magic certificate of photon constant `c > 0` at level `x`, every span of level-`x` windows with a photon of negative energy has energy `R ≤ −1/c`. The certificate's `c` bounds the photon depth `1/|R|` of every span. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the magic constant bounds the photon depth, and c ≤ 2 gives the energy margin R ≤ -1/2. -/
@[blueprint "thm:rh-zqswitch-onewindow-energy-le-of-magicp"]
theorem energy_le_of_magicP [DecidableEq ι] {x : ℝ} (hx : 1 < x) (C : RH.Hammer.WeilCohnElkies.WeilMagicP x)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow x (φ i)) (x₀ : ι → ℝ)
    (hx₀ : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) (hc : 0 < C.c) :
    RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ ≤ -1 / C.c := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_energy_le_of_magicP.solution

end

end RH.ZQSwitch.OneWindow
