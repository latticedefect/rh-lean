-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.integral_sq_Ex
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_integral_sq_Ex
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- For a level-x window with $x>1$, the integral of $\hat g^2E_x$ for the Euler-completed kernel $E_x$ equals the integral of $\hat g^2K_x$. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-integral-sq-ex"]
theorem integral_sq_Ex {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Ex x τ = ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_integral_sq_Ex.solution

end

end RH.Hammer.WeilCohnElkies
