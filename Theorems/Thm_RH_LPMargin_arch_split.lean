-- GENERATED statement from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.arch_split
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LPMargin_arch_split
import Definitions.Def_RH_LPMargin
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.LPMargin

section
open Complex
open Real

/-- **The archimedean part of `−φ′/φ` on the unitary line is even + odd Heisenberg kernel + `2 log 2`.**
`2 Re ψ(½ + ir) − 2 log π = k_even(r) + k_odd(r) + 2 log 2`, where `k_even = RH.Thesis.archKernel`
(Weil's kernel for `Γℝ(½+it)`) and `k_odd` is the same for `Γℝ(3/2+it)`.  So the scattering
phase sees BOTH parities (the full `ℤ²` lattice, `Λ(2s)` rather than `Λ(s)`). -/
@[blueprint "thm:rh-lpmargin-arch-split"]
theorem arch_split (r : ℝ) :
    2 * (Complex.digamma (1 / 2 + (r : ℂ) * Complex.I)).re - 2 * Real.log π =
      RH.Thesis.archKernel r + archOdd r + 2 * Real.log 2 := by p2m_exact_reverting @P2MW.S_RH_LPMargin_arch_split.solution

end

end RH.LPMargin
