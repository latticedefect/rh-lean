-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.pole_phiV_ge
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_pole_phiV_ge
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- The pole pairing of `Φ` is at least `−4 sinh(L/2) Φ(0)`: `2 cosh(y/2) ≥ 0`, `Φ ≥ −Φ(0)` and
`∫₀ᴸ 2 cosh(y/2) dy = 4 sinh(L/2)`. -/
@[blueprint "thm:rh-connesvsquad-pole-phiv-ge"]
theorem pole_phiV_ge {L : ℝ} (hL : 0 < L) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    -(4 * Real.sinh (L / 2)) * phiV L v 0 ≤ ∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * phiV L v y := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_pole_phiV_ge.solution

end

end RH.ConnesVSQuad
