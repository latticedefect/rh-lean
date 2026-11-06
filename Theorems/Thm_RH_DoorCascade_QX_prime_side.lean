-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.QX_prime_side
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_QX_prime_side
import Definitions.Def_RH_Tower_DoorCascade
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_LevelArith
import Definitions.Def_RH_CMStrip_LevelInv
import Definitions.Def_RH_CMStrip_Qlevel
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_Theta
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
open RH.CMStrip RH.CMStrip.StripLevel
variable {Tg : StripTarget}

/-- For a StripLevel L and entire test functions Phi, Psi, with Lam nonzero on the horizontal edges and the left line Re s = 2 - X, QX L X b T Phi Psi equals (2 pi i)^-1 times a combination of the two horizontal edge integrals hEdge, the right vertical integral involving L.q, logDeriv Gamma and the von Mangoldt L-series, and the left vertical integral involving logDeriv of the completed theta function. Proof path: CMStrip route (no door; CMStrip.* unused by any route) — Q^(X) as edges via sealed StripLevel.Qlevel_edges (statement is the sealed Qlevel_edges rephrased at a=2-X) -/
@[blueprint "thm:rh-doorcascade-qx-prime-side"]
theorem QX_prime_side (L : StripLevel Tg) {X b T : ℝ} (hab : 2 - X ≤ b) (hb : 9 / 2 < b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, 2 - X ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = 2 - X → |s.im| ≤ T → L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    QX L X b T Φ Ψ = (2 * Real.pi * Complex.I)⁻¹ *
      (L.hEdge (2 - X) b (-T) (hPair Φ Ψ) - L.hEdge (2 - X) b T (hPair Φ Ψ)
        + Complex.I * (∫ y : ℝ in (-T)..T, hPair Φ Ψ ((b : ℂ) + y * Complex.I) *
            (Complex.log (((Real.sqrt L.q / (2 * Real.pi) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * Complex.I)
              - LSeries ⇑(WeilWindow.vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * Complex.I)))
        - Complex.I * (∫ y : ℝ in (-T)..T, hPair Φ Ψ (((2 - X : ℝ) : ℂ) + y * Complex.I) *
            (-logDeriv (Theta.completed L.D L.coeff L.q) (2 - (((2 - X : ℝ) : ℂ) + y * Complex.I))))) := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_QX_prime_side.solution

end

end RH.DoorCascade
