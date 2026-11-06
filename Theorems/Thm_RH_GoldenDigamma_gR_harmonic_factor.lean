-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.gR_harmonic_factor
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_gR_harmonic_factor
import Definitions.Def_RH_Lattice_GoldenDigamma
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- `(gR - (2 * cos (2π/5)) • 1) * (gR - (2 * cos (4π/5)) • 1) = 0`. -/
@[blueprint "thm:rh-goldendigamma-gr-harmonic-factor"]
theorem gR_harmonic_factor :
    (gR - (2 * Real.cos (2 * π / 5)) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *
      (gR - (2 * Real.cos (4 * π / 5)) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) = 0 := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_gR_harmonic_factor.solution

end

end RH.GoldenDigamma
