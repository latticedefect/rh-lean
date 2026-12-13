-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceConcentration) :: YangMills.TraceConcentration.Spectrum.mul_exp_le_two_mul
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean; laid out at the pin as module Plans.Nov15.TraceConcentration = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceConcentration_Spectrum_mul_exp_le_two_mul
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.TraceConcentration.Spectrum

section
open Finset
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- For `0 ≤ x ≤ 1/4`, `x · exp x ≤ 2x`. -/
@[blueprint "thm:yangmills-traceconcentration-spectrum-mul-exp-le-two-mul"]
lemma mul_exp_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) : x * Real.exp x ≤ 2 * x := by p2m_exact_reverting @P2MW.S_YangMills_TraceConcentration_Spectrum_mul_exp_le_two_mul.solution

end

end YangMills.TraceConcentration.Spectrum
