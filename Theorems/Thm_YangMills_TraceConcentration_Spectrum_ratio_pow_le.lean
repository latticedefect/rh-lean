-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceConcentration) :: YangMills.TraceConcentration.Spectrum.ratio_pow_le
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean; laid out at the pin as module Plans.Nov15.TraceConcentration = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceConcentration_Spectrum_ratio_pow_le
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.TraceConcentration.Spectrum

section
open Finset
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)
variable [DecidableEq ι]

/-- **Every other eigenvalue is small relative to the largest**, when the defect is small. -/
@[blueprint "thm:yangmills-traceconcentration-spectrum-ratio-pow-le"]
theorem ratio_pow_le (n : ℕ) (hp : S.p n ≤ 1 / 4) (j : ι) (hj : j ≠ S.top) :
    (S.lam j / S.lam S.top) ^ n ≤ 2 * S.p n := by p2m_exact_reverting @P2MW.S_YangMills_TraceConcentration_Spectrum_ratio_pow_le.solution

end

end YangMills.TraceConcentration.Spectrum
