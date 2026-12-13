-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceConcentration) :: YangMills.TraceConcentration.Spectrum.Z_two_mul_le_top
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean; laid out at the pin as module Plans.Nov15.TraceConcentration = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceConcentration_Spectrum_Z_two_mul_le_top
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.TraceConcentration.Spectrum

section
open Finset
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

@[blueprint "thm:yangmills-traceconcentration-spectrum-z-two-mul-le-top"]
lemma Z_two_mul_le_top (n : ℕ) : S.Z (2 * n) ≤ S.lam S.top ^ n * S.Z n := by p2m_exact_reverting @P2MW.S_YangMills_TraceConcentration_Spectrum_Z_two_mul_le_top.solution

end

end YangMills.TraceConcentration.Spectrum
