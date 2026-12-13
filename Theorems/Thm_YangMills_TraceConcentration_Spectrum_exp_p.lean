-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceConcentration) :: YangMills.TraceConcentration.Spectrum.exp_p
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean; laid out at the pin as module Plans.Nov15.TraceConcentration = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceConcentration_Spectrum_exp_p
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.TraceConcentration.Spectrum

section
open Finset
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

@[blueprint "thm:yangmills-traceconcentration-spectrum-exp-p"]
lemma exp_p (n : ℕ) : Real.exp (S.p n) = S.Z n ^ 2 / S.Z (2 * n) := by p2m_exact_reverting @P2MW.S_YangMills_TraceConcentration_Spectrum_exp_p.solution

end

end YangMills.TraceConcentration.Spectrum
