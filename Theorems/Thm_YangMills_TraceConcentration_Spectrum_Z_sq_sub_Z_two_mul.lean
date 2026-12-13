-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceConcentration) :: YangMills.TraceConcentration.Spectrum.Z_sq_sub_Z_two_mul
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceConcentration.lean; laid out at the pin as module Plans.Nov15.TraceConcentration = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceConcentration_Spectrum_Z_sq_sub_Z_two_mul
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.TraceConcentration.Spectrum

section
open Finset
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)
variable [DecidableEq ι]

/-- **The trace on the swap-odd part of two copies.** `Z n ^ 2` is the trace of the `n`-th power on two copies of the system, and `Z (2n)` is the trace of the same operator with the swap of the two copies inserted (two sheets of period `n` joined crosswise are one sheet of period `2n`). Their difference is the sum of `λ_iⁿ λ_jⁿ` over ordered pairs `i ≠ j`: twice the trace on the antisymmetric part, which contains no vacuum. So the defect of doubling, `exp (p n) − 1 = (Z n ^ 2 − Z (2n)) / Z (2n)`, is the swap-odd trace over the swap-twisted trace (`contractsAt_iff_area` is the same sector for one transfer step). -/
@[blueprint "thm:yangmills-traceconcentration-spectrum-z-sq-sub-z-two-mul"]
theorem Z_sq_sub_Z_two_mul (n : ℕ) :
    S.Z n ^ 2 - S.Z (2 * n) = ∑ i, ∑ j ∈ univ.erase i, S.lam i ^ n * S.lam j ^ n := by p2m_exact_reverting @P2MW.S_YangMills_TraceConcentration_Spectrum_Z_sq_sub_Z_two_mul.solution

end

end YangMills.TraceConcentration.Spectrum
