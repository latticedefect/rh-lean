-- GENERATED statement from intake/raw/plans_2026-11-01/polya/Polya.lean@1b5a8db (whole file; namespace RH.Door3 -> RH.Thesis.Polya; assembled from doors/door3/Door3.lean sections A-B and doors/hzero/HZero.lean sections 1-3 @eb68545, plus the unit-26 bridges) :: RH.Door3.HZero.polya_even
-- (intake copy intake/raw/plans_2026-11-01/polya/Polya.lean; laid out at the pin as module Plans.Nov01.Polya = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit26 (Stage 2 spans; namespaces `RH.Door3` -> `RH.Thesis.Polya`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Polya_HZero_polya_even
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.Polya.HZero

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Xi (xi)

/-- **Item 2**: Φ is even, `Φ(-u) = Φ(u)` — the Jacobi theta transformation, differentiated
twice (`psiInv1_eq`, `psiInv1_deriv_eq`) and combined with the algebraic bridge
(`phi_eq_psiD`). -/
@[blueprint "thm:thesis-polya-hzero-polya-even"]
theorem polya_even (u : ℝ) : Phi (-u) = Phi u := by p2m_exact_reverting @P2MW.S_RH_Thesis_Polya_HZero_polya_even.solution

end

end RH.Thesis.Polya.HZero
