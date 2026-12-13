-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean@f555487d8 (whole file; commit f555487d8, plans 2026-11-22/hecke touch: ErgoBand) :: RH.ErgoBand.page_spectrum_dichotomy
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean; laid out at the pin as module Plans.Nov22.ErgoBand = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ErgoBand_page_spectrum_dichotomy
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.ErgoBand

section
open YangMills RH.TouchStep
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **No eigenvalue in the band**: under Ramanujan, every eigenvalue is the photon's `q + 1` (at the touch) or has
`|λ| ≤ 2√q` (a real angle). -/
@[blueprint "thm:rh-ergoband-page-spectrum-dichotomy"]
theorem page_spectrum_dichotomy (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hne : v ≠ 0) :
    lam = (F.q : ℝ) + 1 ∨ |lam| ≤ 2 * Real.sqrt F.q := by p2m_exact_reverting @P2MW.S_RH_ErgoBand_page_spectrum_dichotomy.solution

end

end RH.ErgoBand
