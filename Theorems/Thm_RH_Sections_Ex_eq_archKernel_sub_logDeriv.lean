-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel) :: RH.Sections.Ex_eq_archKernel_sub_logDeriv
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsLevel.lean; laid out at the pin as module Plans.Nov14.SectionsLevel = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_Ex_eq_archKernel_sub_logDeriv
import Definitions.Def_U63_SectionsLevel
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Sections

noncomputable section
open RH.Thesis RH.Hammer.WeilCohnElkies

/-- **The level kernel is the Grassmann determinant's logarithmic derivative on the critical line.** For every
`x` and `τ`: `Ex x τ = archKernel τ − 2 Re (eulerDet'/eulerDet)(1/2 + iτ)` with the determinant over the primes `≤ x`.
Proof path: at every level the prime side of the certificate kernel is one object, the determinant of that level. -/
@[blueprint "thm:rh-sections-ex-eq-archkernel-sub-logderiv"]
theorem Ex_eq_archKernel_sub_logDeriv (x τ : ℝ) :
    Ex x τ = archKernel τ - 2 * (logDeriv (eulerDet (primesLe x)) ((1 / 2 : ℂ) + τ * Complex.I)).re := by p2m_exact_reverting @P2MW.S_RH_Sections_Ex_eq_archKernel_sub_logDeriv.solution

end

end RH.Sections
