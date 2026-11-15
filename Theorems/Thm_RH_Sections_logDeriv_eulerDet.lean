-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel) :: RH.Sections.logDeriv_eulerDet
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsLevel.lean; laid out at the pin as module Plans.Nov14.SectionsLevel = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_logDeriv_eulerDet
import Definitions.Def_U63_SectionsLevel
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace RH.Sections

noncomputable section

/-- The logarithmic derivative of the Grassmann determinant's multiplier: for a set `S` of primes and `Re s > 0`,
`(eulerDet S)'/(eulerDet S) (s) = Σ_{p ∈ S} log p · p^{−s}/(1 − p^{−s})`.
Proof path: the level's prime kernel is this logarithmic derivative on the critical line. -/
@[blueprint "thm:rh-sections-logderiv-eulerdet"]
theorem logDeriv_eulerDet (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (eulerDet S) s
      = ∑ p ∈ S, (Real.log p : ℂ) * (((p : ℕ) : ℂ) ^ (-s) / (1 - ((p : ℕ) : ℂ) ^ (-s))) := by p2m_exact_reverting @P2MW.S_RH_Sections_logDeriv_eulerDet.solution

end

end RH.Sections
