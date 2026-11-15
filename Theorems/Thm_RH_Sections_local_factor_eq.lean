-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel) :: RH.Sections.local_factor_eq
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsLevel.lean; laid out at the pin as module Plans.Nov14.SectionsLevel = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_local_factor_eq
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic

namespace RH.Sections

noncomputable section
open RH.Hammer.WeilCohnElkies

/-- One prime's local factor of the kernel is minus twice the real part of its term of the logarithmic
derivative: `log p · (1 − P_{p^{−1/2}}(τ log p)) = −2 Re( log p · p^{−s}/(1 − p^{−s}) )` at `s = 1/2 + iτ`. -/
@[blueprint "thm:rh-sections-local-factor-eq"]
lemma local_factor_eq {p : ℕ} (hp : p.Prime) (τ : ℝ) :
    Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p))
      = -2 * ((Real.log p : ℂ) * (((p : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + τ * Complex.I))
          / (1 - ((p : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + τ * Complex.I))))).re := by p2m_exact_reverting @P2MW.S_RH_Sections_local_factor_eq.solution

end

end RH.Sections
