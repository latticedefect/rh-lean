-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean@f555487d8 (whole file; commit f555487d8, plans 2026-11-22/hecke touch: ErgoBand) :: RH.ErgoBand.eigen_mass_identity
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/ErgoBand.lean; laid out at the pin as module Plans.Nov22.ErgoBand = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ErgoBand_eigen_mass_identity
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.ErgoBand

section
open YangMills RH.TouchStep
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The Hecke operator is symmetric for the masses**: for every eigenvector, `(λ − (q + 1)) Σ m v = 0`. -/
@[blueprint "thm:rh-ergoband-eigen-mass-identity"]
theorem eigen_mass_identity (v : ι → ℝ) (lam : ℝ) (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) :
    (lam - ((F.q : ℝ) + 1)) * ∑ i, F.mass i * v i = 0 := by p2m_exact_reverting @P2MW.S_RH_ErgoBand_eigen_mass_identity.solution

end

end RH.ErgoBand
