-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/BrandtFixedOdd.lean@3fae58e (namespace RH.BrandtTower) :: RH.BrandtTower.ip_odd_fixed
-- (intake copy intake/raw/plans_2026-10-31/ricci/BrandtFixedOdd.lean; laid out at the pin as module Plans.Oct31.BrandtFixedOdd = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_ip_odd_fixed
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.BrandtTower

section
open Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- Odd ⟂ fixed, the other order. -/
@[blueprint "thm:rh-brandttower-ip-odd-fixed"]
theorem ip_odd_fixed {x u : Fin B.H → ℂ} (hx : B.T p *ᵥ x = -x) (hu : B.T p *ᵥ u = u) : B.ip x u = 0 := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_ip_odd_fixed.solution

end

end RH.BrandtTower
