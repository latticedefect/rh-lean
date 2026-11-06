-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.sigma_prime
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_sigma_prime
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace Thermo47

section
open Polynomial Matrix
variable {p : ℕ} (B : RH.BrandtTower p)

/-- For a prime `ℓ`, `ArithmeticFunction.sigma 1 ℓ = ℓ + 1`. -/
@[blueprint "thm:thermo47-sigma-prime"]
theorem sigma_prime (ℓ : ℕ) (hℓ : ℓ.Prime) : ArithmeticFunction.sigma 1 ℓ = ℓ + 1 := by p2m_exact_reverting @P2MW.S_Thermo47_sigma_prime.solution

end

end Thermo47
