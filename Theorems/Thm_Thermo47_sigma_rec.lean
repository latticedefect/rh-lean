-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.sigma_rec
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_sigma_rec
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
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

/-- For prime ℓ, $\sigma_1(\ell^{k+2})+\ell\sigma_1(\ell^k)=(\ell+1)\sigma_1(\ell^{k+1})$. -/
@[blueprint "thm:thermo47-sigma-rec"]
theorem sigma_rec (ℓ k : ℕ) (hℓ : ℓ.Prime) :
    ArithmeticFunction.sigma 1 (ℓ ^ (k + 2)) + ℓ * ArithmeticFunction.sigma 1 (ℓ ^ k)
      = (ℓ + 1) * ArithmeticFunction.sigma 1 (ℓ ^ (k + 1)) := by p2m_exact_reverting @P2MW.S_Thermo47_sigma_rec.solution

end

end Thermo47
