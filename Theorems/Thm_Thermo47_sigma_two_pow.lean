-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.sigma_two_pow
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_sigma_two_pow
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace Thermo47

section
open Polynomial Matrix

/-- $\sigma_1(2^e)+1=2^{e+1}$. -/
@[blueprint "thm:thermo47-sigma-two-pow"]
theorem sigma_two_pow (e : ℕ) : ArithmeticFunction.sigma 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by p2m_exact_reverting @P2MW.S_Thermo47_sigma_two_pow.solution

end

end Thermo47
