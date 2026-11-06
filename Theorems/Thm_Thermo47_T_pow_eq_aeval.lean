-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.T_pow_eq_aeval
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_T_pow_eq_aeval
import Definitions.Def_RH_Lattice_ThermoTower
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix
variable {p : ℕ} (B : RH.BrandtTower p)

/-- The Hecke operator T(ℓ^k) is the chain Uc evaluated at the matrix T(ℓ). -/
@[blueprint "thm:thermo47-t-pow-eq-aeval"]
theorem T_pow_eq_aeval {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : Nat.Coprime ℓ p) (k : ℕ) :
    B.T (ℓ ^ k) = aeval (B.T ℓ) (Uc (X : ℂ[X]) (C (ℓ : ℂ)) k) := by p2m_exact_reverting @P2MW.S_Thermo47_T_pow_eq_aeval.solution

end

end Thermo47
