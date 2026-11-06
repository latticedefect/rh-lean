-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.Pop_photon
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_Pop_photon
import Definitions.Def_RH_Lattice_ThermoTower
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix
variable {p : ℕ} (B : RH.BrandtTower p)

/-- The all-ones-type photon vector is an eigenvector of every power-sum operator with eigenvalue $\ell^e+1$. -/
@[blueprint "thm:thermo47-pop-photon"]
theorem Pop_photon {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : Nat.Coprime ℓ p) (e : ℕ) :
    (Pop B ℓ e).mulVec (RH.BrandtTower.photon B.H) = ((ℓ : ℂ) ^ e + 1) • RH.BrandtTower.photon B.H := by p2m_exact_reverting @P2MW.S_Thermo47_Pop_photon.solution

end

end Thermo47
