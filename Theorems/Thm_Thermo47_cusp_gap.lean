-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.cusp_gap
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_cusp_gap
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix

/-- Rayleigh gap: for w orthogonal to the photon, the form of T(ℓ) on w is at most $(\ell+1)-(\sqrt\ell-1)^2$ times the norm of w; this uses the Ramanujan bound packaged in `RH.BrandtTower`. -/
@[blueprint "thm:thermo47-cusp-gap"]
theorem cusp_gap {p : ℕ} (B : RH.BrandtTower p) {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : Nat.Coprime ℓ p)
    (w : Fin B.H → ℂ) (hw : RH.BrandtTower.eip B.weight (RH.BrandtTower.photon B.H) w = 0) :
    (RH.BrandtTower.eip B.weight w (B.T ℓ *ᵥ w)).re + (Real.sqrt ℓ - 1) ^ 2 * (RH.BrandtTower.eip B.weight w w).re
      ≤ ((ℓ : ℝ) + 1) * (RH.BrandtTower.eip B.weight w w).re := by p2m_exact_reverting @P2MW.S_Thermo47_cusp_gap.solution

end

end Thermo47
