-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.T_photon_real
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_T_photon_real
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- At a prime `ℓ` different from the level, `T ℓ` multiplies the photon by `ℓ + 1`. Proof path: the natural Hodge route; the photon eigenvalue input of the natural Hodge level. -/
@[blueprint "thm:rh-naturalhodgewiring-t-photon-real"]
lemma T_photon_real {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ≠ p) :
    B.T ℓ *ᵥ photon B.H = (((ℓ : ℝ) + 1 : ℝ) : ℂ) • photon B.H := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_T_photon_real.solution

end

end RH.NaturalHodgeWiring
