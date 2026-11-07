-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.ihara_root_on_circle
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_ihara_root_on_circle
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- For `0 < ℓ` and real `lam` satisfying the Ramanujan bound `lam^2 ≤ 4 * ℓ`, any complex root `u` of the Ihara factor `ℓ * u^2 - lam * u + 1` has `‖u‖^2 = 1 / ℓ`. -/
@[blueprint "thm:rh-estower-ihara-root-on-circle"]
theorem ihara_root_on_circle (ℓ : ℕ) (hℓ : 0 < ℓ) (lam : ℝ) (hlam : lam ^ 2 ≤ 4 * ℓ) (u : ℂ)
    (hu : (ℓ : ℂ) * u ^ 2 - lam * u + 1 = 0) : ‖u‖ ^ 2 = 1 / ℓ := by p2m_exact_reverting @P2MW.S_RH_EsTower_ihara_root_on_circle.solution

end

end RH.EsTower
