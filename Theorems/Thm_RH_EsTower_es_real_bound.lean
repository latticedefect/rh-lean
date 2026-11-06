-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.es_real_bound
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_es_real_bound
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.EsTower

section
open scoped RealInnerProductSpace

/-- If `0 < ℓ`, `‖α‖ = √ℓ` and `α^2 - a*α + ℓ = 0` in `ℂ`, then `a.im = 0` and `|a.re| ≤ 2 * √ℓ` (indeed `a = α + conj α`). Proof path: ramanujan chain (hypothesis of pencil_of_eichler) — Eichler-Shimura: Fr+Ver=T, |eig Fr|=sqrt l gives real eigenvalues |a|<=2 sqrt l -/
@[blueprint "thm:rh-estower-es-real-bound"]
theorem es_real_bound (ℓ : ℕ) (hℓ : 0 < ℓ) (α a : ℂ) (hα : ‖α‖ = Real.sqrt ℓ)
    (hes : α ^ 2 - a * α + (ℓ : ℂ) = 0) : a.im = 0 ∧ abs a.re ≤ 2 * Real.sqrt ℓ := by p2m_exact_reverting @P2MW.S_RH_EsTower_es_real_bound.solution

end

end RH.EsTower
