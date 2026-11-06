-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.ESWeilDatum.hecke_eigenvalue_bound
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_ESWeilDatum_hecke_eigenvalue_bound
import Definitions.Def_RH_Tower_EsTower
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace RH.EsTower.ESWeilDatum

section
open scoped RealInnerProductSpace
variable {ℓ : ℕ} (D : ESWeilDatum ℓ)

/-- For an `ESWeilDatum ℓ` `D` with `0 < ℓ`, every complex eigenvalue `a` of `D.T` has `a.im = 0` and `|a.re| ≤ 2 * √ℓ`. Proof path: ramanujan chain (hypothesis of pencil_of_eichler) — Eichler-Shimura: Fr+Ver=T, |eig Fr|=sqrt l gives real eigenvalues |a|<=2 sqrt l -/
@[blueprint "thm:rh-estower-esweildatum-hecke-eigenvalue-bound"]
theorem hecke_eigenvalue_bound (hℓ : 0 < ℓ) (a : ℂ) (ha : Module.End.HasEigenvalue D.T a) :
    a.im = 0 ∧ abs a.re ≤ 2 * Real.sqrt ℓ := by p2m_exact_reverting @P2MW.S_RH_EsTower_ESWeilDatum_hecke_eigenvalue_bound.solution

end

end RH.EsTower.ESWeilDatum
