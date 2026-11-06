-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.aeval_mulVec_eigen
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_aeval_mulVec_eigen
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix
variable {p : ℕ} (B : RH.BrandtTower p)

/-- If `M.mulVec v = c • v`, then `(aeval M f).mulVec v = (f.eval c) • v` for every polynomial `f`. -/
@[blueprint "thm:thermo47-aeval-mulvec-eigen"]
theorem aeval_mulVec_eigen {M : Matrix (Fin B.H) (Fin B.H) ℂ} {v : Fin B.H → ℂ} {c : ℂ}
    (h : M.mulVec v = c • v) (f : ℂ[X]) : (aeval M f).mulVec v = (f.eval c) • v := by p2m_exact_reverting @P2MW.S_Thermo47_aeval_mulVec_eigen.solution

end

end Thermo47
