-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.eulerDet_eq_eval
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_eulerDet_eq_eval
import Definitions.Def_U63_GrassmannLoops
import Definitions.Def_U63_SectionsLevel
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial

/-- The same through the polynomial `det(1 − X W)`: its value at `1`. -/
@[blueprint "thm:rh-sections-eulerdet-eq-eval"]
theorem eulerDet_eq_eval (S : Finset ℕ) (s : ℂ) : eulerDet S s = (primeDiag S s).charpolyRev.eval 1 := by p2m_exact_reverting @P2MW.S_RH_Sections_eulerDet_eq_eval.solution

end

end RH.Sections
