-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.map_derivative_one_sub
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_map_derivative_one_sub
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The entrywise derivative of `1 − X W` is `−W`. -/
@[blueprint "thm:rh-iharakm-map-derivative-one-sub"]
theorem map_derivative_one_sub (W : Matrix ι ι R) :
    (1 - (X : R[X]) • W.map C).map (derivative : R[X] → R[X]) = -(W.map C) := by p2m_exact_reverting @P2MW.S_RH_IharaKM_map_derivative_one_sub.solution

end

end RH.IharaKM
