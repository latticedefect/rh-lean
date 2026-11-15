-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean@20af1c27 (whole file; commit 20af1c27, plans 2026-11-07/natural hodge: TowerLimit) :: RH.TowerLimit.pair_comb
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean; laid out at the pin as module Plans.Nov07.TowerLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimit_pair_comb
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.TowerLimit

section
open Matrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The linear functional `c ↦ Φ(Σ cₖ vₖ, P)` is additive and homogeneous in `c`. -/
@[blueprint "thm:rh-towerlimit-pair-comb"]
lemma pair_comb {m : ℕ} (Φ : LinearMap.BilinForm ℝ V) (v : Fin m → V) (P : V) (a b : ℝ) (x y : Fin m → ℝ) :
    Φ (∑ k, (a • x + b • y) k • v k) P = a * Φ (∑ k, x k • v k) P + b * Φ (∑ k, y k • v k) P := by p2m_exact_reverting @P2MW.S_RH_TowerLimit_pair_comb.solution

end

end RH.TowerLimit
