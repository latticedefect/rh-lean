-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: WalkEntropy) :: YangMills.Walk.hasDerivAt_R
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean; laid out at the pin as module Plans.Nov17.WalkEntropy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_hasDerivAt_R
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The second law in continuous time, as an identity.** Along `df/dt = (P − 1)f`, at a time where `f` is
positive, `dR/dt = −½ Σ c_ij (f_i − f_j)²/(f_i f_j)`. -/
@[blueprint "thm:yangmills-walk-hasderivat-r"]
theorem hasDerivAt_R {f : ℝ → ι → ℝ} {t : ℝ} (hpos : ∀ i, 0 < f t i)
    (hd : ∀ i, HasDerivAt (fun s => f s i) (w.step (f t) i - f t i) t) :
    HasDerivAt (fun s => w.R (f s)) (-(w.dissipation (f t))) t := by p2m_exact_reverting @P2MW.S_YangMills_Walk_hasDerivAt_R.solution

end

end YangMills.Walk
