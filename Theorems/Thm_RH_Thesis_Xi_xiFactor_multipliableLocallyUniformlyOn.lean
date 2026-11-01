-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Hadamard.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xiFactor_multipliableLocallyUniformlyOn
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean; laid out at the pin as module Plans.Nov01.Hadamard = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xiFactor_multipliableLocallyUniformlyOn
import Definitions.Def_RH_Thesis_Hadamard
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Xi

section
open Complex

/-- **Step 3b — the product over ξ's zeros converges locally uniformly on
ℂ.** Fill route: `‖E₁(z) − 1‖ ≤ C‖z‖²` on compacts + S3a via the M-test;
the worked patterns are the keystone's `multipliable_weierstrass` and the
corpus's `multipliableLocallyUniformlyOn_eta`. -/
@[blueprint "thm:thesis-xi-xifactor-multipliablelocallyuniformlyon"]
theorem xiFactor_multipliableLocallyUniformlyOn :
    MultipliableLocallyUniformlyOn (fun u : XiZeros => xiFactor u) Set.univ := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xiFactor_multipliableLocallyUniformlyOn.solution

end

end RH.Thesis.Xi
