-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.e8_twisted_trace
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_e8_twisted_trace
import Definitions.Def_RH_Lattice_IcosianGroup
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace GoldenIcosian

section

open Real in
/-- For `p : Q8`, `(e8norm p : ℝ) / 2 = 2 * (normSq (R goldenRatio p) / ((5 + √5)/2) + normSq (R goldenConj p) / ((5 - √5)/2))`. -/
@[blueprint "thm:goldenicosian-e8-twisted-trace"]
theorem e8_twisted_trace (p : Q8) :
    (e8norm p : ℝ) / 2 =
      2 * (Quaternion.normSq (R goldenRatio p) / ((5 + √5) / 2) +
           Quaternion.normSq (R goldenConj p) / ((5 - √5) / 2)) := by p2m_exact_reverting @P2MW.S_GoldenIcosian_e8_twisted_trace.solution

end

end GoldenIcosian
