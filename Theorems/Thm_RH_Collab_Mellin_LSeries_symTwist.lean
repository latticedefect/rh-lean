-- GENERATED statement from intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean@30c89ebd (whole file; commit 30c89ebd, the twisted-bound door (Seth Schultz) and its no-go) :: RH.Collab.Mellin.LSeries_symTwist
-- (intake copy intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean; laid out at the pin as module Plans.Nov01.OriginalMellinRH = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Collab_Mellin_LSeries_symTwist
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- If `a` is L-summable at `1/2 + t I + w` and at `1/2 - t I + w`, then `LSeries (symTwist a t) w` is the sum of `LSeries a` at those two points. Proof path: riemannHypothesis_of_twisted_bound (a twisted compensated prime-sum bound at one height implies RH) — the Mellin continuation of Dirichlet-series partial sums, the differential equation for (s−1)ζ(s), and the reflection of off-line zeros. -/
@[blueprint "thm:rh-collab-mellin-lseries-symtwist"]
lemma LSeries_symTwist {a : ℕ → ℂ} {t : ℝ} {w : ℂ}
    (h1 : LSeriesSummable a (1 / 2 + t * I + w)) (h2 : LSeriesSummable a (1 / 2 - t * I + w)) :
    LSeries (symTwist a t) w = LSeries a (1 / 2 + t * I + w) + LSeries a (1 / 2 - t * I + w) := by p2m_exact_reverting @P2MW.S_RH_Collab_Mellin_LSeries_symTwist.solution

end

end RH.Collab.Mellin
