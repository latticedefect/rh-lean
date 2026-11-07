-- GENERATED statement from intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean@30c89ebd (whole file; commit 30c89ebd, the twisted-bound door (Seth Schultz) and its no-go) :: RH.Collab.Mellin.LSeries_eq_mellinCont
-- (intake copy intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean; laid out at the pin as module Plans.Nov01.OriginalMellinRH = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Collab_Mellin_LSeries_eq_mellinCont
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- If ε ≥ 0, the partial sums of g are O(x^ε), Re w > ε and the L-series of g converges at w, then the L-series equals the Mellin continuation at w. Proof path: riemannHypothesis_of_twisted_bound (a twisted compensated prime-sum bound at one height implies RH) — the Mellin continuation of Dirichlet-series partial sums, the differential equation for (s−1)ζ(s), and the reflection of off-line zeros. -/
@[blueprint "thm:rh-collab-mellin-lseries-eq-mellincont"]
theorem LSeries_eq_mellinCont (g : ℕ → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hO : psum g =O[atTop] fun x => x ^ ε) {w : ℂ} (hw : ε < w.re) (hS : LSeriesSummable g w) :
    LSeries g w = mellinCont g w := by p2m_exact_reverting @P2MW.S_RH_Collab_Mellin_LSeries_eq_mellinCont.solution

end

end RH.Collab.Mellin
