-- GENERATED statement from intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean@30c89ebd (whole file; commit 30c89ebd, the twisted-bound door (Seth Schultz) and its no-go) :: RH.Collab.Mellin.mellinCont_eq
-- (intake copy intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean; laid out at the pin as module Plans.Nov01.OriginalMellinRH = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Collab_Mellin_mellinCont_eq
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- `mellinCont g w = w * mellin ((Ioi 1).indicator (psum g)) (-w)`. Proof path: riemannHypothesis_of_twisted_bound (a twisted compensated prime-sum bound at one height implies RH) — the Mellin continuation of Dirichlet-series partial sums, the differential equation for (s−1)ζ(s), and the reflection of off-line zeros. -/
@[blueprint "thm:rh-collab-mellin-mellincont-eq"]
lemma mellinCont_eq (g : ℕ → ℂ) (w : ℂ) :
    mellinCont g w = w * mellin ((Ioi (1 : ℝ)).indicator (psum g)) (-w) := by p2m_exact_reverting @P2MW.S_RH_Collab_Mellin_mellinCont_eq.solution

end

end RH.Collab.Mellin
