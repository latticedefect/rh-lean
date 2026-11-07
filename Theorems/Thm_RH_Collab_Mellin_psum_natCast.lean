-- GENERATED statement from intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean@30c89ebd (whole file; commit 30c89ebd, the twisted-bound door (Seth Schultz) and its no-go) :: RH.Collab.Mellin.psum_natCast
-- (intake copy intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean; laid out at the pin as module Plans.Nov01.OriginalMellinRH = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Collab_Mellin_psum_natCast
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Defs.Filter

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- For a natural number `n`, `psum g n = ∑_{k=1}^{n} g k`. Proof path: riemannHypothesis_of_twisted_bound (a twisted compensated prime-sum bound at one height implies RH) — the Mellin continuation of Dirichlet-series partial sums, the differential equation for (s−1)ζ(s), and the reflection of off-line zeros. -/
@[blueprint "thm:rh-collab-mellin-psum-natcast"]
lemma psum_natCast (g : ℕ → ℂ) (n : ℕ) : psum g n = ∑ k ∈ Finset.Icc 1 n, g k := by p2m_exact_reverting @P2MW.S_RH_Collab_Mellin_psum_natCast.solution

end

end RH.Collab.Mellin
