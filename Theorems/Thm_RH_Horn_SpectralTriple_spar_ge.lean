-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.SpectralTriple.spar_ge
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_SpectralTriple_spar_ge
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Horn.SpectralTriple

section
open Filter Topology MeasureTheory Set
open scoped Real
variable (T : SpectralTriple)

/-- spar j ≥ -1/4. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the spectral triple of a compact orbifold, with trace of H as the sum of H(r_j²) over the eigenvalues and positivity of the triple. -/
@[blueprint "thm:rh-horn-spectraltriple-spar-ge"]
lemma spar_ge (j : ℕ) : -(1 / 4 : ℝ) ≤ T.spar j := by p2m_exact_reverting @P2MW.S_RH_Horn_SpectralTriple_spar_ge.solution

end

end RH.Horn.SpectralTriple
