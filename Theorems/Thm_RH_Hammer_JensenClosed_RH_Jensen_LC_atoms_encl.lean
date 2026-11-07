-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.atoms_encl
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_atoms_encl
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- Enclosures of $e^{2a}$, $e^{y/8}$, $e^{5a/2}$ give enclosures of $y=\pi e^{2a}$, $X=e^{-y}$ and $K=\pi e^{5a/2}X$. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — interval enclosures of Φ^(k) at grid points by exact arithmetic, in the degree-2 log-concavity argument. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-atoms-encl"]
theorem atoms_encl {a Elo Ehi ylo yhi Ulo Uhi Flo Fhi : ℝ} (hE1 : Elo ≤ Real.exp (2 * a))
    (hE2 : Real.exp (2 * a) ≤ Ehi) (hElo : 0 ≤ Elo) (hylo : ylo ≤ 3.141592 * Elo) (hyhi : 3.141593 * Ehi ≤ yhi)
    (hU1 : Ulo ≤ Real.exp (ylo / 8)) (hU2 : Real.exp (yhi / 8) ≤ Uhi) (hUlo : 0 < Ulo)
    (hF1 : Flo ≤ Real.exp (5 * a / 2)) (hF2 : Real.exp (5 * a / 2) ≤ Fhi) (hFlo : 0 ≤ Flo) :
    ylo ≤ Yv a ∧ Yv a ≤ yhi ∧ 1 / Uhi ^ 8 ≤ Real.exp (-Yv a) ∧ Real.exp (-Yv a) ≤ 1 / Ulo ^ 8 ∧
      3.141592 * Flo * (1 / Uhi ^ 8) ≤ Kf a ∧ Kf a ≤ 3.141593 * Fhi * (1 / Ulo ^ 8) := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_atoms_encl.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
