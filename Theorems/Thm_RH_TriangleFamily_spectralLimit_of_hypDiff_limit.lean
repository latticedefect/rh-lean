-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.spectralLimit_of_hypDiff_limit
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_spectralLimit_of_hypDiff_limit
import Definitions.Def_RH_Triangle_TriangleFamily
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Notation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- If the hyperbolic difference (Dn n).hyp.term h − Dc.hyp.term h tends to V h, then ((Dn n).disc h − Dc.disc h) − log n · g0 h tends to V h + (ladderLimit h + Dc.cont h − Dc.par h), under the same trace-formula hypotheses. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the hyperbolic, spectral and trace-formula data as named structures, with the conditional ladder identity and limit, stating what the hyperbolic difference must carry for ζ′/ζ(1+2ir). -/
@[blueprint "thm:rh-trianglefamily-spectrallimit-of-hypdiff-limit"]
theorem spectralLimit_of_hypDiff_limit {adm : (ℝ → ℝ) → Prop} {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩)
    (hc : ∀ n, IsCompactData (Dn n)) (htn : ∀ n, TraceFormula adm (Dn n)) (htc : TraceFormula adm Dc)
    (V : (ℝ → ℝ) → ℝ) {h : ℝ → ℝ} (hadm : adm h) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r))
    (hV : Tendsto (fun n : ℕ => (Dn n).hyp.term h - Dc.hyp.term h) atTop (𝓝 (V h))) :
    Tendsto (fun n : ℕ => ((Dn n).disc h - Dc.disc h) - Real.log n * g0 h) atTop
      (𝓝 (V h + (ladderLimit h + Dc.cont h - Dc.par h))) := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_spectralLimit_of_hypDiff_limit.solution

end

end RH.TriangleFamily
