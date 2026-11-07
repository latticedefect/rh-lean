-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.ladder_identity
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_ladder_identity
import Definitions.Def_RH_Triangle_TriangleFamily
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Notation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Given spectral data Dn n for each (p,q,n) with Dn n compact and satisfying the trace formula for adm, and Dc for (p,q,∞) satisfying it, and admissible h with h and r·h(r) integrable, ((Dn n).disc h − Dc.disc h) − ((Dn n).hyp.term h − Dc.hyp.term h) = ∫ h(nhKernel p q n − nhKernel p q ⊤) + Dc.cont h − Dc.par h. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the hyperbolic, spectral and trace-formula data as named structures, with the conditional ladder identity and limit, stating what the hyperbolic difference must carry for ζ′/ζ(1+2ir). -/
@[blueprint "thm:rh-trianglefamily-ladder-identity"]
theorem ladder_identity {adm : (ℝ → ℝ) → Prop} {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩)
    (hc : ∀ n, IsCompactData (Dn n)) (htn : ∀ n, TraceFormula adm (Dn n)) (htc : TraceFormula adm Dc)
    {h : ℝ → ℝ} (hadm : adm h) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) (n : ℕ) :
    (((Dn n).disc h - Dc.disc h) - ((Dn n).hyp.term h - Dc.hyp.term h))
      = (∫ r, h r * (nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r)) + Dc.cont h - Dc.par h := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_ladder_identity.solution

end

end RH.TriangleFamily
