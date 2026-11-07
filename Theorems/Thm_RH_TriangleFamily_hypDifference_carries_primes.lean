-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean@5cdbf16b (whole file; commit 5cdbf16b, the non-hyperbolic kernel of every (p,q,r) triangle group: nh_geometric_limit, Bring/Klein/Bolza closed forms, Part 8 named structures (Parts 0 and S are verbatim copies that stay as unnoded helpers under RH.TriangleFamily)) :: RH.Plans.TriangleFamily.hypDifference_carries_primes
-- (intake copy intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean; laid out at the pin as module Plans.Nov03.TriangleFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleFamily_hypDifference_carries_primes
import Definitions.Def_RH_Triangle_TriangleFamily
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Notation
import Mathlib.Topology.Defs.Filter

namespace RH.TriangleFamily

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Under the trace-formula, compactness, scattering-term, ζ-density integrability, spectral-limit-locality (SpectralLimitIsLocal adm σ a b) and ζ-part-prime-sum hypotheses, the hyperbolic difference satisfies HypDifferenceCarriesPrimes adm Dn Dc (a + log(2π²)) b, i.e. converges to (a + log 2π²) g0 h + b h(0) + Dc.par h + 2 Σ Λ(m) m⁻¹ gFun h (2 log m). Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the hyperbolic, spectral and trace-formula data as named structures, with the conditional ladder identity and limit, stating what the hyperbolic difference must carry for ζ′/ζ(1+2ir). -/
@[blueprint "thm:rh-trianglefamily-hypdifference-carries-primes"]
theorem hypDifference_carries_primes {adm : (ℝ → ℝ) → Prop} (hadmI : AdmIntegrable adm)
    (Dn : ∀ n : ℕ, SpectralData ⟨2, 3, (n : ℕ∞)⟩) (Dc : SpectralData ⟨2, 3, ⊤⟩)
    (hc : ∀ n, IsCompactData (Dn n)) (htn : ∀ n, TraceFormula adm (Dn n)) (htc : TraceFormula adm Dc)
    (hCont : ContIsScattering adm Dc) (hZ : ZetaDensityIntegrable adm)
    (σ : (ℝ → ℝ) → ℝ) (hσ : SpectralDifferenceLimit adm Dn Dc σ) (a b : ℝ)
    (hloc : SpectralLimitIsLocal adm σ a b) (hprime : ZetaPartIsPrimeSum adm) :
    HypDifferenceCarriesPrimes adm Dn Dc (a + Real.log (2 * π ^ 2)) b := by p2m_exact_reverting @P2MW.S_RH_TriangleFamily_hypDifference_carries_primes.solution

end

end RH.TriangleFamily
