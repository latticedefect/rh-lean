-- GENERATED statement from intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean@30c89ebd (whole file; commit 30c89ebd, the twisted-bound door (Seth Schultz) and its no-go) :: RH.Collab.Mellin.eventually_eq_zero_of_deriv_eq_mul
-- (intake copy intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean; laid out at the pin as module Plans.Nov01.OriginalMellinRH = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Collab_Mellin_eventually_eq_zero_of_deriv_eq_mul
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- If f is analytic at z₀, f' = q f near z₀ with q continuous at z₀, and f z₀ = 0, then f vanishes in a neighbourhood of z₀. Proof path: riemannHypothesis_of_twisted_bound (a twisted compensated prime-sum bound at one height implies RH) — the Mellin continuation of Dirichlet-series partial sums, the differential equation for (s−1)ζ(s), and the reflection of off-line zeros. -/
@[blueprint "thm:rh-collab-mellin-eventually-eq-zero-of-deriv-eq-mul"]
theorem eventually_eq_zero_of_deriv_eq_mul {f q : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hq : ContinuousAt q z₀) (hode : ∀ᶠ z in 𝓝 z₀, deriv f z = q z * f z) (h0 : f z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, f z = 0 := by p2m_exact_reverting @P2MW.S_RH_Collab_Mellin_eventually_eq_zero_of_deriv_eq_mul.solution

end

end RH.Collab.Mellin
