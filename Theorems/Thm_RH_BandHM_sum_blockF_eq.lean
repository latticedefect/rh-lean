-- GENERATED statement from intake/raw/plans_2026-11-02/band_hM/BandHM.lean@7231fb1f (whole file; commit 7231fb1f, the band base hM reduction) :: RH.BandHM.sum_blockF_eq
-- (intake copy intake/raw/plans_2026-11-02/band_hM/BandHM.lean; laid out at the pin as module Plans.Nov02.BandHM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BandHM_sum_blockF_eq
import Definitions.Def_RH_BandHM
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis
variable {n : ℕ}

/-- **The pencil is the quadratic form `Q` on even polynomials.** For every `c`,
`∑ⱼ∑ₖ cⱼcₖ blockF μ f T a j k = 2 (∫ p cosh(·/2))² + μ ∫ p² + (1/π) ∫_{(0,T]} p̂(τ)² f(τ) dτ`,
`p = ∑ cⱼ w^{2j}`, `p̂(τ) = ∫ p cos(τ·)`, given `f` continuous on `[0,T]`. -/
@[blueprint "thm:rh-bandhm-sum-blockf-eq"]
theorem sum_blockF_eq (μ : ℝ) {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) (a : ℝ)
    (c : Fin n → ℝ) :
    ∑ j : Fin n, ∑ k : Fin n, c j * c k * blockF μ f T a j k
      = 2 * (∫ w in Set.Icc (-a) a, pol c w * Real.cosh (w / 2)) ^ 2
        + μ * (∫ w in Set.Icc (-a) a, pol c w ^ 2)
        + (1 / Real.pi) * (∫ τ in Set.Ioc (0 : ℝ) T,
            (∫ w in Set.Icc (-a) a, pol c w * Real.cos (τ * w)) ^ 2 * f τ) := by p2m_exact_reverting @P2MW.S_RH_BandHM_sum_blockF_eq.solution

end

end RH.BandHM
