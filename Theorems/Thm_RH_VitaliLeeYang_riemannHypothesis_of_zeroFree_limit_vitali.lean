-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.riemannHypothesis_of_zeroFree_limit_vitali
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_riemannHypothesis_of_zeroFree_limit_vitali
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.VitaliLeeYang

noncomputable section
open Complex Filter Topology Metric Set

/-- Zero-free holomorphic `F k` on `Re s > ½`, locally bounded at every point of it, converging on a real segment
`(u, v)`, `½ < u`, to an analytic `L` with `L 2 ≠ 0` vanishing at the zeros of `ζ` there, give RH.
Proof path: `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` with its convergence from Vitali. -/
@[blueprint "thm:rh-vitalileeyang-riemannhypothesis-of-zerofree-limit-vitali"]
theorem riemannHypothesis_of_zeroFree_limit_vitali (L : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (F : ℕ → ℂ → ℂ) (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hbd : ∀ x ∈ {s : ℂ | 1 / 2 < s.re}, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖F k z‖ ≤ C)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v, Tendsto (fun k => F k t) atTop (𝓝 (L t))) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_riemannHypothesis_of_zeroFree_limit_vitali.solution

end

end RH.VitaliLeeYang
