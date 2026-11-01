-- GENERATED statement from intake/raw/plans_2026-11-01/banach/BanachWiden.lean@161d30e (whole file; namespace RH.Thesis.BanachWiden; imports the vendored unit-22 module Vendor.Nov01.WidenCore) :: RH.Thesis.BanachWiden.contraction_of_ricciScaling
-- (intake copy intake/raw/plans_2026-11-01/banach/BanachWiden.lean; laid out at the pin as module Plans.Nov01.BanachWiden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_BanachWiden_contraction_of_ricciScaling
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Real.Basic

namespace RH.Thesis.BanachWiden

section

/-- Complex-time Ricci scaling `d_{k+1} = e^{-Δ_k} d_k` with `Δ_k ≥ δ` contracts by `e^{-δ}`. -/
@[blueprint "thm:thesis-banachwiden-contraction-of-ricciscaling"]
theorem contraction_of_ricciScaling (d : ℕ → ℝ) (Δ : ℕ → ℝ) {δ : ℝ}
    (hΔ : ∀ k, δ ≤ Δ k) (hscale : ∀ k, d (k + 1) = Real.exp (-Δ k) * d k) :
    ∀ k, |d (k + 1)| ≤ Real.exp (-δ) * |d k| := by p2m_exact_reverting @P2MW.S_RH_Thesis_BanachWiden_contraction_of_ricciScaling.solution

end

end RH.Thesis.BanachWiden
