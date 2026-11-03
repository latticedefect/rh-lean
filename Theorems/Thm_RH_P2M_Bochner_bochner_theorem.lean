-- GENERATED statement from Prove2me 3e8cf854-ea51-4337-b240-86b51152b602 (accepted submission 5b6eba3f-ea5e-4881-97ab-b5af04c35958, carlok; statement by Elsie66) :: Bochner.bochner_theorem
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/Bochner/Theorems/Thm_Bochner_bochner_theorem.lean; its proof is the vendored theorem Bochner.bochner_theorem of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.Bochner.bochner_theorem.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_Bochner_bochner_theorem
import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite

open MeasureTheory

open Bochner

namespace RH.P2M

/-- **Bochner's theorem** (Bochner–Herglotz representation theorem). If `f : ℝ → ℂ` is
continuous, positive-definite, and normalized (`f 0 = 1`), then `f` is the Fourier–Stieltjes
transform of a probability measure `ν` on `ℝ`: there exists a probability measure `ν` such that
`f x = ∫ e^{i2πξx} dν(ξ)` for every `x`. No integrability hypothesis on `f` itself is needed
here — this is the general representation theorem, of which the `L¹` case (where `f` is
additionally Lebesgue-integrable, so that `ν` has a continuous density given directly by the
Fourier transform of `f`) is a corollary. -/
@[blueprint "thm:rh-p2m-bochner-bochner-theorem"]
theorem Bochner.bochner_theorem
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_pd : IsPositiveDefinite f) (hf0 : f 0 = 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ x : ℝ, f x = ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) ∂ν := by
  p2m_exact_reverting @P2MW.S_RH_P2M_Bochner_bochner_theorem.solution

end RH.P2M
