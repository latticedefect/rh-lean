-- GENERATED statement from intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/odd prime two: OddPrimeTwo) :: RH.OddPrimeTwo.oddFormM_ge_of_certificate
-- (intake copy intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean; laid out at the pin as module Plans.Nov12.OddPrimeTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OddPrimeTwo_oddFormM_ge_of_certificate
import Definitions.Def_U63_OddPrimeTwo
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.OddPrimeTwo

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {x : ℝ} {h : ℝ → ℝ}

/-- **The odd sector from a certificate.** If `τ² (k(τ) − √2 log 2 cos(τ log 2) − λ) + Σ_j (d_j + e_j τ²) cos(τ s_j) ≥ 0` for every `τ > 0`,
with every `s_j > log(11/5)`, then the Weil form without its pole term is at least `λ ‖g‖²` on every odd window at level `11/5`. Proof
path: the prime 2 cancels the archimedean negative direction of the odd sector. -/
@[blueprint "thm:rh-oddprimetwo-oddformm-ge-of-certificate"]
theorem oddFormM_ge_of_certificate {N : ℕ} (s d e : Fin N → ℝ) (lam : ℝ) (hs : ∀ j, Real.log (11 / 5) < s j)
    (hG : ∀ τ : ℝ, 0 < τ → 0 ≤ τ ^ 2 * (archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) - lam)
      + ∑ j, (d j + e j * τ ^ 2) * Real.cos (τ * s j))
    {g : ℝ → ℝ} (hg : IsOddWindow (11 / 5) g) : lam * ∫ w, g w ^ 2 ≤ oddFormM (11 / 5) g := by p2m_exact_reverting @P2MW.S_RH_OddPrimeTwo_oddFormM_ge_of_certificate.solution

end

end RH.OddPrimeTwo
