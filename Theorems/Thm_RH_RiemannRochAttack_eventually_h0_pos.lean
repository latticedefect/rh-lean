-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.eventually_h0_pos
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_eventually_h0_pos
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.RiemannRochAttack

section
open MeasureTheory

/-- Integer sequences with `2(h0 n - h1 n + h2 n) = n(n-1)q + 2nl + 2c`, `q > 0`, `h1 n ≥ 0` and `h2 n ≤ B + C n` satisfy `h0 n > 0` for all large `n`. -/
@[blueprint "thm:rh-riemannrochattack-eventually-h0-pos"]
theorem eventually_h0_pos (h0 h1 h2 : ℕ → ℤ) (q l c : ℤ) (B C : ℕ) (hq : 0 < q)
    (hχ : ∀ n : ℕ, 2 * (h0 n - h1 n + h2 n) = (n : ℤ) * ((n : ℤ) - 1) * q + 2 * (n : ℤ) * l + 2 * c)
    (h1nn : ∀ n, 0 ≤ h1 n) (h2b : ∀ n : ℕ, h2 n ≤ B + C * (n : ℤ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < h0 n := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_eventually_h0_pos.solution

end

end RH.RiemannRochAttack
