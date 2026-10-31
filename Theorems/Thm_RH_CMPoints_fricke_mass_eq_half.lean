-- NEW statement (no source): written 2026-10-26 for Gate A from dag/plans/2026-10-26_lean_candidates.md item 3;
-- mathematics fixed by compute/receipts/2026-10-26_gross_waldspurger/RESULTS.md (I1) and
-- compute/receipts/2026-10-26_sector_split/RESULTS.md (D(1) = 0, masses 3 / 3); statement only, by sorry.
-- Not generated: there is no source declaration; a solution will need one.
import Architect
import P2M.Util
import Solutions.S_RH_CMPoints_fricke_mass_eq_half
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Support
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace RH.CMPoints

/-- **The `W = +1` and `W = −1` masses of the cubic character are equal (the 3 / 3 split).** With `η k = ω ^ k.val`,
`ω` a primitive cube root of unity, and `σ` a transposition of `ZMod 3` (the Fricke involution `W` on the three CM
points), split `P_η = e₊ + e₋` with `e± = (P_η ± W P_η)/2`, `(W P)(k) = P(σ k)`. Then each part carries half the mass
`Σ_k |η k|² = 3`: `Σ_k |(η k + η(σ k))/2|² = 3/2` and `Σ_k |(η k − η(σ k))/2|² = 3/2`, the three points weighted
equally: the Lean's total is `3`, split `3/2 + 3/2` (the receipts' `3 / 3` with `‖P_η‖² = 6` is this split with weight
`2` per point, a common factor not in the statement). Equivalent
to `fricke_pairing_eq_zero` given `|η k| = 1`: the masses are `(‖P_η‖² ± Re ⟨P_η, W P_η⟩)/2` and the pairing is `0`. -/
@[blueprint "thm:cmpoints-fricke-mass-eq-half"]
theorem fricke_mass_eq_half {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, ‖(ω ^ k.val + ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2 ∧
      ∑ k : ZMod 3, ‖(ω ^ k.val - ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2 := by p2m_exact_reverting @P2MW.S_RH_CMPoints_fricke_mass_eq_half.solution

end RH.CMPoints
