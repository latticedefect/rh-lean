-- NEW statement (no source): written 2026-10-26 for Gate A from dag/plans/2026-10-26_lean_candidates.md item 3;
-- mathematics fixed by compute/receipts/2026-10-26_gross_waldspurger/RESULTS.md (I1) and
-- compute/receipts/2026-10-26_sector_split/RESULTS.md (D(1) = 0, masses 3 / 3); statement only, by sorry.
-- Not generated: there is no source declaration; a solution will need one.
import Architect
import P2M.Util
import Solutions.S_RH_CMPoints_fricke_pairing_eq_zero
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Support
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace RH.CMPoints

/-- **The Fricke pairing of the cubic character vanishes (`D(1) = 0`).** Label the three CM points by `ZMod 3` and let
`η k = ω ^ k.val` with `ω` a primitive cube root of unity (so `η` is either cubic character of `ZMod 3`). Let `σ` be a
transposition of `ZMod 3` (`σ.IsSwap`: it swaps two points and fixes the third), the action of the Fricke involution
`W` on the three points. Then `Σ_k conj(η k) · η(σ k) = 0`: this is `⟨P_η, W P_η⟩` for `P_η = Σ_k η(k) e_k` with the
three points weighted equally (a common positive weight multiplies the sum by a constant). The content is character
orthogonality, `1 + ω + ω² = 0`, not Gross's theorem. Stated on `ZMod 3` because no `Definitions/` bundle carries the
CM points or a Fricke operator on them. -/
@[blueprint "thm:cmpoints-fricke-pairing-eq-zero"]
theorem fricke_pairing_eq_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, (starRingEnd ℂ) (ω ^ k.val) * ω ^ (σ k).val = 0 := by p2m_exact_reverting @P2MW.S_RH_CMPoints_fricke_pairing_eq_zero.solution

end RH.CMPoints
