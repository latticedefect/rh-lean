import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import Vendor.Whole.Nov08.GoldenResidue

/-!
# Door (c): OpenAI's Dedekind statement to Masullo's target at the golden field

`RH.MasulloGolden.golden_dedekindZeta_zeros_re` proves Masullo's `DedekindZetaZerosOnLine` at `K = ℚ(√5)`
(`RH.GoldenResidue.K`) from `RH.AlpoClose.EveryCharacter`. Here the same conclusion, binder for binder, comes from
their `CriticalLine` instead, with no use of `ζ_{ℚ(√5)} = ζ · L(χ₅)`.
-/

set_option autoImplicit false

namespace RH.OpenAIERH

open NumberField RH.GoldenResidue

/-- **Door (c).** `CriticalLine` gives Masullo's Dedekind target at `K = ℚ(√5)`: for every meromorphic `f` on `ℂ`
with `f = ζ_{ℚ(√5)}` on `Re s > 1`, every `s` with `0 < Re s < 1` at which `f` has positive order has `Re s = 1/2`. On the
proof path: the conclusion of `RH.MasulloGolden.golden_dedekindZeta_zeros_re` with its GRH hypothesis replaced by the
Dedekind node. -/
theorem golden_dedekindZeta_zeros_re_of_criticalLine (h : CriticalLine) (f : ℂ → ℂ)
    (hf : MeromorphicOn f Set.univ) (hfK : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hord : 0 < meromorphicOrderAt f s) : s.re = 1 / 2 :=
  dedekindZeta_zeros_re_of_criticalLine h K f hf hfK s h0 h1 hord

/-- Masullo's Dedekind target at `K = ℚ(√5)` from `dedekindZeta_criticalLine` (OpenAI's Main theorem, from the port) through door (c). -/
theorem golden_dedekindZeta_zeros_re_of_node (f : ℂ → ℂ)
    (hf : MeromorphicOn f Set.univ) (hfK : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hord : 0 < meromorphicOrderAt f s) : s.re = 1 / 2 :=
  golden_dedekindZeta_zeros_re_of_criticalLine dedekindZeta_criticalLine f hf hfK s h0 h1 hord

end RH.OpenAIERH
