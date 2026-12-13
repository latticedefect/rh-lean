-- VENDORED from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Defs.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Defs): the module laid out at Gate A as Plans.Dec13.Rank16Defs, minus the
-- declarations frozen in ['Def_U64_Rank16Defs'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec12.GluedGenus
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Rank16Defs

/-!
# Rank-16 global holonomy: the target traces and the two nodes

The record's rank-16 genus (`RH.GluedGenus.rank16`: `E8 ⊕ E8` and `D16⁺`) has two Hecke eigen-systems: the constants and
`(405, −286)`. In Chenevier–Lannes' parameters, with `ε` the cyclotomic character, their Galois representations are
* constants: `⊕_{j=0}^{14} εʲ ⊕ ε⁷`, trace `N16 p = 1 + p + ⋯ + p¹⁴ + p⁷`;
* `(405, −286)`: `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³) ⊕ ⊕_{j=4}^{10} εʲ ⊕ ε⁷`, trace `mu16 p = τ(p)(1+p+p²+p³) + p⁴ + ⋯ + p¹⁰ + p⁷`.
At `p = 2` these are the record's measured `32895` and `1800` (`N16_two`, `mu16_two`). The two nodes:
* `CLSpectrum nbrOdd`: at odd `p` the gluing operator acts by `N16 p` and `mu16 p` on the two eigenvectors (Chenevier–Lannes,
  for the true Kneser neighbour counts; the structure takes them as the input `nbrOdd`);
* `DeligneDelta ℓ`: Deligne's `ℓ`-adic representation of `Δ`, continuous, with Frobenius traces `τ(p)`.
`CyclotomicAt ℓ` (the cyclotomic character, continuous, `p` at Frobenius) is proved separately (`Cyclotomic16`).
-/

set_option autoImplicit false

namespace RH.Rank16Holonomy

open RH.GluedGenus













theorem tau_one_vendored : tau 1 = 1 := by decide +kernel
theorem tau_two_vendored : tau 2 = -24 := by decide +kernel
theorem tau_three_vendored : tau 3 = 252 := by decide +kernel







theorem N16_two_vendored : N16 2 = 32895 := by norm_num [N16, Finset.sum_range_succ]

theorem mu16_two_vendored : mu16 2 = 1800 := by norm_num [mu16, tau_two_vendored, Finset.sum_range_succ]

/-- The two traces differ by `(1 + p + p² + p³)(1 + p¹¹ − τ(p))`, Chenevier–Lannes' difference (Ramanujan's `691`). -/
theorem N16_sub_mu16_vendored (p : ℕ) :
    N16 p - mu16 p = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p) := by
  simp only [N16, mu16, Finset.sum_range_succ, Finset.sum_range_zero]
  ring










end RH.Rank16Holonomy
