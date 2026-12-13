-- VENDORED from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Holonomy.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Holonomy): the module laid out at Gate A as Plans.Dec13.Rank16Holonomy, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec13.Cyclotomic16
import Vendor.Dec13.Rank16Reduction
import Definitions.Def_U64_Cyclotomic16
import Definitions.Def_U64_Rank16Reduction

/-!
# The rank-16 global holonomy, reduced to Deligne's `ρ_Δ` and the Chenevier–Lannes spectrum

`globalHolonomy_rank16_of_nodes`: for the rank-16 genus with odd-prime gluing `nbrOdd`, if `nbrOdd` has the
Chenevier–Lannes spectrum (`CLSpectrum`) and Deligne's representation of `Δ` exists at one prime `ℓ` (`DeligneDelta ℓ`),
then `GlobalHolonomy (rank16 nbrOdd)`: every Hecke eigen-system is the Frobenius-trace system of a continuous
16-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`. The cyclotomic character is proved (`cyclotomicAt`), and the two
representations are built (`globalHolonomy_rank16`). What remains open is exactly the two nodes.
-/

set_option autoImplicit false

namespace RH.Rank16Holonomy

open RH.GluedGenus

/-- **The rank-16 global holonomy from the two nodes.** -/
theorem globalHolonomy_rank16_of_nodes_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) : GlobalHolonomy (rank16 nbrOdd) :=
  globalHolonomy_rank16_vendored nbrOdd hCL ℓ (cyclotomicAt_vendored ℓ) hD

end RH.Rank16Holonomy
