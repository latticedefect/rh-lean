-- MOVED from intake/raw/plans_2026-11-12/odd_prime_two/check/OddCertDefs.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. The odd-sector certificate at level 11/5: its rational data (from
-- `compute/receipts/2026-11-12_odd_prime_two_cert/data/certificate.json`, every number rounded to 6 decimals) and the
-- certificate function `oddCertG` whose positivity on `τ > 0` the checker proves.
import Definitions.Def_RH_Thesis_WeilForm

set_option autoImplicit false

namespace RH.OddPrimeTwo.Check

/-- The 29 frequencies `s_j = log(11/5) + 0.1 j` (`j ∈ {1, …, 9, 11, …, 16, 20, …, 32}`), rounded to 6 decimals. They lie
beyond `log(11/5)`, so their cosines are invisible to the odd form at level `11/5`. -/
def certS : Fin 29 → ℚ := ![888457 / 1000000, 988457 / 1000000, 1088457 / 1000000, 1188457 / 1000000, 1288457 / 1000000,
  1388457 / 1000000, 1488457 / 1000000, 1588457 / 1000000, 1688457 / 1000000, 1888457 / 1000000, 1988457 / 1000000,
  2088457 / 1000000, 2188457 / 1000000, 2288457 / 1000000, 2388457 / 1000000, 2488457 / 1000000, 2788457 / 1000000,
  2888457 / 1000000, 2988457 / 1000000, 3088457 / 1000000, 3188457 / 1000000, 3288457 / 1000000, 3388457 / 1000000,
  3488457 / 1000000, 3588457 / 1000000, 3688457 / 1000000, 3788457 / 1000000, 3888457 / 1000000, 3988457 / 1000000]

/-- The constant coefficients `d_j` of the certificate's far cosines. -/
def certD : Fin 29 → ℚ := ![47956034 / 1000000, -40155556 / 1000000, -70095620 / 1000000, 143888572 / 1000000,
  -210342710 / 1000000, 266091346 / 1000000, -151960924 / 1000000, -69386531 / 1000000, 121377562 / 1000000,
  -67417608 / 1000000, 46243246 / 1000000, -36698830 / 1000000, 1529324 / 1000000, 95127357 / 1000000,
  -135928391 / 1000000, 66158506 / 1000000, -3309321 / 1000000, -11962296 / 1000000, 5411131 / 1000000,
  7250685 / 1000000, 19263504 / 1000000, -68198058 / 1000000, 99323622 / 1000000, -114120834 / 1000000,
  122837407 / 1000000, -111688458 / 1000000, 75130380 / 1000000, -33101665 / 1000000, 7078851 / 1000000]

/-- The `τ²` coefficients `e_j` of the certificate's far cosines (nonzero only at `j = 0, 1, 28`). -/
def certE : Fin 29 → ℚ := ![407382 / 1000000, -215917 / 1000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 13524 / 1000000]

/-- The odd-sector margin `λ` the certificate proves. -/
def lam : ℚ := 7 / 1000

/-- The certificate function
`G(τ) = τ² (k(τ) − √2 log 2 cos(τ log 2) − λ) + Σ_j (d_j + e_j τ²) cos(τ s_j)`, with `k = archKernel`. Its
nonnegativity on `τ > 0` is the hypothesis of the odd-sector door at level `11/5`: the prime 2 alone keeps the odd
sector of the Weil form (without its pole term) at least `λ ‖g‖²`. -/
noncomputable def oddCertG (τ : ℝ) : ℝ :=
  τ ^ 2 * (RH.Thesis.archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) - (lam : ℝ))
    + ∑ j : Fin 29, ((certD j : ℝ) + (certE j : ℝ) * τ ^ 2) * Real.cos (τ * (certS j : ℝ))

end RH.OddPrimeTwo.Check
