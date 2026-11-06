-- VENDORED from intake/raw/plans_2026-10-31/thermo_47/Theta.lean@029fda21 (whole file; commit 029fda21, finite theta-shell checks): the module laid out at Gate A as Plans.Oct31.ThermoTheta, minus the
-- declarations frozen in ['Def_RH_Lattice_ThermoTheta'], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Lattice_ThermoTheta

/-!
# thermo_47 / Theta: the Eisenstein coefficient identities behind "photon = the full high-dimensional lattice"

`θ_{E₈} = E₄ = 1 + 240 Σ σ₃(n) qⁿ`, and `θ_{E₈ ⊕ E₈} = θ_{D₁₆⁺} = E₄² = E₈ = 1 + 480 Σ σ₇(n) qⁿ` (since `dim M₈ = 1`).
The all-`n` identity `σ₇(n) = σ₃(n) + 120 Σ_{0<m<n} σ₃(m) σ₃(n−m)` is the classical Ramanujan/Hurwitz identity; it needs the
dimension of the space of modular forms and is NOT formalised here. We only check it for `n ≤ 14` (finite, `decide`).
-/

namespace Thermo47




/-- Finite check of `E₄² = E₈`: `480 σ₇(n) = 2·240 σ₃(n) + (240)² Σ σ₃(m)σ₃(n−m)`, i.e. `σ₇(n) = σ₃(n) + 120 Σ σ₃(m) σ₃(n−m)`. -/
theorem E4_sq_eq_E8_upto_vendored :
    ∀ n ∈ Finset.Icc 1 14, sig 7 n = sig 3 n + 120 * ∑ m ∈ Finset.Ioo 0 n, sig 3 m * sig 3 (n - m) := by
  decide +kernel

theorem sig_first_vendored : sig 3 1 = 1 ∧ sig 3 2 = 9 ∧ sig 3 3 = 28 ∧ sig 7 2 = 129 := by decide +kernel

/-- Leech: `θ_Λ = E₁₂ − (65520/691) Δ`, i.e. `r_Λ(2n) = (65520/691)(σ₁₁(n) − τ(n))` with `τ(1..4) = 1, −24, 252, −1472`.
Checked for `n = 1..4`: `0, 196560, 16773120, 398034000` (the Leech shell counts). The inequality `σ₁₁(n) ≥ τ(n)` that the
thesis (receipts 134–135) draws from `θ_Λ ≥ 0` is just `r_Λ ≥ 0`. -/
theorem leech_shells_vendored :
    65520 * ((sig 11 1 : ℤ) - 1) = 0 * 691 ∧ 65520 * ((sig 11 2 : ℤ) + 24) = 196560 * 691 ∧
    65520 * ((sig 11 3 : ℤ) - 252) = 16773120 * 691 ∧ 65520 * ((sig 11 4 : ℤ) + 1472) = 398034000 * 691 := by
  decide +kernel

/-- `E₈`: `r(2n) = 240 σ₃(n)`: `240, 2160, 6720, …` -/
theorem e8_shells_vendored : 240 * sig 3 1 = 240 ∧ 240 * sig 3 2 = 2160 ∧ 240 * sig 3 3 = 6720 := by decide +kernel

end Thermo47
