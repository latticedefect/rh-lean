import Framework.Bedrock.Constants
import LeanSage

/-!
# `BetaFunctionHigherLoops` — the QCD β-function decomposition and Λ_QCD

## The claim (ch3 §3.3)

The QCD β-function coefficients are spectral invariants of `B₂(167)`, with every
denominator a product of `{2, 3} = {σ₁⁽ᵇ⁾, n_c}` (gluons never access the coplanar
`S = 5` interface):

  - `β₀ = p₃⁽ᵇ⁾ = 11` (orbit-b cubic power sum = QCD one-loop; in `BetaZeroFactorization`);
  - `β₁ = σ₁⁽ᵇ⁾ · n_c · m₅ = 2 · 3 · 17 = 102` (pure-gauge two-loop);
  - `β₁` flavour coefficient `= σ₂⁽ᵇ⁾/n_c = 38/3` (`38 = N_B₄(167)`, the glueball walk);
  - `β₃` rational `= (m₅ · m₇ · 383)/Z_B = 149753/6`;
  - `β₃` `ζ(3)` coefficient `= σ₁ · n_c⁴ · β₀ = 4 · 81 · 11 = 3564`.

And `Λ_QCD` appears two ways: the closed form `Λ = m_e φ^{dim G₂}/σ₁⁽ᵇ⁾ · (Z_A²+1)/Z_A²
= m_e φ¹⁴/2 · 145/144 = 216.9 MeV` (PDG `217 ± 16`, `0.01σ`), and the framework-internal
spectral running between `μ₂` and `μ₃` (`Λ ≈ 213 MeV`, §9.3.1). Running `α_s(M_Z) =
1/√72` down through the framework quark thresholds gives `Λ⁽⁵⁾ = 205 MeV` (PDG `210±14`,
`0.3σ`); the `N_f = 3` perturbative extraction fails (`5.5σ`) where the non-perturbative
`Λ⁽³⁾ = m_p · b/(σ₁ S) = m_p · 7/20 = 328 MeV` matches PDG `332±17` (`0.2σ`).

This file certifies the integer factorisations. The β-coefficient values are
computation-grade (Sage `01_brandt_foundation.sage`, standard QCD); "the QCD β-function
IS the matter sector's return amplitude" is identification-grade; the arithmetic below is
theorem-grade decidable `Nat`.

## Tier discipline

- `102 = 2·3·17`, `38 = 2·19`, `3564 = 4·81·11`, `149753 = 17·23·383`, `145 = 144+1`,
  `14 = 2·7`: **theorem-grade** (decidable `Nat`).
- the β-coefficient identities with QCD and the Λ matches: **computation-grade** (Sage).
- "β₀ = orbit-b 3-walk; QCD running = matter-sector return amplitude":
  **identification-grade**.

## Source pointers

- `thesis/chapters/ch3_forces.md` §3.3 (lines 727–766): Λ_QCD closed form + quark-threshold
  running + the full β-function decomposition table.
- `paper_gold/verification/{01_brandt_foundation, 37_coxeter_pairwise_qcd_running,
  96_continuum_limit}.sage`.

## Cross-references

- `Framework/YangMills/BetaZeroFactorization.lean` — `β₀ = (11/3)·n_c = 11`; this file
  adds β₁, β₃, and Λ_QCD.
- `Framework/YangMills/BrandtTraceSquaredAtQ.lean` — `Tr(B₃²) = 72 = α_s⁻²`; the running
  endpoint.
- `Framework/Substrate/E8CoxeterExponents.lean` — `m₅ = 17`, `m₇ = 23` (the β₁/β₃ factors).
-/

namespace Framework.YangMills

/-! ### Two- and four-loop β-function coefficients -/

/-- **`β₁ = σ₁⁽ᵇ⁾ · n_c · m₅ = 2 · 3 · 17 = 102`** — the pure-gauge two-loop coefficient
    as orbit-b trace × colour × 5th `E₈` Coxeter exponent. -/
theorem beta1_factorization : (2 : Nat) * 3 * 17 = 102 := by sage

/-- **`β₁` flavour coefficient `= σ₂⁽ᵇ⁾/n_c = 38/3`**, numerator `38 = N_B₄(167) = 2·19`
    (the non-backtracking 4-walk = the scalar-glueball walk count). -/
theorem beta1_flavour_numerator : (38 : Nat) = 2 * 19 := by sage

/-- **`β₃` `ζ(3)` coefficient `= σ₁ · n_c⁴ · β₀ = 4 · 81 · 11 = 3564`.** -/
theorem beta3_zeta3_coefficient : (4 : Nat) * 81 * 11 = 3564 := by sage

/-- **`β₃` rational part `= (m₅ · m₇ · 383)/Z_B = 149753/6`**, numerator
    `149753 = 17 · 23 · 383`. -/
theorem beta3_rational_numerator : (17 : Nat) * 23 * 383 = 149753 := by sage

/-! ### Λ_QCD closed form -/

/-- **The Λ_QCD closed-form correction factor `(Z_A² + 1)/Z_A² = 145/144`**; numerator
    `145 = 144 + 1`. -/
theorem lambda_qcd_correction : (144 : Nat) + 1 = 145 := by sage

/-- **The Λ_QCD golden exponent `dim G₂ = 2b = 14`** in `Λ = m_e φ¹⁴/σ₁⁽ᵇ⁾ · 145/144`
    — the confinement scale lives in the `G₂` sector of `E₈ → F₄ × G₂`. -/
theorem lambda_qcd_golden_exponent : (14 : Nat) = 2 * 7 := by sage

/-- **The non-perturbative `Λ⁽³⁾ = m_p · b/(σ₁ S) = m_p · 7/20`**, denominator
    `σ₁ S = 4 · 5 = 20` (matches PDG `Λ⁽³⁾` where the `N_f = 3` perturbative extraction
    fails). -/
theorem lambda3_denominator : (4 : Nat) * 5 = 20 := by sage

end Framework.YangMills
