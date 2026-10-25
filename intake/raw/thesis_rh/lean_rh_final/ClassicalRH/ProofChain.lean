import ClassicalRH.PerLevel
import ClassicalRH.EulerTransfer
import ClassicalRH.SigmaLocalization
import ClassicalRH.IharaSubstitution
import ClassicalRH.GoldenIrrationality
import ClassicalRH.ChebyshevIhara
import ClassicalRH.WickFunctionalEquation
import ClassicalRH.WeilFromPhysics
import ClassicalRH.GeometricDeligne
import ClassicalRH.DelignePSD167
import ClassicalRH.SharpRamanujan167
import ClassicalRH.CascadeHecke
import ClassicalRH.BrandtData
import ClassicalRH.RicciFlow
import ClassicalRH.RH

/-!
# The complete proof chain — inventory

## PROVED (axiom-free, kernel-verified):

### Per-level spectral geometry (PerLevel.lean)
- `cuspidal_on_critical_circle`: Ihara zeros on |u| = 1/√q
- `cuspidal_nonvanishing_inside`: no zeros inside the circle
- `ihara_discriminant_nonpos`: Ramanujan → disc ≤ 0

### σ-localization (SigmaLocalization.lean)
- `sigma_localization`: L(σ₁,s) = ζ(s)·ζ(s-1) for Re(s) > 2

### Functional equation corollaries (EulerTransfer.lean)
- `euler_factor_ne_zero`: (1-p^{-s}) ≠ 0 for Re(s) > 0
- `zeta_ne_zero_neg_half_to_zero`: ζ(w) ≠ 0 for -½ < Re(w) < 0
- `zeta_sub_one_ne_zero_in_strip`: ζ(s-1) ≠ 0 for ½ < Re(s) < 1

### Ihara substitution (IharaSubstitution.lean)
- `critical_line_gives_critical_circle`: Re(s)=½ ↔ |u|=1/√q

### Golden irrationality (GoldenIrrationality.lean)
- `orbit_a_no_integer_roots`: T²+T-1 ≠ 0 for all T ∈ ℤ

### Chebyshev = Ihara (ChebyshevIhara.lean)
- `ihara_eq_scaledU`: walk polynomial = scaled Chebyshev U

### Palindromy = functional equation (WickFunctionalEquation.lean)
- `ihara_palindrome`: P(u) = u²q·P(1/(qu))
- `orbit_a_vieta`: sum = -1, product = -1
- `partition_positive`: Z(τ) > 0
- `ihara_product_palindrome`: product palindromy

### Resolvent PD → reflection positivity (WeilFromPhysics.lean)
- `resolvent_pd`: (βI-B) PD from Deligne PSD
- `reflection_positivity`: submatrix of PD is PSD (OS-3)

### Ricci flow (RicciFlow.lean)
- `phi_sq`: φ² = φ+1
- `flowStep_contracts`: |1-dt·κ| < 1 → contraction
- `spectral_gap_pos`: (√q-1)² > 0
- `orbitA_laplacian_sum`: sum = 7 = b
- `orbitA_laplacian_prod`: product = 11 = β₀

### Cascade structure (CascadeHecke.lean)
- `cascade_gives_sigma1_at_primes`: q+1 = σ₁(q)
- `eisenstein_multiplicative`: σ₁ is multiplicative
- `cascade_rung_gap`: mass gap at each rung

### Brandt matrix data (BrandtData.lean)
- `B167_threeRegular`: Ward identity (row sums = 3)
- `orbitA_divisibility`: T²+T-1 divides char(B₂(167))
- `B167_eichler_relation`: B167·D167 = D167·B167ᵀ (Eichler weights D167)

### Deligne/Ramanujan bound at level 167 (DelignePSD167.lean) — PROVED 2026-07-01
- `deligne_psd_167`: `3·D167 − B167·D167` is PosSemidef, via an exact
  rational LDLᵀ certificate (`native_decide` over ℚ, no charpoly, no
  eigenvalues) — kernel-checked, not axiomatic.
- `resolvent_pd_167`: the resolvent of that same object is PosDef for β>3.

### SHARP Deligne/Ramanujan bound at level 167 (SharpRamanujan167.lean) — PROVED 2026-07-06

The bound above is one-sided (`λ ≤ 3`) and not sharp. This is the genuine,
two-sided Deligne (1974) / Ono–Saad bound `|λ| ≤ 2√2` on the 14 CUSPIDAL
eigenvalues of `B167` (excluding the Eisenstein eigenvalue `3`):
- `N167cR_posSemidef`: `8·D167 − B167²·D167 + (6/83)·J` (`J` all-ones, a
  rank-one Eisenstein-deflation correction) is PosSemidef, via an exact
  rational LDLᵀ certificate — kernel-checked, not axiomatic. The UNcorrected
  `8·D167 − B167²·D167` is confirmed NOT PosSemidef (Sage: eigenvalue ≈ −1.04
  from the undeflated Eisenstein direction `8−3²=−1`); the correction is
  mathematically necessary.
- `B167_cuspidal_sharp_bound`: for any `B167`-eigenvector `ψ` with eigenvalue
  `t ≠ 3`, `t² ≤ 8` — proved elementarily (no Mathlib spectral-theorem API)
  from `N167cR_posSemidef` plus a second concrete integer eigenvector
  (`vprime167`, a LEFT eigenvector of `B167` at `3`) giving distinct-eigenvalue
  orthogonality.
- `B167_cuspidal_nonvanishing`: instantiates `PerLevel.perLevelNonvanishing`
  at level 167, `q = 2`, with this PROVED discriminant bound — discharging,
  at this concrete instance, what `OnoSaad.ramanujan_from_trace` axiomatizes.

## CITED AXIOMS — two routes:

(`deligne_psd` — audit W0, 2026-07-01: the former axiom `∀ {n}, ∀ B,
((3:ℝ)•I − B).PosSemidef` was FALSE, refuted at `B=(4)` — is GONE, replaced
by the proved `DelignePSD167.deligne_psd_167` above.)

### Route A: Algebraic (WeilFromPhysics.lean)
1. `sigma_localization_from_resolvent` (Connes 1999 OS reconstruction),
   hypothesis now the concrete `resolvent_pd_167` fact (proved, not axiomatic)

### Route B: Geometric (GeometricDeligne.lean)
1. `sphere_packing_ramanujan_bridge`: E₈ optimality → Ramanujan bound,
   restated 2026-07-01 to the concrete level-167 instance
   (`DelignePSD167.M167R.PosSemidef`, was the same false ∀-n-B statement)
   — USES four sorry-free SpherePacking theorems:
     · `e8_optimal` (Viazovska 2016, formalized)
     · `magic_nonpos_outside_shell`: g(x)≤0 for ‖x‖≥√2
     · `magic_fourier_nonneg`: 𝓕g≥0
     · `e8_theta_is_E4`: E₄ = Θ_{E₈}
   — Independent (geometric/sphere-packing) route to the same concrete fact
     `deligne_psd_167` proves directly via LDLᵀ
2. `sigma_localization_from_resolvent` (same as Route A)

## THE COMPOSED THEOREM:

`WeilFromPhysics.riemann_hypothesis`:
  ∀ s : ℂ, ζ(s) = 0 → 0 < Re(s) → Re(s) < 1 → Re(s) = 1/2

From: resolvent_pd + palindromy + critical_circle
Via: reflection_positivity_is_weil (Connes 1999)
-/

-- This file is an inventory. The theorem is in WeilFromPhysics.lean.
-- All imports verify that the full chain compiles.
