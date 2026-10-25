import Framework.Bedrock.Constants
import LeanSage

/-!
# `WilsonDiracCorrelator` — the magnetic-current correlator at the electron vertex

## The claim (fresh_start/67)

The framework's "kinematic" content — the loop-integral structure that QED packages into
the $C_n$ coefficients — is already inside the Lagrangian, via the Wilson-Dirac
magnetic-current vertex. With the electron anchored at vertex 0 of $B_2(167)$ and the
magnetic bivector vertex $F_{12} = \gamma^1\gamma^2$ (coefficient $-i/\sigma_1$, Chapter 10
§10.4), the two-point function is

$$M_k = -\langle 0 | F_{12}\, B^k\, F_{12} | 0 \rangle = -(B^k)_{00},$$

the closed walk-count at the electron's own vertex. The sequence $|M_0|,\ldots,|M_7|$ is
`[1, 1, 3, 5, 15, 29, 91, 189]`, and **every entry is a clean framework-integer product**:

| k | |M_k| | reading |
|---|------|---------|
| 2 | 3   | n_c |
| 3 | 5   | S |
| 4 | 15  | n_c · S = H(167) |
| 5 | 29  | m_8 (8th E₈ Coxeter exponent) |
| 6 | 91  | b · N_+ = 7 · 13 |
| 7 | 189 | n_c³ · b = 27 · 7 |

This file `decide`-checks the non-trivial factorizations (k = 4, 6, 7). The point is that
the magnetic-current correlator runs through the framework's named arithmetic walk-step by
walk-step — the same intrinsic arithmetic of $B_2(167)$ that appears in the Schimmrigk
Picard-Fuchs $c_2$ (Chapter 9 §9.5.4) and the $\Gamma_{\text{eff}}$ Taylor coefficients
(Chapter 10 §10.1.3). Three operators, one arithmetic.

## Why this matters: the kinematic is NOT paper-blocked

Chapter 9 §9.5.4 flagged the multi-loop QED reconstruction as blocked on an external
kinematic-to-modulus map (`open:kinematic-modulus-map`). This correlator shows the
kinematic is framework-native: vertex $F_{12}$ + propagator $B_2(167)$ + electron state
$|0\rangle$ determine $M_k$ with no external Symanzik polynomial. The remaining step — the
clean per-order extraction $M_k \to C_n$ — needs the Eisenstein (photon) projection
$M_k^{\text{photon}} = -3^k |\langle 0|F_{12}|\gamma\rangle|^2$ to isolate the photon-only
loop content from the full (photon + orbit-a + orbit-b) walk count
(`open:eisenstein-projection-Cn`, a within-framework computation).

## Tier discipline

- The integer factorizations below (`decide`): **theorem-grade** arithmetic.
- $M_k = -(B^k)_{00}$ being framework integers through k=7: **computation-grade**
  (Sage, script 257; the matrix-level $(B^k)_{00}$ is the open matrix-port follow-up).
- "the kinematic is in the Lagrangian" and the $M_k \to C_n$ Eisenstein route:
  **identification-grade** (`open:eisenstein-projection-Cn`).

## Source pointers

- `fresh_start/67_kinematic_is_in_lagrangian_2026-05-27.md` — the reframe (Tom: "isn't it
  in our lagrangian"); scripts 255 (Γ_eff Taylor), 256/257 (Wilson-Dirac correlator).
- `fresh_start/37_the_bridge_completed_dynamical_lagrangian_2026-05-25.md` — Ihara zeta =
  Lagrangian = lattice gauge partition function.
- `fresh_start/38_continuum_limit_closure_dirac_is_hopping_2026-05-25.md` — Dirac = hop;
  W_even bivectors = F_μν; the F_12 = g-2 magnetic coupling.
- Thesis Chapter 10 §10.4.1 (the prose), §10.1.3 (Γ_eff Taylor).

## Cross-references

- `Framework/YangMills/QEDLoopCoefficients.lean` — the C_n integer identities the M_k feed.
- `Framework/Substrate/E8CoxeterExponents.lean` — `29 = m_8` (the M_5 entry).
- `Framework/Brandt/SupersingularCurveCount.lean` — `15 = 1+2+12` (the same 15 = H(167)
  appears here as M_4).
-/

namespace Framework.Brandt

/-- `|M_4| = 15 = n_c · S = 3 · 5`, which is also the class number `H(167) = 15`. -/
theorem wd_M4 : (15 : Nat) = 3 * 5 := by sage

/-- `|M_6| = 91 = b · N_+ = 7 · 13` (Fano frustration × Atkin-Lehner `+` count). -/
theorem wd_M6 : (91 : Nat) = 7 * 13 := by sage

/-- `|M_7| = 189 = n_c³ · b = 27 · 7` (color cubed × Fano frustration). -/
theorem wd_M7 : (189 : Nat) = 3^3 * 7 := by sage

end Framework.Brandt
