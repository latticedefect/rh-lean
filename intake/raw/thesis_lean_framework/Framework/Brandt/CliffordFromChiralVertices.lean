import Framework.Bedrock.Constants
import LeanSage

/-!
# `CliffordFromChiralVertices` — Cl(1,3) from the 4 chiral vertices + quaternion 24-cell

## The claim (ch3 §3.6, tightened by fresh_start)

The Dirac algebra is not postulated — it is **inherited from the directed-multigraph
chirality of `B₂(167)`** and realized on the 4 chiral vertices `{0, 1, 2, 11}`:

  - `B₂(167)` is non-symmetric (`B[0,1] = 2 ≠ B[1,0] = 1`, `B[11,2] = 3 ≠ B[2,11] = 1`):
    the Kerr prograde/retrograde distinction inherited through the isogeny `φ`/`φ̂`
    asymmetry (`|Aut(E_i)| ≠ |Aut(E_j)|` at `j = 0, 1728`). This forward/backward
    asymmetry IS the chirality (`γ⁵`).
  - The 4 chiral vertices split into two `2×2` Pauli blocks: Block 1 `{0,1}` (chirality,
    `j = 1728`) with `det = −q = −2`; Block 2 `{2,11}` (spin, `j = 0`) with `det = −n_c =
    −3`. The tensor product gives the Weyl representation, all 10 anticommutators
    `{γ^μ, γ^ν} = 2η^{μν}` verified (Sage `95_clifford_algebra_derived.sage`, 28 PASS).
  - The block determinants encode the metric `diag(q, n_c, n_c, n_c) = (2,3,3,3) →
    (+1,−1,−1,−1) = η`: Minkowski signature from the isogeny-prime-over-colour ratio.
  - The frame is not abstract: `Cl(1,3) = ℍ_L ⊗ ℍ_R` of a genuine `E₈` Hopf-fiber
    24-cell (`240 = 10 · 24`), the quaternion left/right frame of the 24 unit Hurwitz
    quaternions (Sage `75_W7_quaternion_24cell_frame.sage`, 2026-05-18 tightening).
  - The Wilson chiral point `κ_c = 1/(2dr) = 1/(2·4·3) = 1/24 = 1/(2 Z_A)`, Wilson
    parameter `r = n_c = 3` (the tightened T₁₁ form, Ch 10 §10.3).
  - `15 = 4 + 11`: 4 chiral vertices carry the Clifford/spacetime structure, the
    remaining `11 = β₀` carry the matter the gamma matrices act on.

This file certifies the integer arithmetic. The full Clifford-algebra verification
(anticommutators, eigenvalues `±√n_c`) is computation-grade (Sage 95); "the Dirac
algebra IS the Brandt directed-multigraph chirality on the `E₈` quaternion 24-cell" is
identification-grade; the arithmetic below is theorem-grade decidable `Nat`.

## Tier discipline

- `4 + 11 = 15`, the block edge products `2·1 = 2`, `3·1 = 3`, `240 = 10·24`,
  `2·4·3 = 24 = 2·12`, `2·6 = 12`: **theorem-grade** (decidable `Nat`).
- the 10 anticommutators, the eigenvalues, the metric normalisation: **computation-grade**
  (Sage 95 / 75).
- "Dirac algebra = Brandt chirality on the `E₈` quaternion 24-cell": **identification**.

## Source pointers

- `thesis/chapters/ch3_forces.md` §3.6 (lines 1242–1311): the directed-multigraph
  chirality, the `A² = −η` decomposition, the Block-1×Block-2 Cl(1,3) construction, the
  quaternion 24-cell frame, and `γ⁵` from orbit-a eigenvector projection.
- `paper_gold/verification/95_clifford_algebra_derived.sage` (28 PASS);
  `fresh_derivation/220_continuum_derivative/75_W7_quaternion_24cell_frame.sage` (the
  `ℍ_L ⊗ ℍ_R` frame); `62_dirac_from_fcc.sage`.
- fresh_start/38, 67 (the tightened T₁₁ Wilson-Dirac / `F₁₂` magnetic vertex — Ch 10
  §10.3/§10.4); newer framing authoritative on conflict.

## Cross-references

- `Framework/Brandt/WilsonDiracCorrelator.lean` — `M_k = −(B^k)_00`, the magnetic
  correlator; the tightened operator-level Dirac content.
- `Framework/Brandt/DiracResonance.lean` — `p ≡ −1 mod 12` (why 167, 263 carry Dirac).
- `Framework/Substrate/GaugeGroupFCC.lean` — `projection_two_thirds` (`2/3 =
  cos²([111],[110])` = the prograde/retrograde edge-ratio product).
- `Framework/Cascade/E8H4GoldenFold.lean` — the `E₈` Hopf/Elser-Sloane geometry.
-/

namespace Framework.Brandt

/-- **`15 = 4 + 11`** — the 4 chiral vertices `{0,1,2,11}` carry the Clifford/spacetime
    structure; the remaining `11 = β₀` carry the matter the gamma matrices act on. -/
theorem clifford_matter_split : (4 : Nat) + 11 = 15 := by sage

/-- **Block 1 `{0,1}` (chirality, `j = 1728`): edge weights `B[0,1]·B[1,0] = 2·1 = 2 =
    q`** — the block determinant magnitude is the isogeny prime (the time `γ⁰` block). -/
theorem block1_det_is_q : (2 : Nat) * 1 = 2 := by sage

/-- **Block 2 `{2,11}` (spin, `j = 0`): edge weights `B[11,2]·B[2,11] = 3·1 = 3 = n_c`**
    — the block determinant magnitude is the colour count (the space `γⁱ` block). The
    unnormalised metric `diag(q, n_c, n_c, n_c) = (2,3,3,3)` normalises to `η =
    (+1,−1,−1,−1)`: Minkowski signature from the isogeny-prime/colour ratio. -/
theorem block2_det_is_nc : (3 : Nat) * 1 = 3 := by sage

/-- **The chirality product `|−Z_B/Z_A| = 6/12 = 1/2`** (the `iσ_y` coefficients `+1/2`
    on Block 1, `−1` on Block 2, product `−1/2`); cross-multiplication `2·6 = 12`. -/
theorem chirality_product_half : (2 : Nat) * 6 = 12 := by sage

/-- **`E₈ = 10 Hopf-fiber 24-cells: 240 = 10 · 24`.** The Cl(1,3) frame is the quaternion
    `ℍ_L ⊗ ℍ_R` of one such 24-cell (24 unit Hurwitz quaternions), not an abstract Pauli
    tensor — the `Spin(4) → Spin(1,3)` quaternionic spacetime-frame layer. -/
theorem e8_ten_24cells : (240 : Nat) = 10 * 24 := by sage

/-- **The Wilson chiral point `κ_c = 1/(2 d r) = 1/(2·4·3) = 1/24`**, with `d = σ₁ = 4`,
    Wilson parameter `r = n_c = 3`; the denominator `2·4·3 = 24`. -/
theorem wilson_chiral_point : (2 : Nat) * 4 * 3 = 24 := by sage

/-- **`κ_c = 1/24 = 1/(2 Z_A)`** — the chiral point is the inverse twice the FCC kissing
    number. -/
theorem chiral_point_is_2ZA : (24 : Nat) = 2 * 12 := by sage

end Framework.Brandt
