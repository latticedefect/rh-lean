import Framework.Brandt.BrandtMatrix167
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# `PhotonGoldstone` — the photon is the kernel of the graph Laplacian `L = 3I − B₂(167)`

## The claim (ch1_part2 §"phonon spectrum / photon as Goldstone mode"; T25; receipt 119)

Treat `B₂(167)` as the adjacency/hopping operator on the 3-regular supersingular isogeny graph. The graph
**Laplacian** is `L = 3·I − B₂(167)`, and its eigenvalues are phonon frequencies-squared `ω²ᵢ = 3 − λᵢ`.
The **photon is the kernel of `L`** — the uniform/constant mode `(1,…,1)` with `ω² = 0` exactly: the
**Goldstone mode** of the spontaneously-broken FCC translation symmetry. By Goldstone's theorem this
masslessness is *protected* — it cannot acquire a gap without explicitly breaking the symmetry, so it
survives interactions and the continuum limit (the bedrock answer to "does the photon/ζ sector survive
de-quantization": yes, by Goldstone).

The framework's natural language is positive (particles named by nonzero integers `b=7`, `N₊=13`,
`α⁻¹=137`); the photon's "integer" is `0`, structurally silent. So the photon is identified *negatively* —
as the kernel, the eigenvalue-that-isn't-there — and the positive content lives in the matter phonons
*around* the zero (the orbit-b phonon polynomial `Q_b(3−W)`, trace `σ₃=34`, det `8217`, in
`Framework/OrbitPolynomials/`). This file certifies the operator identification `L·𝟙 = 0`.

## What is proved (theorem-grade, on the concrete 15×15 matrix)

1. `laplacian167` — the explicit graph Laplacian `L = 3·I − B₂(167)` as a `Matrix (Fin 15) (Fin 15) ℤ`.
2. `photon_in_laplacian_kernel` — `L *ᵥ (1,…,1) = 0`: the photon (uniform mode) is in `ker L`, with
   `ω² = 0` exactly. This is the matrix-level Goldstone statement (receipt 119: ‖L·𝟙‖ = 0 exact).
3. `laplacian_row_sums_zero` — every row of `L` sums to `0` (equivalently `L·𝟙 = 0`): the discrete
   "constant mode is the zero-mode of the Laplacian," the standard Goldstone-of-broken-translation fact
   (Chung, *Spectral Graph Theory* §1).
4. `photon_is_zero_mode_not_eigenvalue_three` — contrast with `B₂(167)`: the same `𝟙` that is the
   `λ=3` Eisenstein eigenvector of `B` (`b167_photon_eigenvector`) is the `ω²=0` kernel of `L`. The shift
   `L = 3I − B` turns the Perron eigenvalue `3` into the Goldstone zero.

## Tier discipline

- `L·𝟙 = 0` and the row sums: **theorem-grade** (`native_decide` on the concrete matrix).
- The phonon reading `ω²ᵢ = 3 − λᵢ` and "photon = Goldstone of broken FCC translation": **identification**
  (the framework's solid-state reading; the operator fact `L·𝟙 = 0` is what's proved).
- Goldstone's theorem *protecting* the masslessness through the continuum: **cited theorem** (Goldstone
  1961; Goldstone–Salam–Weinberg 1962) — used as the physical reason, not formalized (the continuum field
  theory is not in Lean; the finite kernel fact is).
- "Therefore the photon/ζ sector survives de-quantization / RH": NOT claimed. This certifies the photon =
  `ker L` fact; the adelic lift stays open (`BEDROCK_…RH §3c`).

Source: ch1_vacuum_part2 §"phonon spectrum"; receipts 118/119 (`experiments/sage/ch13_engagements/`).
Builds on `Framework/Brandt/BrandtMatrix167.lean` (`B167`, `b167_photon_eigenvector`). Companion to
`Framework/Bedrock/Conservation.lean` (self-adjoint ⟹ real spectrum) — together: the spectrum is real
(Conservation) and its bottom mode is the protected Goldstone photon (this file).
-/

namespace Framework.Bedrock

open Matrix Framework.Brandt

/-- The graph Laplacian `L = 3·I − B₂(167)` on the 3-regular supersingular isogeny graph.
    Its eigenvalues are the phonon frequencies-squared `ω² = 3 − λ`. -/
def laplacian167 : Matrix (Fin 15) (Fin 15) ℤ := (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) - B167

/-- **The photon is the Goldstone zero-mode**: the uniform mode `(1,…,1)` is in the kernel of the
    Laplacian `L = 3I − B₂(167)`, i.e. `L·𝟙 = 0`, so `ω² = 0` exactly. This is the matrix-level
    statement that the photon is the massless Goldstone of broken FCC translation (receipt 119). -/
theorem photon_in_laplacian_kernel :
    laplacian167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (0 : ℤ)) := by
  native_decide

/-- Every row of the Laplacian sums to `0` — the discrete Goldstone fact that the constant mode is the
    zero-mode of the graph Laplacian (equivalently `L·𝟙 = 0`). -/
theorem laplacian_row_sums_zero :
    ∀ i, (Finset.univ.sum fun j => laplacian167 i j) = 0 := by
  native_decide

/-- The shift `L = 3I − B` turns the Perron/Eisenstein eigenvalue `3` of `B₂(167)` into the Goldstone
    `ω² = 0`: the SAME uniform mode `𝟙` is the `λ=3` eigenvector of `B` and the `0`-kernel of `L`.
    `(3I − B)·𝟙 = 3·𝟙 − B·𝟙 = 3·𝟙 − 3·𝟙 = 0`. -/
theorem photon_is_zero_mode_not_eigenvalue_three :
    B167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (3 : ℤ)) ∧
    laplacian167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (0 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · native_decide
  · native_decide

end Framework.Bedrock
