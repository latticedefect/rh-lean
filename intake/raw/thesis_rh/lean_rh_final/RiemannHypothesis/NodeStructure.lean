import SpherePacking.Dim24.MagicFunction.A.Zeros.DoubleZeros
import SpherePacking.Dim24.MagicFunction.F.Sign.SignConditions

/-!
# `NodeStructure` — the interpolation nodes' double zeros, imported

The A1-d24 finding, formalized by import: the packing extremizer is
`sin²(π‖x‖²/2)·(thermal Laplace kernel)` — sine-of-πr² phase SQUARED —
with kernel-proved zeros AND vanishing derivatives at the nodes
`‖x‖² = 2k` (the CKMRV interpolation basis structure). Our annihilator
`d₀⁺ = sin(πx²)/sinh(πx)` (`RamanujanAnnihilator`) is the FIRST power of
the same phase over the same thermal-kernel species: simple zeros at the
nodes — exactly the split receipt 116 measured on the certified
minimizer (simple zeros, pinned). One construction, two exponents:
k = 2 interpolates (packing), k = 1 annihilates (uniqueness). The d24
cell walls (the Cohn–Elkies sign conditions) are imported alongside,
completing `PackingCell`'s d8 pair. Wrappers only; the mathematics is
the package's, sorry-free. Fillers adjust name resolution only,
reported verbatim.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/NodeStructure.lean`,
ported 2026-07-03, statements unchanged (`SpherePacking.*` imports point
at the identical vendored corpus present in both trees).
-/

namespace RiemannHypothesis.NodeStructure

noncomputable section

open SpherePacking

/-- **Double zeros at the nodes (value)**: the d24 `+1` eigenfunction
vanishes at every `‖x‖² = 2k`, `k ≥ 2` (package
`a_zero_of_norm_sq_eq_two_mul`). -/
theorem node_zero (k : ℕ) (hk : 2 ≤ k) (x : EuclideanSpace ℝ (Fin 24))
    (hx : ‖x‖ ^ 2 = (2 : ℝ) * k) :
    Dim24.a x = 0 := by
  exact Dim24.ZerosAux.a_zero_of_norm_sq_eq_two_mul k hk x hx

/-- **Double zeros at the nodes (derivative)**: the radial profile's
derivative also vanishes at `√(2k)` for `k > 2` (package
`aRadial_hasDerivAt_zero_of_two_lt`) — the zeros are DOUBLE: the
interpolation-basis structure, against the annihilator's simple zeros
(`RamanujanAnnihilator.d0_zero_at_sqrt`, receipt 116's measurement). -/
theorem node_deriv_zero (k : ℕ) (hk : 2 < k) :
    HasDerivAt Dim24.aRadial 0 (Real.sqrt (2 * k)) := by
  exact Dim24.ZerosAux.aRadial_hasDerivAt_zero_of_two_lt k hk

/-- **The d24 spatial wall**: `f ≤ 0` beyond the Leech radius `‖x‖ = 2`
(package `f_cohnElkies₁`). -/
theorem cell24_spatial_wall (x : EuclideanSpace ℝ (Fin 24))
    (hx : ‖x‖ ≥ 2) : (Dim24.f x).re ≤ 0 := by
  exact Dim24.f_cohnElkies₁ x hx

/-- **The d24 spectral wall**: `𝓕f ≥ 0` everywhere (package
`f_cohnElkies₂`). -/
theorem cell24_spectral_wall :
    ∀ y : EuclideanSpace ℝ (Fin 24),
      (FourierTransform.fourierCLE ℂ
        (SchwartzMap (EuclideanSpace ℝ (Fin 24)) ℂ) Dim24.f y).re ≥ 0 := by
  exact Dim24.f_cohnElkies₂

end

end RiemannHypothesis.NodeStructure
