import SpherePacking.Dim8.MagicFunction.g.Basic
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.TheoremG1
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralA
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralB
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqA
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqB

/-!
# `SignMechanism` — the d8 sign anatomy, at source

Wraps `SpherePacking.Dim8.MagicFunction.g.CohnElkies.{SignConditions, TheoremG1,
IntegralA, IntegralB, IneqA, IneqB}`: the sin^k × signed-thermal-Laplace
anatomy at k = 2 (packing), at source; the k = 1 twin is the Ramanujan
annihilator (`RamanujanAnnihilator.lean`); the two kernels' signs `A < 0` /
`B > 0` are the two sectors' payments.

Import audit (per-theorem, all `public theorem`/`public def`, accessible
directly since the package's module boundaries in this cluster mark every
statement used here `public`):
* `g_sign_beyond_sqrt2` re-exports `MagicFunction.g.CohnElkies.g_cohnElkies₁`
  (Cohn-Elkies condition (g1), file `TheoremG1.lean`) verbatim.
* `fourier_g_nonneg_all` re-exports `MagicFunction.g.CohnElkies.g_cohnElkies₂`
  (Cohn-Elkies condition (g2)) verbatim.
* `g_laplace_representation` re-exports `MagicFunction.g.CohnElkies.gRadial_eq_integral_A`
  (file `IntegralA.lean`) verbatim — `gRadial u = (π/2160)·sin²(πu/2)·∫₀^∞ A(t)e^(-πut)dt`
  for `u > 2`.
* `fourier_laplace_representation` re-exports `MagicFunction.g.CohnElkies.fourier_g_eq_integral_B`
  (file `IntegralB.lean`) verbatim — the Fourier-side twin with kernel `B`.
* `kernel_signs` re-exports `MagicFunction.g.CohnElkies.A_neg` (file `IneqA.lean`)
  and `MagicFunction.g.CohnElkies.B_pos` (file `IneqB.lean`) verbatim, bundled
  as a conjunction (mirroring `PackingCell.cell_saturation_self_dual`'s idiom).
-/

namespace ClassicalRH.Confluence.SignMechanism

noncomputable section

open scoped FourierTransform SchwartzMap

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-- **Cohn-Elkies condition (g1)**: `g` is nonpositive beyond radius `√2`
(package `g_cohnElkies₁`). -/
theorem g_sign_beyond_sqrt2 : ∀ x : ℝ⁸, ‖x‖ ≥ Real.sqrt 2 → (g x).re ≤ 0 :=
  MagicFunction.g.CohnElkies.g_cohnElkies₁

/-- **Cohn-Elkies condition (g2)**: the Fourier transform `𝓕 g` has
nonnegative real part everywhere (package `g_cohnElkies₂`). -/
theorem fourier_g_nonneg_all : ∀ x : ℝ⁸, (𝓕 g x).re ≥ 0 :=
  MagicFunction.g.CohnElkies.g_cohnElkies₂

/-- **The spatial Laplace representation**: for `u > 2`, `gRadial u =
(π/2160)·sin²(πu/2)·∫₀^∞ A(t)·e^(-πut) dt` — the `k = 2` sin-power ×
signed-thermal-kernel anatomy (package `gRadial_eq_integral_A`). -/
theorem g_laplace_representation {u : ℝ} (hu : 2 < u) :
    MagicFunction.g.CohnElkies.gRadial u =
      (Real.pi / 2160 : ℂ) * (Real.sin (Real.pi * u / 2) : ℂ) ^ 2 *
        ∫ t in Set.Ioi (0 : ℝ), (MagicFunction.g.CohnElkies.A t : ℂ) *
          (Real.exp (-Real.pi * u * t) : ℂ) :=
  MagicFunction.g.CohnElkies.gRadial_eq_integral_A hu

/-- **The spectral Laplace representation**: for `‖x‖² > 0`, `𝓕 g x =
(π/2160)·sin²(π‖x‖²/2)·∫₀^∞ B(t)·e^(-π‖x‖²t) dt` — the Fourier-side twin of
`g_laplace_representation`, with the opposite-signed kernel `B` (package
`fourier_g_eq_integral_B`). -/
theorem fourier_laplace_representation {x : ℝ⁸} (hx : 0 < ‖x‖ ^ 2) :
    (𝓕 g x) =
      (Real.pi / 2160 : ℂ) * (Real.sin (Real.pi * ‖x‖ ^ 2 / 2) : ℂ) ^ 2 *
        ∫ t in Set.Ioi (0 : ℝ), (MagicFunction.g.CohnElkies.B t : ℂ) *
          (Real.exp (-Real.pi * ‖x‖ ^ 2 * t) : ℂ) :=
  MagicFunction.g.CohnElkies.fourier_g_eq_integral_B hx

/-- **The two kernels' signs — the two sectors' payments**: `A(t) < 0` (the
spatial/vanishing sector) and `B(t) > 0` (the spectral/nonnegative sector)
for every `t > 0` (package `A_neg`, `B_pos`). -/
theorem kernel_signs {t : ℝ} (ht : 0 < t) :
    MagicFunction.g.CohnElkies.A t < 0 ∧ 0 < MagicFunction.g.CohnElkies.B t :=
  ⟨MagicFunction.g.CohnElkies.A_neg ht, MagicFunction.g.CohnElkies.B_pos ht⟩

end

end ClassicalRH.Confluence.SignMechanism
