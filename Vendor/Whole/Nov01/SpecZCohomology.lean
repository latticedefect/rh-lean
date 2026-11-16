-- VENDORED from intake/raw/plans_2026-11-01/paths/SpecZCohomology.lean@e492729b (whole file, sealed as it is; source sha256 d563e94e47ee1d1f7a66588d30228fb97cc947747c9d835fa3daa5638ff92570): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The specification of the missing cohomology for Spec ℤ (2026-11-01)
Tom: "how do we find the right cohomology", "yeah go for it".

The Riemann–Roch dictionary (`riemannroch/RiemannRoch.lean`) runs OpenAI's surface effectivity proof verbatim for windows:
`h⁰` and `h²` are the two poles (`s = 1`, `s = 0`), Serre duality is the flip `w ↦ −w`, `χ = 2M₀² − W`, the photon is the ample
class, and `h¹` is the Weil form `W_x` itself. The only step that is not free is `h¹ ≥ 0` (`h1_nonneg_iff_rh`): on a surface it
holds because `h¹` is a dimension; in Weil's proof for curves because of Rosati positivity, `Tr(φ ∘ φ′) > 0`.

This file is the machine-checked specification of the object that would make it free: at each support `x`, a real inner
product space `H x` (for Hilbert–Schmidt operators the norm below is `Tr(U U*)`) and a LINEAR map `U x` from test functions
to `H x`, such that on photon-orthogonal (pole-free) windows the Weil form is a squared norm. `rh_of_specZCohomology`: any
such object gives Mathlib's `RiemannHypothesis`.

Conversely, under RH such an object exists abstractly (the GNS / completion construction from the positive form; not
formalised here), so the specification is equivalent to RH: its content is a NATURAL construction. Optional naturality
fields a candidate should be checked against: the dilation (scaling) flow acting unitarily (the throat), the flip as a duality
on `H`, Hecke/prime operators acting compatibly. Candidates to test: Connes' adèle class space (spectral realisation of the
zeros, with the Weil distribution as a trace, positivity not built in), Connes–Consani's arithmetic and scaling sites,
Deninger's foliated dynamical systems, 𝔽₁ / λ-ring models of Spec ℤ × Spec ℤ.
-/

namespace RH.Paths.SpecZ

open RH.Thesis

/-- **The cohomology specification.** At each support `x`, a real inner product space `H x` and a linear map `U x` from test
functions to it, with `weilForm x g = ‖U x g‖²` on every pole-free window of level `x`. -/
structure SpecZCohomology where
  H : ℝ → Type
  [ng : ∀ x, NormedAddCommGroup (H x)]
  [ips : ∀ x, InnerProductSpace ℝ (H x)]
  U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] H x
  weil_eq_norm : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = ‖U x g‖ ^ 2

attribute [instance] SpecZCohomology.ng SpecZCohomology.ips

/-- **A cohomology meeting the specification gives RH**: the Weil form is a squared norm, hence nonnegative, on every
photon-orthogonal window at every support, which is the sealed photon-free positivity. -/
theorem rh_of_specZCohomology (C : SpecZCohomology) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  rw [C.weil_eq_norm x hx g hg hM]
  positivity

end RH.Paths.SpecZ
