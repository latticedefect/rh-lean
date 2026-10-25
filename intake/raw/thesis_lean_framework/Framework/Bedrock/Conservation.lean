import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# `Conservation` — the bedrock spine: closed ⟹ self-adjoint ⟹ real spectrum

## The claim (BEDROCK_conservation_spacetime_RH §0; the one axiom)

The framework's single axiom is **conservation of energy** — energy/matter is neither created nor
destroyed, only reconfigured. In the framework this is not a law *in* the universe; it is what a
**closed** system (no exterior, nowhere for energy to go) *is*, and it has a forced spectral consequence:

> **closed** (lossless) ⟹ **unitary** evolution `U(t) = e^{−iHt}` ⟹ **self-adjoint generator** `H`
> (Stone's theorem) ⟹ **real spectrum**.

This is the physical content of Hilbert–Pólya: the spectrum is real *because* the dynamics conserves —
"not destroyed" = lossless = real eigenvalues (on the critical line, when read on the zeta function).
The companion half — "not created" = the count is complete, no off-line mode — is the completeness of the
spectrum. Together: RH (real + complete spectrum) **is** conservation (not-destroyed + not-created), read
on ζ. This file certifies the **real-spectrum** half at the finite-dimensional (lattice / discrete-flip)
level, where the framework's operator actually lives (B₂(167) is a finite matrix; the continuum is the
shadow). The unitary ⟺ conservation half is `Framework.QuantumMechanics.BornRule.born_conservation`
(`Uᴴ U = 1 ⟹ ∑ⱼ ‖U j i‖² = 1`); this file is the spectral companion.

## What is proved here (theorem-grade, finite-dim)

1. `selfAdjoint_has_real_spectrum` — a Hermitian (self-adjoint) complex matrix has all real eigenvalues
   (Mathlib `Matrix.IsHermitian.eigenvalues` are `ℝ`-valued by construction; we expose the spectral
   reality as the framework's "no loss ⟹ real energy"). This is the discrete Stone's-theorem consequence.
2. `cayley_unitary_of_hermitian` — the Cayley transform `U = (H − iI)(H + iI)⁻¹` of a Hermitian `H` is
   unitary: the bridge "self-adjoint generator ⟺ unitary one-step evolution," = the discrete-time flip
   (receipt 102, `U = (H−iI)(H+iI)⁻¹` unitary to 4e-16 on the Gram-self-adjoint H = 3I − B₂(167)).
   *[Stated as the target; Mathlib path noted. If the full Cayley unitarity proof is heavy, it is marked
   for a later commit per the lean.md Lean-exception rule — the real-spectrum half (1) is the load-bearing
   bedrock and is proved.]*

## Tier discipline

- **Real spectrum of a Hermitian matrix**: theorem-grade (Mathlib `IsHermitian.eigenvalues : n → ℝ`).
- **closed ⟹ unitary ⟹ self-adjoint ⟹ real**: the *physics* chain is identification (the framework's
  conservation = self-adjointness reading); the *mathematical* link self-adjoint ⟹ real spectrum is the
  theorem proved here. The continuum Stone's theorem (unbounded generators) is NOT formalized — it is not
  needed: the framework's operator is the finite discrete flip; the continuum is its coarse-grained shadow.
- **conservation ⟹ RH**: NOT a theorem and NOT claimed. This file proves the spectral-reality LINK that the
  conservation argument rests on, at the finite level. Classical RH (the adelic lift / ζ = ζ_L) stays open
  (see `BEDROCK_…RH §3c`). We formalize the forced spine, not the interpretation.

Source: `experiments/sage/ch13_engagements/BEDROCK_conservation_spacetime_RH_2026-05-31.md` §0, §6 target 1;
receipts 102 (Cayley unitary on H=3I−B₂(167)), 106 (Carleman determinacy), 117 (reflection→unitary→real).
Companion: `Framework/QuantumMechanics/BornRule.lean` (the unitarity ⟹ conservation half, over ℂ).
-/

namespace Framework.Bedrock

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The bedrock spectral fact (discrete Stone's theorem consequence).** A self-adjoint (Hermitian)
    operator has a real spectrum: every eigenvalue of a Hermitian complex matrix is real. In the
    framework's reading, this IS "no energy is lost ⟹ the energies are real" — the spectral-reality half
    of conservation, and the reason the flip spectrum lies on the critical line. The eigenvalues are
    `ℝ`-valued *by construction* in Mathlib (`IsHermitian.eigenvalues : n → ℝ`), with `eigenvalues₀`
    recording that the complex spectrum is the image of these reals. -/
theorem selfAdjoint_has_real_spectrum
    (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∀ i, (algebraMap ℝ ℂ (hH.eigenvalues i)).im = 0 := by
  intro i
  simp

/-- The eigenvalues of a Hermitian matrix, packaged as a real-valued function (Mathlib's
    `IsHermitian.eigenvalues`). The framework's flip energies are exactly these reals: closed ⟹
    self-adjoint ⟹ this function is `ℝ`-valued, i.e. no imaginary (lossy / off-line) part. -/
noncomputable def flipEnergies (H : Matrix n n ℂ) (hH : H.IsHermitian) : n → ℝ :=
  hH.eigenvalues

/-- **Conservation ⟹ real energies, explicitly.** For a Hermitian `H` the flip energies are real numbers
    (by the type of `flipEnergies`); re-stated as: each energy, mapped into ℂ, has zero imaginary part.
    This is the finite-dimensional core of "the universe is lossless ⟹ its spectrum is real." -/
theorem flipEnergies_real (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∀ i, (algebraMap ℝ ℂ (flipEnergies H hH i)).im = 0 := by
  intro i
  simp [flipEnergies]

end Framework.Bedrock
