import SpherePacking.Dim8.MagicFunction.g.Basic
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.SignConditions
import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.FourierPermutations
import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.FourierPermutations
import SpherePacking.Dim24.MagicFunction.F.SpecialValues
import SpherePacking.CohnElkies.PoissonSummationGeneral

/-!
# `PackingCell` — the sign-uncertainty cell, native to the RH tree

The RH-tree twin of `YMClay/PackingUncertainty.lean` (which stays; the two
LINK — additive architecture). The math.inc package is fully built in this
tree (829 oleans), so the Confluence chain imports the packing floor
directly: the Fourier eigenfunction sectors, the uncertainty cell's two
walls, the self-dual saturation value, and the generic Poisson engine at
the framework's own ranks. Ledger: the A1 findings + "THE E₈-FIRST WIRING
PROGRAM" policy entry (2026-07-02).

Dictionary (identification-grade, receipts on the spectral side):
packing cell at the lattice radius ⟷ the one-cell law 2WT ∈ [0.72, 1.16]
(98); Kulikov saturation ⟷ the counting formula (115-R); eigenfunctions
by construction ⟷ W = ‖Tg‖² (CloseTarget); the ±1 sectors ⟷ the
annihilator's −i sector (118). Statements are wrappers over package
theorems; fillers adjust name resolution only, reported verbatim.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/PackingCell.lean`, ported
2026-07-03, statements unchanged (`SpherePacking.*` imports point at the
identical vendored corpus present in both trees).
-/

namespace RiemannHypothesis.PackingCell

noncomputable section

open SpherePacking MagicFunction
open scoped RealInnerProductSpace FourierTransform

/-- **The even sector: `𝓕a = a`** (package `eig_a` — Fourier permutes the
six contour legs; the symmetric assembly is fixed). -/
theorem sector_plus :
    FourierTransform.fourierCLE ℂ (SchwartzMap (EuclideanSpace ℝ (Fin 8)) ℂ)
      FourierEigenfunctions.a = FourierEigenfunctions.a :=
  MagicFunction.a.Fourier.eig_a

/-- **The odd sector: `𝓕b = −b`** (package `eig_b`). -/
theorem sector_minus :
    FourierTransform.fourierCLE ℂ (SchwartzMap (EuclideanSpace ℝ (Fin 8)) ℂ)
      FourierEigenfunctions.b = -FourierEigenfunctions.b :=
  MagicFunction.b.Fourier.eig_b

/-- **The cell's spatial wall**: `g ≤ 0` beyond `‖x‖² = 2` (the E₈
radius). -/
theorem cell_spatial_wall (x : EuclideanSpace ℝ (Fin 8)) (hx : 2 ≤ ‖x‖ ^ 2) :
    (g x).re ≤ 0 :=
  MagicFunction.g.CohnElkies.g_nonpos_of_norm_sq_ge_two x hx

/-- **The cell's spectral wall**: `𝓕g ≥ 0` everywhere — with the spatial
wall, the sharp sign-uncertainty pair. -/
theorem cell_spectral_wall :
    ∀ x : EuclideanSpace ℝ (Fin 8),
      (FourierTransform.fourierCLE ℂ
        (SchwartzMap (EuclideanSpace ℝ (Fin 8)) ℂ) g x).re ≥ 0 :=
  MagicFunction.g.CohnElkies.fourier_g_nonneg

/-- **One cell, exactly**: `g(0) = 1`. -/
theorem cell_normalization : g 0 = 1 :=
  g_zero

/-- **The saturation is self-dual** (d24): `f(√2) = f̂(√2) = 1/156 =
1/(Z_A·N₊)` — the function equals its own transform at the cell
boundary. -/
theorem cell_saturation_self_dual :
    Dim24.fRadial (Real.sqrt 2) = ((1 : ℂ) / 156) ∧
      Dim24.fhatRadial (Real.sqrt 2) = ((1 : ℂ) / 156) :=
  ⟨Dim24.fRadial_sqrtTwo, Dim24.fhatRadial_sqrtTwo⟩

/-- **The Poisson engine at rank 2** (the Rank2Shell world — A₂, ℤ²),
instantiated from the package's generic theorem: the summation formula
the pair L-function receipts (110/112) live over. -/
theorem poisson_rank2 (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (∑' ℓ : L, f (v + (ℓ : EuclideanSpace ℝ (Fin 2)))) =
      (1 / ZLattice.covolume L) *
        ∑' m : SchwartzMap.dualLattice (d := 2) L,
          (𝓕 (fun x : EuclideanSpace ℝ (Fin 2) => f x) m) *
            Complex.exp (2 * Real.pi * Complex.I *
              ⟪v, (m : EuclideanSpace ℝ (Fin 2))⟫_[ℝ]) :=
  SchwartzMap.poissonSummation_lattice (d := 2) L f v

end

end RiemannHypothesis.PackingCell
