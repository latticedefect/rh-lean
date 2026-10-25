import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.ThetaTransform
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.ThetaEquality
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.MinShell

/-!
# `ThetaEngine` — the theta functional equation and the rootless crown, imported

The C9+C7 findings, wired: the package's theta S-transformation is proved
for ANY full-rank lattice (no unimodularity — the general Poisson
identity), and the Niemeier rootless classification forces the theta
series of an even unimodular rootless rank-24 lattice to BE the Leech
theta (the weight-12 one-dimensional moduli-space move — the same
Δ-elimination our clip/moduli arguments use). Wrappers + ONE new
composition (`thetaSeries_self_transform_of_selfdual`: substitute
self-duality and covolume 1 into the imported transform — glue only).
Fillers adjust name resolution only, reported verbatim; the rank-4 port
lives in `YMClay/Rank4Theta.lean` (in flight) and this module does not
duplicate it.
-/

namespace ClassicalRH.Confluence.ThetaEngine

noncomputable section

open SpherePacking MeasureTheory
open SpherePacking.Dim24.Uniqueness.RigidityClassify
open SpherePacking.Dim24.Uniqueness.RigidityClassify.NiemeierRootless

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- **The theta S-transformation, general lattice** (package
`thetaSeries_transform_S` — Poisson summation, NO unimodularity):
`Θ_L(−1/τ) = (1/covol L)·(τ/i)¹²·Θ_{L*}(τ)`. -/
theorem theta_transform_S (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L]
    [IsZLattice ℝ L] {τ : ℂ} (hτ : 0 < τ.im) :
    thetaSeries L (-1 / τ) =
      (1 / ZLattice.covolume L volume) * (τ / Complex.I) ^ (12 : ℂ) *
        thetaSeries (DualLattice L) τ := by
  exact thetaSeries_transform_S L hτ

/-- **Periodicity from evenness** (package `thetaSeries_add_one_of_even`):
`Θ_L(τ + 1) = Θ_L(τ)` for even lattices. -/
theorem theta_periodicity (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L]
    [IsZLattice ℝ L] (hEven : Dim24.EvenNormSq L) {τ : ℂ} :
    thetaSeries L (τ + 1) = thetaSeries L τ := by
  exact thetaSeries_add_one_of_even L hEven

/-- **The self-transformation for a self-dual unimodular lattice** — NEW
COMPOSITION (glue over two imports): if `DualLattice L = L` and
`covol L = 1` then `Θ_L(−1/τ) = (τ/i)¹²·Θ_L(τ)` — the classical modular
transformation, assembled from `theta_transform_S` by substitution. -/
theorem thetaSeries_self_transform_of_selfdual (L : Submodule ℤ ℝ²⁴)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hdual : DualLattice L = L)
    (hcov : ZLattice.covolume L volume = 1)
    {τ : ℂ} (hτ : 0 < τ.im) :
    thetaSeries L (-1 / τ) =
      (τ / Complex.I) ^ (12 : ℂ) * thetaSeries L τ := by
  have hS := theta_transform_S (L := L) hτ
  simpa [hcov, hdual, one_div, mul_assoc, mul_left_comm, mul_comm] using hS

/-- **The rootless crown** (package
`thetaSeriesUHP_eq_leech_of_even_unimodular_rootless`): an even
unimodular rootless rank-24 lattice has THE Leech theta series — the
weight-12 one-dimensional moduli space forces it (the Δ-elimination
move, kernel-checked). -/
theorem rootless_theta_is_leech (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L]
    [IsZLattice ℝ L] (hEven : Dim24.EvenNormSq L)
    (hUnimod : Dim24.Unimodular L) (hRootless : Dim24.Rootless L) :
    ∀ z : UpperHalfPlane,
      thetaSeriesUHP L z = thetaSeriesUHP Dim24.LeechLattice z := by
  exact thetaSeriesUHP_eq_leech_of_even_unimodular_rootless L hEven hUnimod hRootless

/-- **The forced shell count** (package
`minShell_ncard_eq_196560_of_even_unimodular_rootless`): the minimal
shell of an even unimodular rootless rank-24 lattice has exactly 196560
points — the kissing number forced by the moduli space. -/
theorem rootless_kissing_forced (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L]
    [IsZLattice ℝ L] (hEven : Dim24.EvenNormSq L)
    (hUnimod : Dim24.Unimodular L) (hRootless : Dim24.Rootless L) :
    Set.ncard (minShell L) = 196560 := by
  exact minShell_ncard_eq_196560_of_even_unimodular_rootless L hEven hUnimod hRootless

end

end ClassicalRH.Confluence.ThetaEngine
