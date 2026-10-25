import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.ThetaAnalytic
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.ThetaSeries
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.MinShell
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.LeechMinShellSpan
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.ThetaMF
import SpherePacking.Dim24.LeechLattice.Defs

/-!
# `NiemeierBackbone` — the rootless classification's remaining spine, imported

Completes `ThetaEngine`'s crown pieces with the coefficient/span/weight
machinery (wave-3 dossier, statements verbatim): the theta coefficients'
first values, the forced kissing coefficient, the Leech minimal shell's
ℤ-span, and the weight-12 modularity — thesis Ch 3's backbone (Niemeier,
Leech, the moduli-space forcing) as kernel imports. Wrappers only; fillers
adjust name resolution only, reported verbatim.
-/

namespace ClassicalRH.Confluence.NiemeierBackbone

noncomputable section

open SpherePacking
open SpherePacking.Dim24.Uniqueness.RigidityClassify
open SpherePacking.Dim24.Uniqueness.RigidityClassify.NiemeierRootless

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- **Summability of the theta terms** on the upper half-plane (package
`summable_thetaTerm`). -/
theorem theta_summable (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L]
    [IsZLattice ℝ L] {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun z : L => thetaTerm L τ z :=
  summable_thetaTerm L hτ

/-- **The zeroth coefficient is 1** (package `thetaCoeff_zero`): only the
zero vector has norm 0. -/
theorem theta_coeff_zero (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] :
    thetaCoeff L 0 = 1 :=
  thetaCoeff_zero L

/-- **Rootless kills the first coefficient** (package
`thetaCoeff_one_eq_zero_of_rootless`). -/
theorem theta_coeff_one_rootless (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L]
    (hRootless : Dim24.Rootless L) :
    thetaCoeff L 1 = 0 :=
  thetaCoeff_one_eq_zero_of_rootless L hRootless

/-- **The forced second coefficient** (package
`thetaCoeff_two_eq_196560_of_even_unimodular_rootless`): the weight-12
moduli space forces q²'s coefficient to the Leech kissing number. -/
theorem theta_coeff_two_forced (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L]
    [IsZLattice ℝ L] (hEven : Dim24.EvenNormSq L)
    (hUnimod : Dim24.Unimodular L) (hRootless : Dim24.Rootless L) :
    thetaCoeff L 2 = 196560 :=
  thetaCoeff_two_eq_196560_of_even_unimodular_rootless L hEven hUnimod hRootless

/-- **The Leech minimal shell ℤ-spans the lattice** (package
`spanZ_minShell_eq_leechLattice`) — the local-to-global lift's spanning
input. -/
theorem leech_minShell_spans :
    Submodule.span ℤ (minShell Dim24.LeechLattice : Set ℝ²⁴) =
      Dim24.LeechLattice :=
  spanZ_minShell_eq_leechLattice

/-- **Weight-12 modularity** (package `thetaSeries_is_modularForm_weight12`):
the theta series of an even unimodular rank-24 lattice is a weight-12
level-1 modular form — the rigid moduli space the Δ-elimination runs in. -/
theorem theta_is_weight12_form (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L]
    [IsZLattice ℝ L] (hEven : Dim24.EvenNormSq L)
    (hUnimod : Dim24.Unimodular L) :
    ∃ f : ModularForm (CongruenceSubgroup.Gamma 1) (12 : ℤ),
      ∀ z : UpperHalfPlane, f z = thetaSeriesUHP L z :=
  thetaSeries_is_modularForm_weight12 L hEven hUnimod

end

end ClassicalRH.Confluence.NiemeierBackbone
