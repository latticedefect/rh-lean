-- GENERATED definitions from intake/raw/plans_2026-11-02/band_hM/BandHM.lean@7231fb1f (whole file; commit 7231fb1f, the band base hM reduction) :: RH.BandHM.x₀, RH.BandHM.a₀, RH.BandHM.T₀, RH.BandHM.lam, RH.BandHM.dirichletKernel, RH.BandHM.collapsedMultiplier, RH.BandHM.combMass, RH.BandHM.farFloor, RH.BandHM.gramE, RH.BandHM.monoCosh, RH.BandHM.monoCos, RH.BandHM.blockF, RH.BandHM.blockE, RH.BandHM.HM, RH.BandHM.pol
-- (intake copy intake/raw/plans_2026-11-02/band_hM/BandHM.lean; laid out at the pin as module Plans.Nov02.BandHM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- the level `x₀ = 2.99` -/
noncomputable def x₀ : ℝ := 299 / 100

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- the half-width `a = log x₀ / 2` (thesis `halfWidth`) -/
noncomputable def a₀ : ℝ := Real.log x₀ / 2

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- the cutoff `T₀ = 45` -/
noncomputable def T₀ : ℝ := 45

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- the certified floor `λ = 2437/10¹¹` (`2.437×10⁻⁸`) -/
noncomputable def lam : ℝ := 2437 / 10 ^ 11

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- thesis `Collapse.dirichletKernel`, verbatim. -/
noncomputable def dirichletKernel (x τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.cos (τ * Real.log n)
      else 0)

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- thesis `Collapse.collapsedMultiplier`: `m_x = k − 2·D_x`. -/
noncomputable def collapsedMultiplier (x τ : ℝ) : ℝ := archKernel τ - 2 * dirichletKernel x τ

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- thesis `StabilityBand.combMass`, verbatim. -/
noncomputable def combMass (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2) else 0)

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- thesis `StabilityBand.farFloor`: `μ = k(T) − 2·combMass x`. -/
noncomputable def farFloor (x T : ℝ) : ℝ := archKernel T - 2 * combMass x

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- `G_{jk}`-integrand family: `∫_{[-a,a]} w^{2j} w^{2k}` (thesis `gram_eq_integral`). -/
noncomputable def gramE (a : ℝ) (j k : ℕ) : ℝ := ∫ w in Set.Icc (-a) a, w ^ (2 * j) * w ^ (2 * k)

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- thesis `monoCosh`: `M₀(w^{2j}) = ∫_{[-a,a]} w^{2j} cosh(w/2)`. -/
noncomputable def monoCosh (a : ℝ) (j : ℕ) : ℝ := ∫ w in Set.Icc (-a) a, w ^ (2 * j) * Real.cosh (w / 2)

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- thesis `monoCos`: `ĉ_j(τ) = ∫_{[-a,a]} w^{2j} cos(τw)`. -/
noncomputable def monoCos (a : ℝ) (j : ℕ) (τ : ℝ) : ℝ := ∫ w in Set.Icc (-a) a, w ^ (2 * j) * Real.cos (τ * w)

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- The pencil entry with an arbitrary multiplier `f` in place of `m − μ` (thesis `blockMat_eq`). -/
noncomputable def blockF (μ : ℝ) (f : ℝ → ℝ) (T a : ℝ) (j k : ℕ) : ℝ :=
  2 * monoCosh a j * monoCosh a k + μ * gramE a j k
    + (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T, monoCos a j τ * monoCos a k τ * f τ

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- The thesis's `blockMat x T a J j k` (`MatrixBlock.blockMat_eq`). -/
noncomputable def blockE (x T a : ℝ) (j k : ℕ) : ℝ :=
  blockF (farFloor x T) (fun τ => collapsedMultiplier x τ - farFloor x T) T a j k

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis

/-- **`hM`**: the 45×45 pencil `lam · G ≤ M` at `(x₀, T₀, a₀) = (2.99, 45, log 2.99 / 2)`. -/
def HM : Prop :=
  ∀ c : Fin 45 → ℝ,
    lam * (∑ j, ∑ k, c j * c k * gramE a₀ j k) ≤ ∑ j, ∑ k, c j * c k * blockE x₀ T₀ a₀ j k

end

end RH.BandHM

namespace RH.BandHM

section
open MeasureTheory
open RH.Thesis
variable {n : ℕ}

/-- `p(w) = ∑ⱼ cⱼ w^{2j}`, the even polynomial with coefficient vector `c`. -/
noncomputable def pol (c : Fin n → ℝ) (w : ℝ) : ℝ := ∑ j, c j * w ^ (2 * (j : ℕ))

end

end RH.BandHM
