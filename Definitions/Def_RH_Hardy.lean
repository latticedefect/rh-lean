-- GENERATED definitions from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.theta4, RH.Plans.Hardy.edgePt, RH.Plans.Hardy.PhiC, RH.Plans.Hardy.PhiStrip, RH.Plans.Hardy.PhiHat, RH.Plans.Hardy.Bx
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real

noncomputable def theta4 (δ : ℝ) : ℂ := jacobiTheta₂ (1 / 2) (I * δ)

end

end RH.Hardy

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- The point where Φ's θ-series sits at `w = iy`, shifted to the cusp `0`: `σ(y) = 1 + i e^{2iy}`. -/
noncomputable def edgePt (y : ℝ) : ℂ := ((1 - Real.sin (2 * y) : ℝ) : ℂ) + I * ((Real.cos (2 * y) : ℝ) : ℂ)

end

end RH.Hardy

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- **Pólya's kernel continued off the real line**: `Φ(w) = −e^{9w/2} θ''(0, i e^{2w}) + (3i/2) e^{5w/2} θ'(0, i e^{2w})`. -/
noncomputable def PhiC (w : ℂ) : ℂ :=
  -cexp (9 * w / 2) * iteratedDeriv 2 (jacobiTheta₂ 0) (I * cexp (2 * w))
    + 3 * I / 2 * cexp (5 * w / 2) * iteratedDeriv 1 (jacobiTheta₂ 0) (I * cexp (2 * w))

end

end RH.Hardy

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

/-- Φ's strip `|Im w| < π/4`. -/
def PhiStrip : Set ℂ := {w | |w.im| < π / 4}

end

end RH.Hardy

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

/-- The Fourier transform of Pólya's kernel along the real line. -/
noncomputable def PhiHat (ξ : ℝ) : ℂ := 𝓕 (fun u : ℝ => PhiC u) ξ

end

end RH.Hardy

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

open RH.Thesis.Polya in
/-- `Φ̂` as a real function: `B(ξ) = ∫ Φ(u) cos(2πξu) du = ½ Ξ(2πξ)`. -/
noncomputable def Bx (ξ : ℝ) : ℝ := ∫ u : ℝ, Phi u * Real.cos (2 * π * ξ * u)

end

end RH.Hardy
