-- GENERATED definitions from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.imageSum, RH.Plans.GoldenDigamma.goldE8, RH.Plans.GoldenDigamma.gR, RH.Plans.GoldenDigamma.resA, RH.Plans.GoldenDigamma.resB, RH.Plans.GoldenDigamma.resolvent, RH.Plans.GoldenDigamma.zeta5, RH.Plans.GoldenDigamma.period1, RH.Plans.GoldenDigamma.period2, RH.Plans.GoldenDigamma.ellipticKernel, RH.Plans.GoldenDigamma.gaussMain, RH.Plans.GoldenDigamma.gaussLogSum, RH.Plans.GoldenDigamma.GaussDigamma
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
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

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

noncomputable def imageSum (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n, Real.cosh (x/2) / (Real.cosh x - Real.cos (2*π*k/n))

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

open Matrix in
/-- The golden matrix `C⁶ + C²⁴` of `E8Fold` (verbatim). -/
def goldE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, 1, -1, 0, 0; 0, -1, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, -1, 0;
  0, 0, 0, 0, 1, 0, 0, -1; 0, -1, 0, 1, 0, 0, 0, 0; -1, -1, 0, 1, 1, -1, 0, 0; 0, -1, -1, 1, 1, 0, -1, 0;
  0, -1, 0, 0, 1, 0, 0, -1]

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

open Matrix in
/-- `goldE8` over `ℝ`. -/
noncomputable def gR : Matrix (Fin 8) (Fin 8) ℝ := (Int.castRingHom ℝ).mapMatrix goldE8

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- The resolvent coefficients: `(c - G/2)⁻¹ = a + bG` on any `G` with `G² = 1 - G`. -/
noncomputable def resA (c : ℝ) : ℝ := (2 * c + 1) / (2 * (c ^ 2 + c / 2 - 1 / 4))

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

noncomputable def resB (c : ℝ) : ℝ := 1 / (2 * (c ^ 2 + c / 2 - 1 / 4))

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- The explicit resolvent of `G / 2` at `c`. -/
noncomputable def resolvent (c : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  resA c • (1 : Matrix (Fin 8) (Fin 8) ℝ) + resB c • gR

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- `ζ₅ = exp (2πi/5)`. -/
noncomputable def zeta5 : ℂ := Complex.exp (2 * π * Complex.I / (5 : ℕ))

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- The first Gauss period `ζ + ζ⁴ = ζ + ζ⁻¹`. -/
noncomputable def period1 : ℂ := zeta5 + zeta5 ^ 4

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- The second Gauss period `ζ² + ζ³ = ζ² + ζ⁻²`. -/
noncomputable def period2 : ℂ := zeta5 ^ 2 + zeta5 ^ 3

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

noncomputable def ellipticKernel (n : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ioo 0 n, Real.cosh ((π - 2 * π * k / n) * r) / (2 * n * Real.sin (π * k / n))) / Real.cosh (π * r)

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- The `-γ - log (2q) - (π/2) cot (πp/q)` part of Gauss's formula. -/
noncomputable def gaussMain (q p : ℕ) : ℝ :=
  -Real.eulerMascheroniConstant - Real.log (2 * q) - (π / 2) * (Real.cos (π * p / q) / Real.sin (π * p / q))

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- The `log sin` part: `2 Σ_{k=1}^{⌊(q-1)/2⌋} cos(2πkp/q) log sin(πk/q)`. -/
noncomputable def gaussLogSum (q p : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 ((q - 1) / 2), Real.cos (2 * π * k * p / q) * Real.log (Real.sin (π * k / q))

end

end RH.GoldenDigamma

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- Gauss's digamma theorem at `p/q`, as a named statement (not proved here, not in Mathlib). -/
def GaussDigamma (q p : ℕ) : Prop :=
  Complex.digamma ((p : ℂ) / (q : ℂ)) = ((gaussMain q p + gaussLogSum q p : ℝ) : ℂ)

end

end RH.GoldenDigamma
