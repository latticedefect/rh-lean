-- GENERATED definitions from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.Ub, RH.ConnesVSQuad.convStar, RH.ConnesVSQuad.qPt, RH.ConnesVSQuad.psiDirac, RH.ConnesVSQuad.qDirac, RH.ConnesVSQuad.psiDiracComb, RH.ConnesVSQuad.qDensity, RH.ConnesVSQuad.psiDensity, RH.ConnesVSQuad.qFP, RH.ConnesVSQuad.psiFP, RH.ConnesVSQuad.levyW, RH.ConnesVSQuad.archPair, RH.ConnesVSQuad.qArch, RH.ConnesVSQuad.psiArch, RH.ConnesVSQuad.qForm, RH.ConnesVSQuad.phiV, RH.ConnesVSQuad.fV, RH.ConnesVSQuad.kC, RH.ConnesVSQuad.qWeil, RH.ConnesVSQuad.psiWeil, RH.ConnesVSQuad.lamWeil, RH.ConnesVSQuad.lamStar
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.SetNotation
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

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- The basis vector `U_n(x) = L^{-1/2} exp(2πinx/L)` on `[0, L]`, extended by zero to `ℝ`. -/
noncomputable def Ub (L : ℝ) (n : ℤ) : ℝ → ℂ :=
  Set.indicator (Set.Icc 0 L)
    (fun x => ((L ^ (-(1/2:ℝ)) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * x / L))

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- The convolution `(f* ∗ g)(y) = ∫ conj f(x − y) g(x) dx` over the whole line, with `f*(x) = conj f(−x)`. -/
noncomputable def convStar (f g : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x, star (f (x - y)) * g x

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- The point kernel `(U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`. -/
noncomputable def qPt (L y : ℝ) (m n : ℤ) : ℂ :=
  convStar (Ub L m) (Ub L n) y + convStar (Ub L m) (Ub L n) (-y)

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- `ψ_y(x) = (1/π) sin(2πx(1 − y/L))`, the function `ψ` of Proposition 4.1 for `D = δ_y`. -/
noncomputable def psiDirac (L y : ℝ) (x : ℝ) : ℝ := (1 / π) * Real.sin (2 * π * x * (1 - y / L))

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- The matrix `q_{mn} = Σ_{k∈s} w_k ((U_m* ∗ U_n)(y_k) + (U_m* ∗ U_n)(−y_k))` of the form `(7)` for
`D = Σ_{k∈s} w_k δ_{y_k}`. -/
noncomputable def qDirac {ι : Type*} (L : ℝ) (s : Finset ι) (w y : ι → ℝ) (m n : ℤ) : ℝ :=
  ∑ k ∈ s, w k * (qPt L (y k) m n).re

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- `ψ(x) = (1/π) Σ_{k∈s} w_k sin(2πx(1 − y_k/L))`, the function `ψ` of Proposition 4.1 for
`D = Σ_{k∈s} w_k δ_{y_k}`. -/
noncomputable def psiDiracComb {ι : Type*} (L : ℝ) (s : Finset ι) (w y : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, w k * psiDirac L (y k) x

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- The matrix `q_{mn} = ∫₀^L D(y) ((U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)) dy` of the form `(7)` for a density `D`. -/
noncomputable def qDensity (L : ℝ) (D : ℝ → ℝ) (m n : ℤ) : ℝ :=
  ∫ y in (0:ℝ)..L, D y * (qPt L y m n).re

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- `ψ(x) = (1/π) ∫₀^L sin(2πx(1 − y/L)) D(y) dy`, the function `ψ` of Proposition 4.1 for a density `D`. -/
noncomputable def psiDensity (L : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / π) * ∫ y in (0:ℝ)..L, Real.sin (2 * π * x * (1 - y / L)) * D y

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- The matrix of the finite-part distribution `FP_w(φ) = ∫₀ᴸ w(y)(φ(0) − φ(y)) dy` in the basis `U_n`:
`q_{mn} = ∫₀ᴸ w(y) (k_{mn}(0) − k_{mn}(y)) dy` with `k_{mn}(y) = (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`. -/
noncomputable def qFP (L : ℝ) (w : ℝ → ℝ) (m n : ℤ) : ℝ :=
  ∫ y in (0:ℝ)..L, w y * ((qPt L 0 m n).re - (qPt L y m n).re)

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- `ψ(x) = FP_w(y ↦ ψ_y(x)) = ∫₀ᴸ w(y)(ψ_0(x) − ψ_y(x)) dy`, the function `ψ` of Proposition 4.1 for `FP_w`. -/
noncomputable def psiFP (L : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..L, w y * (psiDirac L 0 x - psiDirac L y x)

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- The Lévy weight `w(u) = 2e^{−u/2}/(1 − e^{−2u})`, equal to `Σ_n 2e^{−(2n+½)u}` for `u > 0`. -/
noncomputable def levyW (u : ℝ) : ℝ := 2 * Real.exp (-u / 2) / (1 - Real.exp (-2 * u))

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- The archimedean pairing on `[0, L]`: `c_L φ(0) + ½ ∫₀ᴸ w(y)(φ(0) − φ(y)) dy`, `c_L = (k(0) + ∫_L^∞ w)/2`. -/
noncomputable def archPair (L : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi L, levyW u) / 2 * φ 0
    + (1 / 2) * ∫ y in (0:ℝ)..L, levyW y * (φ 0 - φ y)

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- The matrix of the archimedean pairing in the basis `U_n`: `q_{mn} = archPair L k_{mn}` with
`k_{mn}(y) = (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`. -/
noncomputable def qArch (L : ℝ) (m n : ℤ) : ℝ := archPair L (fun y => (qPt L y m n).re)

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- `ψ(x) = archPair L (y ↦ ψ_y(x))`, the function `ψ` of Proposition 4.1 for the archimedean pairing. -/
noncomputable def psiArch (L : ℝ) (x : ℝ) : ℝ := archPair L (fun y => psiDirac L y x)

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- The quadratic form `Σ_{i,j} v_i v_j q_{ij}` of a kernel `q` on a vector `v` on `{-N, …, N}`. -/
noncomputable def qForm {N : ℕ} (q : ℤ → ℤ → ℝ) (v : RH.ConnesVS.Idx N → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * q i.1 j.1

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- `Φ(y) = Σ_{m,n} v_m v_n k_{mn}(y)`: the point kernel paired with `v ⊗ v`. -/
noncomputable def phiV (L : ℝ) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) (y : ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * (qPt L y i.1 j.1).re

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- `f = Σ_k v_k U_k`. -/
noncomputable def fV (L : ℝ) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) (x : ℝ) : ℂ :=
  ∑ i, (v i : ℂ) * Ub L i.1 x

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- The point kernel on `[0, L]` in closed form, continuous in `y`. -/
noncomputable def kC (L y : ℝ) (m n : ℤ) : ℝ :=
  if m = n then 2 * (1 - y / L) * Real.cos (2 * π * n * (1 - y / L))
  else (psiDirac L y m - psiDirac L y n) / ((m : ℝ) - n)

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- The Weil matrix at level `x`: the archimedean pairing plus the pole density plus the prime comb, `L = log x`. -/
noncomputable def qWeil (x : ℝ) (m n : ℤ) : ℝ :=
  qArch (Real.log x) m n +
    (qDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) m n +
      qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k) m n)

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- `ψ` of Proposition 4.1 for the Weil kernel at level `x`. -/
noncomputable def psiWeil (x t : ℝ) : ℝ :=
  psiArch (Real.log x) t +
    (psiDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) t +
      psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k) t)

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- The explicit lower bound `λ₀(x) = 2c_L − 8 sinh(L/2) − 2 S_x` with `L = log x`,
`c_L = (k(0) + ∫_L^∞ w)/2` and `S_x = Σ_{n ≤ x} Λ(n) n^{−1/2}`. -/
noncomputable def lamWeil (x : ℝ) : ℝ :=
  (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi (Real.log x), levyW u) - 8 * Real.sinh (Real.log x / 2)
    - 2 * RH.Thesis.LevyEnergy.combMass x

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- `λ*(x) = inf { v·Q_N v : N, v·v = 1 }`, the bottom of the Rayleigh quotients of the truncations of `qWeil x`. -/
noncomputable def lamStar (x : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (N : ℕ) (v : RH.ConnesVS.Idx N → ℝ), v ⬝ᵥ v = 1 ∧
    r = v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v}

end

end RH.ConnesVSQuad
