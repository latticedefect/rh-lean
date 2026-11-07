-- GENERATED definitions from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.WeilRR, RH.RiemannRochAttack.photonFreePart, RH.RiemannRochAttack.WeilRRQ, RH.RiemannRochAttack.WeilRRQ.Eff, RH.RiemannRochAttack.PFAt, RH.RiemannRochAttack.h0W, RH.RiemannRochAttack.h2W, RH.RiemannRochAttack.h1W, RH.RiemannRochAttack.chiW, RH.RiemannRochAttack.EffNonneg, RH.RiemannRochAttack.EffAuto, RH.RiemannRochAttack.thetaR, RH.RiemannRochAttack.h0Ar
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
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
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Vendor.Nov01.Polya

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- A **Riemann–Roch effectivity for the Weil form** at support `x` (verbatim). -/
structure WeilRR (x : ℝ) where
  Eff : (ℝ → ℝ) → Prop
  eff_pole : ∀ g, IsWindow x g → Eff g → 0 < poleMoment g
  rr : ∀ g, IsWindow x g → 0 < -(weilForm x g) → Eff g ∨ Eff (fun w => -g w)

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- `Q_x(g) = W_x(g) − 2M₀(g)²`: the arch-plus-prime part, the function-level `A₀` of `hodge/Hodge.lean` §2
(`gram` of `RH.ConnectWeil`). -/
noncomputable def photonFreePart (x : ℝ) (g : ℝ → ℝ) : ℝ := weilForm x g - 2 * poleMoment g ^ 2

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- Riemann–Roch effectivity with the Hodge-correct form `B = −Q`. -/
structure WeilRRQ (x : ℝ) where
  Eff : (ℝ → ℝ) → Prop
  eff_pole : ∀ g, IsWindow x g → Eff g → 0 < poleMoment g
  rr : ∀ g, IsWindow x g → 0 < -(photonFreePart x g) → Eff g ∨ Eff (fun w => -g w)

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- Photon-free positivity at one support. -/
def PFAt (x : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- `h⁰` of a window: the square of its pairing with the pole at `s = 1`. -/
noncomputable def h0W (g : ℝ → ℝ) : ℝ := (∫ w, g w * Real.exp (-w / 2)) ^ 2

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- `h²` of a window: the square of its pairing with the pole at `s = 0`. -/
noncomputable def h2W (g : ℝ → ℝ) : ℝ := (∫ w, g w * Real.exp (w / 2)) ^ 2

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- `h¹` of a window: the zero side of the explicit formula, `W_x(g)`. -/
noncomputable def h1W (x : ℝ) (g : ℝ → ℝ) : ℝ := weilForm x g

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- `χ` of a window: `−Q_x(g) = B(g, g)`. -/
noncomputable def chiW (x : ℝ) (g : ℝ → ℝ) : ℝ := -photonFreePart x g

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- Effective = nonnegative and nonzero (the analogue of an effective divisor). -/
def EffNonneg (g : ℝ → ℝ) : Prop := (∀ w, 0 ≤ g w) ∧ ∃ w, g w ≠ 0

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- Effective = autocorrelation of an even, continuous, compactly supported `h` with nonzero pole pairing
(the positive-definite / Lee–Yang-type class). -/
def EffAuto (g : ℝ → ℝ) : Prop :=
  ∃ (h : ℝ → ℝ) (a : ℝ), Continuous h ∧ (∀ t, a < |t| → h t = 0) ∧ (∀ t, h (-t) = h t) ∧
    g = autocorr h ∧ (∫ t, h t * Real.exp (-t / 2)) ≠ 0

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

open RH.Thesis.Polya.HZero in
/-- `θ(t) = Σ_{n ∈ ℤ} e^{−π n² t} = 1 + 2ψ(t)`. -/
noncomputable def thetaR (t : ℝ) : ℝ := 1 + 2 * psi t

end

end RH.RiemannRochAttack

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- `h⁰` of the Arakelov divisor of degree `d` on `Spec ℤ`. -/
noncomputable def h0Ar (d : ℝ) : ℝ := Real.log (thetaR (Real.exp (-2 * d)))

end

end RH.RiemannRochAttack
