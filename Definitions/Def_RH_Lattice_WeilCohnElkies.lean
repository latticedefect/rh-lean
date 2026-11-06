-- GENERATED definitions from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.Kx, RH.Plans.Hammer.WeilCohnElkies.WeilMagic, RH.Plans.Hammer.WeilCohnElkies.WeilMagicD, RH.Plans.Hammer.WeilCohnElkies.WeilMagic2, RH.Plans.Hammer.WeilCohnElkies.poissonK, RH.Plans.Hammer.WeilCohnElkies.combRead, RH.Plans.Hammer.WeilCohnElkies.Ex, RH.Plans.Hammer.WeilCohnElkies.WeilMagicE, RH.Plans.Hammer.WeilCohnElkies.photonK, RH.Plans.Hammer.WeilCohnElkies.WeilMagicP, RH.Plans.Hammer.WeilCohnElkies.WeilMagicP.M, RH.Plans.Hammer.WeilCohnElkies.WeilMagicP.d, RH.Plans.Hammer.WeilCohnElkies.WeilMagicP.s, RH.Plans.Hammer.WeilCohnElkies.WeilMagicP.c, RH.Plans.Hammer.WeilCohnElkies.FullLevel
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The level-`x` Weil kernel: Weil's archimedean kernel minus the prime comb, as a function of the frequency. -/
noncomputable def Kx (x τ : ℝ) : ℝ :=
  archKernel τ - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n * Real.cos (τ * Real.log n)

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- **A Weil magic function at level `x`.** -/
structure WeilMagic (x : ℝ) where
  N : ℕ
  c : Fin N → ℝ
  t : Fin N → ℝ
  far : ∀ i, Real.log x < t i
  lift : ∀ τ, 0 < τ → 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * Kx x τ + ∑ i, c i * Real.cos (τ * t i)

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- **A Weil magic density at level `x`**: `η(τ) = ∫_{t > log x} ρ(t) cos(τ t) dt`, the form Viazovska's magic function
takes (a Laplace transform in the modular variable).  `meas` is the measurability of `η` (automatic for concrete `ρ`). -/
structure WeilMagicD (x : ℝ) where
  ρ : ℝ → ℝ
  int : IntegrableOn ρ (Set.Ioi (Real.log x))
  meas : AEStronglyMeasurable (fun τ => ∫ t in Set.Ioi (Real.log x), ρ t * Real.cos (τ * t))
    (volume.restrict (Set.Ioi 0))
  lift : ∀ τ, 0 < τ → 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * Kx x τ + ∫ t in Set.Ioi (Real.log x), ρ t * Real.cos (τ * t)

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- **A two-sided Weil magic certificate at level `x`**: orbit frequencies `s` at full strength inside the photon-free
weight (coefficients `d`, any sign) and frequencies `t` outside it (coefficients `c`), all beyond `log x`. -/
structure WeilMagic2 (x : ℝ) where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  farS : ∀ j, Real.log x < s j
  N : ℕ
  c : Fin N → ℝ
  t : Fin N → ℝ
  farT : ∀ i, Real.log x < t i
  lift : ∀ τ, 0 < τ → 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Kx x τ + ∑ j, d j * Real.cos (τ * s j))
    + ∑ i, c i * Real.cos (τ * t i)

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- The Poisson kernel. -/
noncomputable def poissonK (r θ : ℝ) : ℝ := (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- What the prime comb reads at `n`: `n^{−1/2} ∫ ĝ² cos(τ log n)`. -/
noncomputable def combRead (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  1 / Real.sqrt n * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log n)

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- **The Euler-completed level-`x` kernel**: the archimedean place plus each prime `p ≤ x` as its whole local factor,
`E_x(τ) = k(τ) + Σ_{p ≤ x} log p · (1 − P_{p^{−1/2}}(τ log p)) = 2 Re (Λ_x'/Λ_x)(½ + iτ)`. -/
noncomputable def Ex (x τ : ℝ) : ℝ :=
  archKernel τ + ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p))

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- **A Weil magic certificate on the Euler-completed kernel**: every prime `p ≤ x` enters as its whole local factor;
the remaining freedom is the frequencies beyond `log x`, inside (`d`) and outside (`c`) the photon-free weight. -/
structure WeilMagicE (x : ℝ) where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  farS : ∀ j, Real.log x < s j
  N : ℕ
  c : Fin N → ℝ
  t : Fin N → ℝ
  farT : ∀ i, Real.log x < t i
  lift : ∀ τ, 0 < τ → 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Ex x τ + ∑ j, d j * Real.cos (τ * s j))
    + ∑ i, c i * Real.cos (τ * t i)

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The photon kernel. -/
noncomputable def photonK (L τ : ℝ) : ℝ := ∫ t in Set.Icc (-L) L, Real.cosh (t / 2) * Real.cos (τ * t)

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- **A photon certificate on the Euler-completed kernel** (no Q-map): the pole's own profile `c · Π_{log x}` cancels the
primes' coherent mode, and the frequencies beyond `log x` (`d`) glue the rest. -/
structure WeilMagicP (x : ℝ) where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  farS : ∀ j, Real.log x < s j
  c : ℝ
  lift : ∀ τ, 0 < τ → 0 ≤ Ex x τ + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ

end

end RH.Hammer.WeilCohnElkies

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- Full Weil positivity at level `x`: every level-`x` window, pole included. -/
def FullLevel (x : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g

end

end RH.Hammer.WeilCohnElkies
