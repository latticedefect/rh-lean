-- GENERATED definitions from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.chi3, RH.EisChain.archKernelChi3, RH.EisChain.primeCombChi3, RH.EisChain.weilFormChi3, RH.EisChain.weilFormE, RH.EisChain.PFLevelE, RH.EisChain.GapE, RH.EisChain.WeilCriterionE
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_LPMargin
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `χ₋₃`, the Kronecker symbol `(−3/n)`, as a real function on `ℕ`: `1` for `n ≡ 1`, `−1` for `n ≡ 2`, `0` for `n ≡ 0 mod 3`. -/
noncomputable def chi3 (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

end

end RH.EisChain

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `k_χ(τ) = Re ψ(¾ + iτ/2) + log 3 − log π`, the archimedean kernel of `L(s, χ₋₃)` (odd, conductor 3): the repo's odd-sector
kernel `RH.LPMargin.archOdd` plus the conductor term `log 3`. -/
noncomputable def archKernelChi3 (τ : ℝ) : ℝ := RH.LPMargin.archOdd τ + Real.log 3

end

end RH.EisChain

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The twisted prime comb `Σ_{n≤x} Λ(n) χ₋₃(n) n^{−1/2} A_g(log n)`. -/
noncomputable def primeCombChi3 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * chi3 n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

end

end RH.EisChain

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The Weil form of `L(s, χ₋₃)` at level `x` (no pole term). -/
noncomputable def weilFormChi3 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi3 τ) - 2 * primeCombChi3 x g

end

end RH.EisChain

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The Weil form of `ζ_{ℚ(√−3)} = ζ · L(·, χ₋₃)` at level `x`. -/
noncomputable def weilFormE (x : ℝ) (g : ℝ → ℝ) : ℝ := weilForm x g + weilFormChi3 x g

end

end RH.EisChain

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- Photon-free positivity of the `ℚ(√−3)` form at one level. -/
def PFLevelE (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilFormE x g

end

end RH.EisChain

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- A gap `λ` for the `ℚ(√−3)` form at level `x`: `λ ‖g‖² ≤ weilFormE x g` on pole-free windows. -/
def GapE (x lam : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → lam * ∫ w, g w ^ 2 ≤ weilFormE x g

end

end RH.EisChain

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- **The Weil criterion for `ζ_{ℚ(√−3)}` on `ζ`'s zeros**: an off-line zero `ρ` of `ξ` gives a pole-free window `G` at some
level `x > 1` with `weilFormE x G < 0`. For `ζ`'s own form this is the `RH.Thesis.PhotonFree.exists_photonFree_window_neg`;
for `ζ_{ℚ(√−3)}` it is the explicit formula of `L(·, χ₋₃)`'s consequence, stated as the route's hypothesis. -/
def WeilCriterionE : Prop :=
  ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, IsWindow x G ∧ poleMoment G = 0 ∧ weilFormE x G < 0

end

end RH.EisChain
