-- GENERATED definitions from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.GapK, RH.QiChain.K3Step, RH.QiChain.WeilCriterionK
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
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

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- A gap `λ` for the `ℚ(i)` form at level `x`: `λ ‖g‖² ≤ weilFormK x g` on pole-free windows. -/
def GapK (x lam : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → lam * ∫ w, g w ^ 2 ≤ weilFormK x g

end

end RH.QiChain

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- K3 at step `n` with gap `λ` (gap absorption): every pole-free window `g` at level `n + 1` has a pole-free window `h`
at level `n` with `weilFormK n h − λ ‖h‖² ≤ weilFormK (n + 1) g`. -/
def K3Step (n lam : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow (n + 1) g → poleMoment g = 0 →
    ∃ h : ℝ → ℝ, IsWindow n h ∧ poleMoment h = 0 ∧ weilFormK n h - lam * ∫ w, h w ^ 2 ≤ weilFormK (n + 1) g

end

end RH.QiChain

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **The Weil criterion for `ζ_{ℚ(i)}` on `ζ`'s zeros**: an off-line zero `ρ` of `ξ` gives a pole-free window `G` at some
level `x > 1` with `weilFormK x G < 0`. For `ζ`'s own form this is the 
`RH.Thesis.PhotonFree.exists_photonFree_window_neg`; for `ζ_{ℚ(i)}` it follows from the explicit formula of `L(·, χ₋₄)`. -/
def WeilCriterionK : Prop :=
  ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, IsWindow x G ∧ poleMoment G = 0 ∧ weilFormK x G < 0

end

end RH.QiChain
