-- GENERATED definitions from intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean@d6deb9be (whole file; commit d6deb9be, the lattice ladder as one chain: rh_iff_e8Lines, rh_iff_d4Lines, d2Lines_iff) :: RH.DimensionCollapse.E8Lines, RH.DimensionCollapse.D4Lines, RH.DimensionCollapse.D2Lines, RH.DimensionCollapse.GRHchi4
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean; laid out at the pin as module Plans.Nov05.DimensionCollapse = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_DLadderFour
import Definitions.Def_RH_DLadderLow
import Definitions.Def_RH_E8Absorption
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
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

namespace RH.DimensionCollapse

section
open RH.DLadder

/-- `D = 8`: every zero of the `E₈` spectrum in the strip sits on `Re s = 1` or `Re s = 7`. -/
def E8Lines : Prop := ∀ s : ℂ, 0 < s.re → s.re < 8 → s ≠ 2 →
  mellin (fun u => ((RH.E8Absorption.P8reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 7

end

end RH.DimensionCollapse

namespace RH.DimensionCollapse

section
open RH.DLadder

/-- `D = 4`: every zero of the `ℤ⁴` spectrum off the family `4^{1−s/2} = 1` sits on `Re s = 1` or `Re s = 3`. -/
def D4Lines : Prop := ∀ s : ℂ, 0 < s.re → s.re < 4 → s ≠ 2 → (4 : ℂ) ^ (1 - s / 2) ≠ 1 →
  mellin (fun u => ((RH.DLadder.Four.P4reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 3

end

end RH.DimensionCollapse

namespace RH.DimensionCollapse

section
open RH.DLadder

/-- `D = 2`: the two copies merged, every zero of the `ℤ²` spectrum on the centre line `Re s = 1`. -/
def D2Lines : Prop := ∀ s : ℂ, 0 < s.re → s.re < 2 →
  mellin (fun u => ((RH.DLadder.Low.P2reg u : ℝ) : ℂ)) s = 0 → s.re = 1

end

end RH.DimensionCollapse

namespace RH.DimensionCollapse

section
open RH.DLadder

/-- GRH for `χ₋₄` in the strip. -/
def GRHchi4 : Prop := ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
  DirichletCharacter.LFunction RH.DLadder.Low.chiC ρ = 0 → ρ.re = 1 / 2

end

end RH.DimensionCollapse
