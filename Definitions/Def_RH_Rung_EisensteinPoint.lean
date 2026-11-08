-- GENERATED definitions from intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean@e9616767 (whole file; commit e9616767, the rungs are Eisenstein points: the rung function as the Eisenstein L-function at s = D/4, RH at the Eisenstein points, the Casimir, the triangle ladder as squared Hecke cusp widths) :: RH.EisensteinPoint.eisL, RH.EisensteinPoint.eisCasimir, RH.EisensteinPoint.heckeWidth
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinPoint.lean; laid out at the pin as module Plans.Nov07.EisensteinPoint = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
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

namespace RH.EisensteinPoint

section
open Complex

/-- The Hecke `L`-function of the Eisenstein series `E(·, s)`: `L(E_s, w) = ζ(w + s − ½) ζ(w − s + ½)`. -/
noncomputable def eisL (s w : ℂ) : ℂ := riemannZeta (w + s - 1 / 2) * riemannZeta (w - s + 1 / 2)

end

end RH.EisensteinPoint

namespace RH.EisensteinPoint

section
open Complex

/-- The Casimir `s(1 − s)` of the Eisenstein point `s = D/4`. -/
noncomputable def eisCasimir (D : ℝ) : ℝ := D / 4 * (1 - D / 4)

end

end RH.EisensteinPoint

namespace RH.EisensteinPoint

section
open Complex

/-- The cusp width `2 cos(π/q)` of the Hecke triangle group of order `q`. -/
noncomputable def heckeWidth (q : ℕ) : ℝ := 2 * Real.cos (Real.pi / q)

end

end RH.EisensteinPoint
