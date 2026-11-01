-- GENERATED definitions from intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean@ccc75e8 (whole file; imports the sealed unit-23 vendored module Vendor.Nov01.Ramanujan167 as it is) :: RicciBrandt167.Bℝ, RicciBrandt167.Q12Mat, RicciBrandt167.massR, RicciBrandt167.sqm, RicciBrandt167.A167, RicciBrandt167.m167
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.Ricci167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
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

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

/-- `B = B₂(167)` over `ℝ`, in the exact form of the sealed theorems. -/
abbrev Bℝ : Matrix (Fin 15) (Fin 15) ℝ := brandt167.map (Int.cast : ℤ → ℝ)

end

end RH.Thesis.RicciBrandt167

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

/-- `Q₁₂` of `ConcreteRamanujan167`, evaluated at a ring element (matrix). -/
def Q12Mat {R : Type*} [Ring R] (M : R) : R :=
  M ^ 12 - (2 : ℤ) • M ^ 11 - (17 : ℤ) • M ^ 10 + (33 : ℤ) • M ^ 9 + (103 : ℤ) • M ^ 8 - (189 : ℤ) • M ^ 7
    - (277 : ℤ) • M ^ 6 + (447 : ℤ) • M ^ 5 + (363 : ℤ) • M ^ 4 - (433 : ℤ) • M ^ 3 - (205 : ℤ) • M ^ 2
    + (120 : ℤ) • M + (9 : ℤ) • (1 : R)

end

end RH.Thesis.RicciBrandt167

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

/-- The sealed masses as reals. -/
abbrev massR (i : Fin 15) : ℝ := (mass167 i : ℝ)

end

end RH.Thesis.RicciBrandt167

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

/-- `√massᵢ`. -/
noncomputable def sqm (i : Fin 15) : ℝ := Real.sqrt (massR i)

end

end RH.Thesis.RicciBrandt167

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

/-- The Eichler-symmetrized Brandt operator `N B N⁻¹` at level 167 (the `packetV` of the thesis). -/
noncomputable def A167 : Matrix (Fin 15) (Fin 15) ℝ := Matrix.of fun i j => sqm i * Bℝ i j / sqm j

end

end RH.Thesis.RicciBrandt167

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

/-- The photon `N 1 = (√massᵢ)` (the `packetPhoton` of the thesis). -/
noncomputable def m167 : Fin 15 → ℝ := sqm

end

end RH.Thesis.RicciBrandt167
