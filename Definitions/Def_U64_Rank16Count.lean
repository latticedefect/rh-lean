-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Rank16Count) :: RH.GluedGenus.CountCL
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean; laid out at the pin as module Plans.Dec12.Rank16Count = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Rank16Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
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

namespace RH.GluedGenus

section
open RH.Rank16Holonomy

/-- **The genus-side input.** At every odd prime `p`, the number of `p`-neighbours of `E8 ⊕ E8` that are `D16⁺` is
`405 · (1 + p + p² + p³)(1 + p¹¹ − τ(p)) / 691`. On the proof path it is the one integer per prime that, with Ward and
reciprocity, gives the Chenevier–Lannes spectrum. -/
def CountCL (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : Prop :=
  ∀ p, p.Prime → p ≠ 2 →
    ((rank16 nbrOdd).nbr p 0 1 : ℚ) = 405 * ((1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p)) / 691

end

end RH.GluedGenus
