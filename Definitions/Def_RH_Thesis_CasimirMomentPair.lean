-- GENERATED definitions from intake/raw/plans_2026-11-01/thesis_xi/CasimirMomentPair.lean@01dd1d1 (whole file, lines 1-87: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CasimirMomentPair.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.CasimirMomentPair.pairMoment, RHClose.CasimirMomentPair.pairGram, RHClose.CasimirMomentPair.casimirPole
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/CasimirMomentPair.lean; laid out at the pin as module Plans.Nov01.CasimirMomentPair = config preamble + lines 1-87 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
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

namespace RH.Thesis.CasimirMomentPair

noncomputable section
open Matrix RH.Thesis.GraphCasimir

def pairMoment (r : ℂ) (k : ℕ) : ℝ := 2 * (r^(k+1)).re

end

end RH.Thesis.CasimirMomentPair

namespace RH.Thesis.CasimirMomentPair

noncomputable section
open Matrix RH.Thesis.GraphCasimir

def pairGram (r : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![pairMoment r 0, pairMoment r 1;
     pairMoment r 1, pairMoment r 2]

end

end RH.Thesis.CasimirMomentPair

namespace RH.Thesis.CasimirMomentPair

noncomputable section
open Matrix RH.Thesis.GraphCasimir

def casimirPole (s : ℂ) : ℂ := (casimir s + 20)⁻¹

end

end RH.Thesis.CasimirMomentPair
