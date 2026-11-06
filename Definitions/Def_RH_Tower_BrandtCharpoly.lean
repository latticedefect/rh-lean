-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt characteristic polynomial factors) :: RH.Connect.BrandtCharpoly.brandt167, RH.Connect.BrandtCharpoly.qbCoeffs, RH.Connect.BrandtCharpoly.evalMat, RH.Connect.BrandtCharpoly.evalInt, RH.Connect.BrandtCharpoly.derivCoeffs
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean; laid out at the pin as module Plans.Nov01.BrandtCharpoly = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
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

namespace RH.Connect.BrandtCharpoly

section
open Matrix

def brandt167 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]

end

end RH.Connect.BrandtCharpoly

namespace RH.Connect.BrandtCharpoly

section
open Matrix

/-- `Q_b` coefficients, highest degree first (thesis Appendix A.1). -/
def qbCoeffs : List ℤ := [1, -2, -17, 33, 103, -189, -277, 447, 363, -433, -205, 120, 9]

end

end RH.Connect.BrandtCharpoly

namespace RH.Connect.BrandtCharpoly

section
open Matrix

/-- Horner evaluation of a coefficient list (highest degree first) at a matrix. -/
def evalMat {n : ℕ} (cs : List ℤ) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  cs.foldl (fun acc c => acc * B + c • (1 : Matrix (Fin n) (Fin n) ℤ)) 0

end

end RH.Connect.BrandtCharpoly

namespace RH.Connect.BrandtCharpoly

section
open Matrix

def evalInt (cs : List ℤ) (t : ℤ) : ℤ := cs.foldl (fun acc c => acc * t + c) 0

end

end RH.Connect.BrandtCharpoly

namespace RH.Connect.BrandtCharpoly

section
open Matrix

/-- Derivative coefficients (highest first) of a polynomial given highest first. -/
def derivCoeffs (cs : List ℤ) : List ℤ :=
  (cs.dropLast).zipWith (fun c k => c * k) ((List.range cs.length).reverse.dropLast.map (fun k => (k : ℤ)))

end

end RH.Connect.BrandtCharpoly
