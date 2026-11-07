-- GENERATED definitions from intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean@a2aecd06 (whole file; commit a2aecd06, orders of the finite (2,3,n) quotient groups (kernel data)) :: RH.Plans.RHCurves.SL2, RH.Plans.RHCurves.PSL2, RH.Plans.RHCurves.S, RH.Plans.RHCurves.T, RH.Plans.RHCurves.TriRel, RH.Plans.RHCurves.step, RH.Plans.RHCurves.GL23, RH.Plans.RHCurves.sB, RH.Plans.RHCurves.tB
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean; laid out at the pin as module Plans.Nov02.TriangleGroups = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Parity
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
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

namespace RH.RHCurves

section
open Matrix Finset

abbrev SL2 (n : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod n)

end

end RH.RHCurves

namespace RH.RHCurves

section
open Matrix Finset

abbrev PSL2 (n : ℕ) := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod n)

end

end RH.RHCurves

namespace RH.RHCurves

section
open Matrix Finset

/-- `S = [[0,-1],[1,0]]`. -/
def S (n : ℕ) : SL2 n := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

end

end RH.RHCurves

namespace RH.RHCurves

section
open Matrix Finset

/-- `T = [[1,1],[0,1]]`. -/
def T (n : ℕ) : SL2 n := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩

end

end RH.RHCurves

namespace RH.RHCurves

section
open Matrix Finset

/-- `S² = -1`, `(ST)³ = -1`, `Tⁿ = 1`, and no smaller positive power of `T` is `±1`. -/
def TriRel (n : ℕ) : Prop :=
  S n ^ 2 = -1 ∧ (S n * T n) ^ 3 = -1 ∧ T n ^ n = 1 ∧
    ∀ m < n, 0 < m → T n ^ m ≠ 1 ∧ T n ^ m ≠ -1

end

end RH.RHCurves

namespace RH.RHCurves

section
open Matrix Finset
variable {G : Type*} [Group G] [DecidableEq G]

/-- One breadth-first step: `(seen, frontier) ↦ (seen ∪ new, new)` with `new` the unseen right-translates of the frontier. -/
def step (a b : G) (st : Finset G × Finset G) : Finset G × Finset G :=
  let new := (st.2.image (· * a) ∪ st.2.image (· * b)) \ st.1
  (st.1 ∪ new, new)

end

end RH.RHCurves

namespace RH.RHCurves

section
open Matrix Finset

abbrev GL23 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

end

end RH.RHCurves

namespace RH.RHCurves

section
open Matrix Finset

/-- `s = [[0,1],[1,0]]` (det `-1`). -/
def sB : GL23 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide +kernel, by decide +kernel⟩

end

end RH.RHCurves

namespace RH.RHCurves

section
open Matrix Finset

/-- `t = [[0,1],[1,1]]` (det `-1`, a Singer cycle). -/
def tB : GL23 := ⟨!![0, 1; 1, 1], !![2, 1; 1, 0], by decide +kernel, by decide +kernel⟩

end

end RH.RHCurves
