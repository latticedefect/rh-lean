-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean@3fa75e06 (whole file; commit 3fa75e06, Brandt-golden link) :: RH.Connect.BrandtGolden.brandt167, RH.Connect.BrandtGolden.mass167, RH.Connect.BrandtGolden.gold1, RH.Connect.BrandtGolden.gold2, RH.Connect.BrandtGolden.frob167, RH.Connect.BrandtGolden.goldBlock, RH.Connect.BrandtGolden.swapVec, RH.Connect.BrandtGolden.massDot, RH.Connect.BrandtGolden.CuspidalFrobAL
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean; laid out at the pin as module Plans.Nov01.BrandtGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Basic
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

namespace RH.Connect.BrandtGolden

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

end RH.Connect.BrandtGolden

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- Eichler weights `12/|Aut|`. -/
def mass167 : Fin 15 → ℤ := ![3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6]

end

end RH.Connect.BrandtGolden

namespace RH.Connect.BrandtGolden

section
open Matrix

def gold1 : Fin 15 → ℤ := ![0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]

end

end RH.Connect.BrandtGolden

namespace RH.Connect.BrandtGolden

section
open Matrix

def gold2 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]

end

end RH.Connect.BrandtGolden

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- The swap of the two non-`𝔽₁₆₇` Frobenius pairs. -/
def frob167 : Equiv.Perm (Fin 15) := Equiv.swap 4 6 * Equiv.swap 7 8

end

end RH.Connect.BrandtGolden

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- The `2 × 2` block of `B` on `(g₁, g₂)`. -/
def goldBlock : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, -1]

end

end RH.Connect.BrandtGolden

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- `(P v) i = v (frob167 i)`. -/
def swapVec (v : Fin 15 → ℚ) : Fin 15 → ℚ := fun i => v (frob167 i)

end

end RH.Connect.BrandtGolden

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- The mass pairing with the photon (Eisenstein vector). -/
def massDot (v : Fin 15 → ℚ) : ℚ := ∑ i, (mass167 i : ℚ) * v i

end

end RH.Connect.BrandtGolden

namespace RH.Connect.BrandtGolden

section
open Matrix

/-- **HYPOTHESIS (open in this file; the content of the sealed `cmfrob`/`LevelInvolution` units applied to level 167).**
On the cuspidal part of the Brandt module (mass-orthogonal to the photon) the Atkin–Lehner involution `w₁₆₇` is `−Frob`. -/
def CuspidalFrobAL (W : (Fin 15 → ℚ) →ₗ[ℚ] (Fin 15 → ℚ)) : Prop :=
  ∀ v, massDot v = 0 → W v = - swapVec v

end

end RH.Connect.BrandtGolden
