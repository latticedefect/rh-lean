-- GENERATED definitions from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.Uc, Thermo47.Pc, Thermo47.Pop, Thermo47.orb, Thermo47.sigTwo, Thermo47.fermatTwo
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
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

namespace Thermo47

section
open Polynomial Matrix
variable {R : Type*} [CommRing R]

/-- Hecke chain: `T(ℓ^k)` as a polynomial in `a = T(ℓ)`, `n = ℓ`. -/
def Uc (a n : R) : ℕ → R
  | 0 => 1
  | 1 => a
  | k + 2 => a * Uc a n (k + 1) - n * Uc a n k

end

end Thermo47

namespace Thermo47

section
open Polynomial Matrix
variable {R : Type*} [CommRing R]

/-- Power sums `αᵏ + βᵏ` for `α + β = a`, `αβ = n` (Newton recursion). -/
def Pc (a n : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | k + 2 => a * Pc a n (k + 1) - n * Pc a n k

end

end Thermo47

namespace Thermo47

section
open Polynomial Matrix
variable {p : ℕ} (B : RH.BrandtTower p)

/-- The power-sum operator `P_e(ℓ) = (T ℓ)-polynomial of `Pc``. -/
noncomputable def Pop (ℓ e : ℕ) : Matrix (Fin B.H) (Fin B.H) ℂ :=
  aeval (B.T ℓ) (Pc (X : ℂ[X]) (C (ℓ : ℂ)) e)

end

end Thermo47

namespace Thermo47

section
open Polynomial Matrix

/-- The Chebyshev-doubling orbit from `3`. -/
def orb : ℕ → ℤ
  | 0 => 3
  | k + 1 => orb k ^ 2 - 2

end

end Thermo47

namespace Thermo47

section
open Polynomial Matrix

/-- Photon eigenvalue of `T(2^{2^k})`: `σ₁(2^{2^k})`, for `n = 2, 4, 16, 256, 65536`. -/
def sigTwo (k : ℕ) : ℕ := ArithmeticFunction.sigma 1 (2 ^ (2 ^ k))

end

end Thermo47

namespace Thermo47

section
open Polynomial Matrix

/-- The power-sum operator `P_{2^k}(2)` has photon eigenvalue the Fermat number `2^{2^k} + 1`. -/
def fermatTwo (k : ℕ) : ℕ := 2 ^ (2 ^ k) + 1

end

end Thermo47
