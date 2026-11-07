-- GENERATED definitions from intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean@a2aecd06 (whole file; commit a2aecd06, finite-field RH for the Klein quartic and Bolza curve (decide +kernel data)) :: RH.Plans.RHCurves.kleinF, RH.Plans.RHCurves.kleinCount, RH.Plans.RHCurves.kleinCone, RH.Plans.RHCurves.bolzaCount, RH.Plans.RHCurves.mul2, RH.Plans.RHCurves.quintic2, RH.Plans.RHCurves.bolzaCount2, RH.Plans.RHCurves.e1, RH.Plans.RHCurves.e2, RH.Plans.RHCurves.weil2_ok, RH.Plans.RHCurves.parityOk
-- (intake copy intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean; laid out at the pin as module Plans.Nov02.PointCounts = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs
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
open Finset

/-- The Klein quartic form. -/
def kleinF {p : ℕ} (x y z : ZMod p) : ZMod p := x ^ 3 * y + y ^ 3 * z + z ^ 3 * x

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

/-- Projective `𝔽_p`-points of `x³y + y³z + z³x = 0`, one per point, via `[1:y:z]`, `[0:1:z]`, `[0:0:1]`. -/
def kleinCount (p : ℕ) [NeZero p] : ℕ :=
  ((univ : Finset (ZMod p × ZMod p)).filter (fun v => kleinF (1 : ZMod p) v.1 v.2 = 0)).card
  + ((univ : Finset (ZMod p)).filter (fun z => kleinF (0 : ZMod p) 1 z = 0)).card
  + (if kleinF (0 : ZMod p) 0 1 = 0 then 1 else 0)

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

/-- Nonzero solutions of the cone `kleinF = 0` in `𝔽_p³`. -/
def kleinCone (p : ℕ) [NeZero p] : ℕ :=
  ((univ : Finset (ZMod p × ZMod p × ZMod p)).filter
    (fun v => v ≠ 0 ∧ kleinF v.1 v.2.1 v.2.2 = 0)).card

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

/-- Affine points of `y² = x⁵ − x` over `𝔽_p`, plus the single point at infinity. -/
def bolzaCount (p : ℕ) [NeZero p] : ℕ :=
  ((univ : Finset (ZMod p × ZMod p)).filter (fun v => v.2 ^ 2 = v.1 ^ 5 - v.1)).card + 1

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

/-- Multiplication in `𝔽_p[i]/(i² − n)`, elements as pairs `(a, b) = a + b i`. -/
def mul2 {p : ℕ} (n : ZMod p) (u v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (u.1 * v.1 + n * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

/-- `x⁵ − x` in `𝔽_p[i]/(i² − n)`. -/
def quintic2 {p : ℕ} (n : ZMod p) (x : ZMod p × ZMod p) : ZMod p × ZMod p :=
  let x2 := mul2 n x x
  let x4 := mul2 n x2 x2
  let x5 := mul2 n x4 x
  (x5.1 - x.1, x5.2 - x.2)

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

/-- Affine points of `y² = x⁵ − x` over `𝔽_{p²}`, plus infinity. -/
def bolzaCount2 (p : ℕ) [NeZero p] (n : ZMod p) : ℕ :=
  ((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
    (fun v => mul2 n v.2 v.2 = quintic2 n v.1)).card + 1

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

def e1 (p N1 : ℤ) : ℤ := p + 1 - N1

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

def e2 (p N1 N2 : ℤ) : ℤ := ((p + 1 - N1) ^ 2 - (p ^ 2 + 1 - N2)) / 2

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

/-- Real roots of `h` in `[−2√p, 2√p]`, cleared of square roots. -/
def weil2_ok (p e1 e2 : ℤ) : Prop :=
  4 * (e2 - 2 * p) ≤ e1 ^ 2 ∧ e1 ^ 2 ≤ 16 * p ∧ 0 ≤ 2 * p + e2 ∧ 4 * p * e1 ^ 2 ≤ (2 * p + e2) ^ 2

end

end RH.RHCurves

namespace RH.RHCurves

section
open Finset

/-- Divisibility: `s₁² − s₂` is even, so `e₂` is an integer. -/
def parityOk (p N1 N2 : ℤ) : Prop := 2 ∣ ((p + 1 - N1) ^ 2 - (p ^ 2 + 1 - N2))

end

end RH.RHCurves
