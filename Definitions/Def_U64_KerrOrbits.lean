-- GENERATED definitions from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.mass, YangMills.KerrOrbits.spinSq, YangMills.KerrOrbits.kerrHorizon, YangMills.KerrOrbits.ladder, YangMills.KerrOrbits.cheb3, YangMills.KerrOrbits.PhotonOrbit, YangMills.KerrOrbits.p3
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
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

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration
variable {x y : ℝ}

/-- The mass: half the trace. -/
def mass (x y : ℝ) : ℝ := (x + y) / 2

end

end YangMills.KerrOrbits

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration
variable {x y : ℝ}

/-- The spin squared: the odd trace of two copies. -/
def spinSq (x y : ℝ) : ℝ := x * y

end

end YangMills.KerrOrbits

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration
variable {x y : ℝ}

/-- The horizon function `r² − 2Mr + a²`. -/
def kerrHorizon (M aSq r : ℝ) : ℝ := r ^ 2 - 2 * M * r + aSq

end

end YangMills.KerrOrbits

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration
variable {x y : ℝ}

/-- The ladder value `s = 4M²/a²` of the pair. -/
def ladder (x y : ℝ) : ℝ := (x + y) ^ 2 / (x * y)

end

end YangMills.KerrOrbits

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration

/-- The cubic `u³ − 3u`. -/
def cheb3 (u : ℝ) : ℝ := u ^ 3 - 3 * u

end

end YangMills.KerrOrbits

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration

/-- A circular photon orbit in the equatorial plane of a Kerr hole of mass `M` and spin squared `a²`, in either
sense: `r (r − 3M)² = 4a²M`, the square of `r^{3/2} − 3M r^{1/2} ± 2a M^{1/2} = 0`. -/
def PhotonOrbit (M aSq r : ℝ) : Prop := r * (r - 3 * M) ^ 2 = 4 * aSq * M

end

end YangMills.KerrOrbits

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- The tripling defect `3 log Z(n) − log Z(3n)`. -/
def p3 (n : ℕ) : ℝ := 3 * Real.log (S.Z n) - Real.log (S.Z (3 * n))

end

end YangMills.KerrOrbits
