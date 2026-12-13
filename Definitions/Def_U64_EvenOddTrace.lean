-- GENERATED definitions from intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: EvenOddTrace) :: YangMills.EvenOddTrace.evenTr, YangMills.EvenOddTrace.oddTr, YangMills.EvenOddTrace.zs, YangMills.EvenOddTrace.both, YangMills.EvenOddTrace.confinedS, YangMills.EvenOddTrace.DominatedS
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean; laid out at the pin as module Plans.Nov17.EvenOddTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_HolonomyTrace
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sum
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

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- The trace of the `n`-th power on the swap-even part of two copies. -/
noncomputable def evenTr (n : ℕ) : ℝ := (S.Z n ^ 2 + S.Z (2 * n)) / 2

end

end YangMills.EvenOddTrace

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- The trace of the `n`-th power on the swap-odd part of two copies. -/
noncomputable def oddTr (n : ℕ) : ℝ := (S.Z n ^ 2 - S.Z (2 * n)) / 2

end

end YangMills.EvenOddTrace

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {α β : Type*} [Fintype α] [Fintype β] (LB : Letters α) (LF : Letters β)

/-- The letter function with statistics: bosonic letters at every winding, fermionic letters with the sign
`(−1)^{n+1}`. -/
def zs (n : ℕ) : ℝ := LB.z n - (-1) ^ n * LF.z n

end

end YangMills.EvenOddTrace

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {α β : Type*} [Fintype α] [Fintype β] (LB : Letters α) (LF : Letters β)

/-- All the letters counted as bosonic. -/
def both : Letters (α ⊕ β) where
  x := Sum.elim LB.x LF.x
  nonneg := by
    rintro (a | b)
    · exact LB.nonneg a
    · exact LF.nonneg b

end

end YangMills.EvenOddTrace

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {α β : Type*} [Fintype α] [Fintype β] (LB : Letters α) (LF : Letters β)

/-- The confined partition function with the statistics signs, at time period `n`, with the first `K` windings. -/
noncomputable def confinedS (K n : ℕ) : ℝ := ∏ k ∈ range K, (1 - zs LB LF ((k + 1) * n))⁻¹

end

end YangMills.EvenOddTrace

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {α β : Type*} [Fintype α] [Fintype β] (LB : Letters α) (LF : Letters β)
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- The trace of a spectrum is dominated by the confined holonomy integral with the statistics signs. -/
def DominatedS (n K : ℕ) : Prop := S.Z n ≤ S.lam S.top ^ n * confinedS LB LF K n

end

end YangMills.EvenOddTrace
