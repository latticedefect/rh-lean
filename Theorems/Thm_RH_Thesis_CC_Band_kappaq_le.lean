-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.Band.kappaq_le
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Band_kappaq_le
import Definitions.Def_RH_Thesis_CC_Band
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Thesis.CC.Band

open RH.Thesis
open MeasureTheory Set
open RH.Thesis MeasureTheory Real
variable {g : ℝ → ℝ} {a : ℝ}
variable {x : ℝ}
open RH.Thesis MeasureTheory Real
open RH.Thesis
open RH.Thesis MeasureTheory Real Set
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction
open RH.Thesis
open MeasureTheory Set
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction
open MeasureTheory Set Real
variable {M : ℕ} {c : ℕ → ℕ → ℝ}
variable {h : ℝ → ℝ} {a : ℝ}
open RH.Thesis
open RH.Thesis
open RH.Thesis

@[blueprint "thm:thesis-cc-band-kappaq-le"]
theorem kappaq_le (j : ℕ) (hj : j ≤ 24) : (kappaq j : ℝ) ≤ archKernel ((j : ℝ) / 2) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Band_kappaq_le.solution

end RH.Thesis.CC.Band
