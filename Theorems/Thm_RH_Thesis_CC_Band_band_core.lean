-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.Band.band_core
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Band_band_core
import Definitions.Def_RH_Thesis_CC_Band
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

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

@[blueprint "thm:thesis-cc-band-band-core"]
theorem band_core {T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0)
    (haT : a * T ≤ M) (hr : 2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)) ≤ 1)
    (hint : IntegrableOn (fun τ => cosTransform h τ ^ 2) (Ioc 0 T)) {s : ℝ} (hs0 : 0 ≤ s)
    (hLam : Lam a M (cT T) ≤ s ^ 2) :
    ∫ τ in Ioc 0 T, cosTransform h τ ^ 2
      ≤ (∫ w, h w ^ 2) * (s + 6 * a * T * (2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)))) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Band_band_core.solution

end RH.Thesis.CC.Band
