-- GENERATED from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.integrable_mul_cont
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.BaseCase = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Base_integrable_mul_cont.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Base_window_hasCompactSupport']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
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
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

/-!

Photon-free positivity holds at every level `1 < x ≤ x₀` for some `x₀ > 1` (`photonFree_base`).
Route: Plancherel in the window normalisation `∫₀^∞ ĝ² = π ∫ g²` (`plancherel_window`, from Mathlib's
`HasCompactSupport.toSchwartzMap` + `SchwartzMap.integral_norm_sq_fourier`); the photon-free squeeze
`ĝ(τ) = ∫ g (cos τw − cosh(w/2))` (`cosTransform_photonFree`) with `|cos τw − cosh(w/2)| ≤ (T²/2 + ¼) a²`
(`cos_sub_cosh_le`) and Cauchy–Schwarz `(∫|g|)² ≤ log x ∫ g²` (`sq_integral_abs_le`) make the low band `[0, T]`
carry `O(a⁵)` of the mass; `k` is increasing (`archKernel_mono`, sealed) and `k(T) > 0` for some `T`
(`exists_archKernel_pos`, from the sealed `sharp_digamma_strip`); below `x = 2` the prime comb is empty.
Intake (not built).
-/

open RH.Thesis MeasureTheory Real

namespace RH.Thesis.Base

lemma _root_.P2MW.S_RH_Thesis_Base_integrable_mul_cont.solution {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun w => g w * f w) :=
  (hg.smooth.continuous.mul hf).integrable_of_hasCompactSupport ((RH.Thesis.Base.window_hasCompactSupport hg).mul_right)

end RH.Thesis.Base

end
