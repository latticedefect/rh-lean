-- GENERATED statement from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed) :: RH.GhostDigamma.archBilin_bump_le
-- (intake copy intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean; laid out at the pin as module Plans.Nov02.GhostDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GhostDigamma_archBilin_bump_le
import Definitions.Def_RH_GhostDigamma
import Definitions.Def_RH_ConnectWeil
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis RH.ConnectWeil
open scoped FourierTransform

/-- **The arch part of `Aq` for the bump**: `∫₀^∞ û² k ≤ π (α ∫u² + β ∫u'²)` with `α = -0.62`, `β = 0.0182`. -/
@[blueprint "thm:rh-ghostdigamma-archbilin-bump-le"]
lemma archBilin_bump_le :
    archBilin bump bump ≤ π * (-0.62 * (∫ w, bump w ^ 2) + 0.0182 * (∫ w, deriv bump w ^ 2)) := by p2m_exact_reverting @P2MW.S_RH_GhostDigamma_archBilin_bump_le.solution

end

end RH.GhostDigamma
