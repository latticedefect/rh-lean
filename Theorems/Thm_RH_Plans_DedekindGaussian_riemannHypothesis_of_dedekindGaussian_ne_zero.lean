-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.riemannHypothesis_of_dedekindGaussian_ne_zero
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Plans.DedekindGaussian

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- Every zero of `ζ` is a zero of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)`: a zero-free `ζ_{ℚ(i)}` on `Re s > ½` gives Mathlib's RH
(through the `RH.riemann_hypothesis_of_zeta_ne_zero`). -/
@[blueprint "thm:rh-plans-dedekindgaussian-riemannhypothesis-of-dedekindgaussian-ne-zero"]
theorem riemannHypothesis_of_dedekindGaussian_ne_zero
    (h : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s * DirichletCharacter.LFunction chiC s ≠ 0) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero.solution

end

end RH.Plans.DedekindGaussian
