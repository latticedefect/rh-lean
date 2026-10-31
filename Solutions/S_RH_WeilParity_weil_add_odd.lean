-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015 :: BrandtBridge.Bridge.WeilParity.weil_add_odd
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilParity_weil_add_odd.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WeilParity_integral_odd'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Theorems.Thm_RH_WeilParity_integral_odd
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from WeilParity.lean
namespace RH

noncomputable section
open MeasureTheory Complex
open scoped ContDiff

namespace WeilParity

/-! ## The Weil distribution, prime side -/

/-! ## The Weil distribution is even -/

/-- **Adding an odd function does not change `W`** (for continuous compactly supported functions). -/
theorem _root_.P2MW.S_RH_WeilParity_weil_add_odd.solution {f k : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hodd : ∀ u, k (-u) = -k u) :
    weil (fun u => f u + k u) = weil f := by
  have hE : Continuous fun u : ℝ => Real.exp (u / 2) + Real.exp (-u / 2) := by fun_prop
  have hk0 : k 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  have hpole : poleTerm (fun u => f u + k u) = poleTerm f := by
    unfold poleTerm
    have i1 : Integrable (fun u => f u * (Real.exp (u / 2) + Real.exp (-u / 2))) :=
      (hf.mul hE).integrable_of_hasCompactSupport (hfc.mul_right)
    have i2 : Integrable (fun u => k u * (Real.exp (u / 2) + Real.exp (-u / 2))) :=
      (hk.mul hE).integrable_of_hasCompactSupport (hkc.mul_right)
    simp only [add_mul]
    rw [integral_add i1 i2, integral_odd (F := fun u => k u * (Real.exp (u / 2) + Real.exp (-u / 2))), add_zero]
    intro u
    simp only [hodd, neg_neg]
    ring_nf
  have hprime : primeTerm (fun u => f u + k u) = primeTerm f := by
    unfold primeTerm
    congr 1
    funext n
    simp only [hodd]
    ring
  have hcos (r : ℝ) : cosTransform (fun u => f u + k u) r = cosTransform f r := by
    unfold cosTransform
    have hc : Continuous fun u : ℝ => Real.cos (r * u) := by fun_prop
    have i1 : Integrable (fun u => f u * Real.cos (r * u)) :=
      (hf.mul hc).integrable_of_hasCompactSupport (hfc.mul_right)
    have i2 : Integrable (fun u => k u * Real.cos (r * u)) :=
      (hk.mul hc).integrable_of_hasCompactSupport (hkc.mul_right)
    simp only [add_mul]
    rw [integral_add i1 i2, integral_odd (F := fun u => k u * Real.cos (r * u)), add_zero]
    intro u
    simp only [hodd, mul_neg, Real.cos_neg]
    ring
  have harch : archTerm (fun u => f u + k u) = archTerm f := by
    unfold archTerm
    simp only [hcos, hk0, add_zero]
  unfold weil
  rw [hpole, hprime, harch]

/-! ## Convolution squares and their parity -/

/-! ## The parity partition function `Z = g + z·h` has `h = 0` -/

/-! ## The thesis's Lee–Yang engine, re-proved, on the parity partition function -/

/-! ## What is left: the two sectors -/

end WeilParity

end

end RH
