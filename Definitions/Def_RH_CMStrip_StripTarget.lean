-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripLevel.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_CMStrip_StripTarget: StripTarget.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace CMStrip
open CMWindow

/-- **An abstract strip target**: a `Target` (coefficients `a`) together with the data the strip argument uses
about its L-function: a strong functional-equation pair (Mathlib's `WeakFEPair` with `f₀ = g₀ = 0`: the
nonprincipal case; OpenAI: the lattice theta pair of `η`), the identity of its theta function with the
coefficient theta series, and `L` as the completed function with its Gamma/`π` factors, divided by the unit count
`6`. No relation between `signal`, `beta` and `L` is assumed. -/
structure StripTarget extends Target where
  /-- The functional-equation pair (OpenAI: `HeckeTheta.pair (coefficients η)`). -/
  pair : WeakFEPair ℂ
  /-- Strong pair: `f₀ = g₀ = 0` (OpenAI: `η.residue ≠ 1`, nonprincipal). -/
  strong : IsStrongFEPair pair
  /-- `Σ_n a(n) e^{−π n τ} = (1/6) f(τ)` (OpenAI: `hasSum_normFiber_theta`). -/
  theta_eq : ∀ τ : ℝ, 0 < τ →
    HasSum (fun n : ℕ => a n * ((Real.exp (-π * n * τ) : ℝ) : ℂ)) ((6 : ℂ)⁻¹ * pair.f τ)
  /-- The target L-function (OpenAI: `LFunction η`). -/
  L : ℂ → ℂ
  /-- `L(s) = π^s Γ(s)⁻¹ Λ(s) / 6` on `Re s > 0` (OpenAI: `LFunction η = latticeL/6`, for all `s`). -/
  L_eq : ∀ s : ℂ, 0 < s.re → L s = (π : ℂ) ^ s * (Complex.Gamma s)⁻¹ * pair.Λ s / 6

open Theta

end CMStrip

end

end RH
