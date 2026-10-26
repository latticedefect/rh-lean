-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicit.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_CMStrip_Qlevel: hPair, Qlevel.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_CMStrip_Window
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta
open RH.ArgumentPrinciple

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### 1. The rectangle and its zeros -/

/-! ### 3. The window form of the level at finite height -/

/-- **The pairing `h_{Φ,Ψ}`**, centred at the level's line `Re s = 1`: with `γ = (s − 1)/i`,
`h_{Φ,Ψ}(s) = conj(Φ(conj γ)) · Ψ(γ)`. At a zero `ρ = 1 + iγ` with real `γ` the value is `conj(Φ γ) Ψ γ`
(`hPair_line`). Here `Φ, Ψ` are the transforms `φ̂, ψ̂` of the test functions, as entire functions of `γ`. -/
def hPair (Φ Ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  reflectFn Φ ((s - 1) / I) * Ψ ((s - 1) / I)

/-- **The finite-height window form of the level**, on a pair of test-function transforms `Φ = φ̂`, `Ψ = ψ̂`:
`Qlevel L a b T Φ Ψ = (2πi)⁻¹ ∮_{∂([a,b]×[−T,T])} h_{Φ,Ψ}(s) · Λ'/Λ(s) ds`, with `h_{Φ,Ψ} = hPair Φ Ψ`
centred at the level's line `Re s = 1` (the level is `Λ(s) = −Λ_D(2−s)`, so its functional equation fixes `Re s = 1`
and pairs `s ↔ 2 − s`, not `s ↔ 1 − s̄`).

*Why this is not a `VisibleZeros.LevelZeroSum`.* `LevelZeroSum Ξ H V` is built for a **symmetric** level: its
explicit formula pairs the zero `s` with `1 − s̄` (`conj (ev (1 − s̄) u) * ev s v`, `hpartner : Ξ s = 0 → Ξ (1 − s̄) = 0`
from `sym` and `real_coeffs`). `L.Lam` has complex coefficients and is only `s ↔ 2 − s` self-dual, so its zeros
need not be closed under `s ↦ 2 − s̄`; here the pairing in `Qlevel` is `conj(Φ(conj γ)) · Ψ(γ)` with
`γ = (ρ − 1)/i`, which is the sesquilinear pairing for *all* zeros and reduces to `conj(Φ γ) Ψ γ` exactly on `Re ρ = 1`.

*What would make it a `LevelZeroSum` (next file, not proved here).* Redo `level_explicit_formula` and `Qlevel_eq_zero_sum`
with the symmetric photon level `Ξ_k` of `SymmetricLevels.lean` in place of `L.Lam`, the centre `½` instead of `1`
(`γ = (s − ½)/i`, `ev s φ = φ̂((s − ½)/i)`), so that `sym` and `real_coeffs` give `Ξ s = 0 → Ξ (1 − s̄) = 0` and the
term of the zero `s` is `conj(ev (1 − s̄) u) · ev s v`; `vis = zerosIn` (with `vis_complete` the `zerosIn` membership
`mem_zerosIn_iff`), `pole` the contribution of the pole of `Ξ_k'/Ξ_k`-edge data at `s = 0, 1`, and `tail` the
horizontal edges `hEdge (±T)` plus the vertical edges bounded by `ε` times the energy; `explicit` is then exactly
`Qlevel_eq_zero_sum` for `Ξ_k` plus the edge identities of `level_explicit_formula_edges`. -/
def Qlevel (a b T : ℝ) (Φ Ψ : ℂ → ℂ) : ℂ :=
  (2 * π * I)⁻¹ * rectIntegral (fun s => hPair Φ Ψ s * logDeriv L.Lam s) (llc a T) (urc b T)

end StripLevel

end CMStrip
end
end RH
