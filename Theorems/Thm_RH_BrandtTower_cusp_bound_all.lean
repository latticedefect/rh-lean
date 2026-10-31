-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtTower.cusp_bound_all as RH.BrandtTower.cusp_bound_all (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_cusp_bound_all
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Divisors

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

/-- **Deligne at every index from Ramanujan at the primes.** On the cusp space,
`‖⟪w, T n w⟫‖ ≤ d(n) √n ⟪w, w⟫` for every `n` coprime to `p`. Classical (Hecke), proved here for every `n ≥ 1`
(`cusp_bound_all_pos`): in the Euclidean model (`toE`) the cusp space is the orthogonal complement of the photon,
`T ℓ` restricts to a symmetric operator on it with numerical radius `≤ 2√ℓ` (the `ramanujan` field), and by `T_rec`
the orbit `k ↦ T(ℓ^k) w` is the Chebyshev recursion `ℓ^{k/2} U_k(T ℓ / 2√ℓ) w`; the eigenbasis of the symmetric
operator and `|U_k| ≤ k + 1` on `[-1, 1]` give `‖T(ℓ^k) w‖ ≤ (k+1) ℓ^{k/2} ‖w‖` (`prime_pow_norm_bound`), and
`T_mul` with the multiplicativity of `d` and `√·` extends it to all `n` (`cusp_norm_bound`). The one case not covered
is the degenerate index `n = 0` (only when `p = 1`), which the structure fields do not constrain
(`cusp_bound_zero_index`, a named sorry whose statement is false in general: the fix is a hypothesis `0 < n`). -/
@[blueprint "thm:brandttower-cusp-bound-all"]
theorem cusp_bound_all (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.ip w (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * (B.ip w w).re := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_cusp_bound_all.solution

end BrandtTower

end

end RH
